"""A square tiled by vertical strips of material folded onto adjacent mesh faces.

Each tile maps into a target triangle and its reverse-side flap. Brehm's
piecewise-isometric extension fixes one congruent site per target triangle
and the same unit-speed accordion on both sides of each strip junction.
Repeating each tile with alternating reflections fills the entire blank.
"""

from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass, replace
from math import atan2, ceil, degrees, floor, hypot

from .geometry import Vec3
from .mesh import sides
from .tuck_volume import tuck_depths
from .surface_layout import EdgeProfile, place_site, repeat_height

TOL = 2e-11  # coordinates inside each tile use the longest target edge as unit


def _cross(a, b):
    return a.real * b.imag - a.imag * b.real


def _area(poly):
    a = poly[0][0]
    return sum(_cross(p[0] - a, q[0] - a) for p, q in zip(poly[1:], poly[2:])) / 2


def _clip(poly, distances, boundary=None):
    """Clip a chart to d >= 0. Interpolate in both paper and target planes."""
    result = []
    for i, (p, w) in enumerate(poly):
        a, b = distances[i - 1], distances[i]
        if a * b < 0:
            t = a / (a - b)
            q, z = poly[i - 1]
            result.append((q + (p - q) * t, z + (w - z) * t))
            if boundary is not None:
                boundary.add(result[-1])
        if b >= 0:
            result.append((p, w))
            if b == 0 and boundary is not None:
                boundary.add((p, w))
    return result


def _anchor(charts, a, b):
    """Extend the short map by fixing a -> b, preserving previously fixed data.

    Where |x-a| < |f(x)-b|, cone from a to the equality contour. On each
    old isometric chart the squared distance difference is affine. A cone
    triangle has identical three side lengths in material and target space.
    The bounded background keeps the entire contour inside the padded domain.
    """
    kept, fans = [], []
    for poly in charts:
        ds = []
        for p, w in poly:
            u, v = abs(w - b) ** 2, abs(p - a) ** 2
            ds.append(0 if abs(u - v) <= 2e-14 * max(u, v, 1e-5) else u - v)
        if max(ds) <= 0:
            kept.append(poly)
            continue
        if min(ds) > 0:
            continue
        if min(ds) < 0:
            rem = _clip(poly, [-d for d in ds])
            if len(rem) >= 3 and _area(rem) > TOL**2:
                kept.append(rem)
        # Traverse the contour along the CCW boundary of the removed region.
        boundary = set()
        inner = _clip(poly, ds, boundary)
        for (p, w), (q, z) in sides(inner):
            if (
                (p, w) in boundary
                and (q, z) in boundary
                and _cross(p - a, q - a) > TOL**2
            ):
                fans.append([(a, b), (p, w), (q, z)])
    return kept + fans


def _grid(chart, width, phase):
    sx, sy = 0.5, abs((chart.flap if chart.depth else chart.tip).imag) * 0.5
    height = chart.height / chart.length
    # The diameter of the convex union of facet and flap bounds how far
    # each cone insertion can modify the background.
    padding = 1.01
    if chart.depth:
        padding *= max(
            1, abs(chart.tip - chart.flap), abs(chart.flap), abs(1 - chart.flap)
        )
    rows = range(
        floor(-padding / sy - phase.imag), ceil((height + padding) / sy - phase.imag)
    )
    cols = range(
        floor(-padding / sx - phase.real), ceil((width + padding) / sx - phase.real)
    )
    if rows.stop - rows.start > 100_000 // len(cols):
        raise ValueError("細長い三角面のひだが1区間の計算容量を超えました。")
    return sx, sy, rows, cols


def _background(chart, width, phase):
    # The midpoints on the two sloping sides bound an inscribed rectangle.
    # A flat band keeps the entire extension on the facet itself.
    sx, sy, rows, cols = _grid(chart, width, phase)
    left = (chart.flap if chart.depth else chart.tip).real * 0.5
    sy_target = -sy if chart.depth else sy
    charts = []
    for j in rows:
        for i in cols:
            charts.append(
                [
                    (
                        complex((col + phase.real) * sx, (row + phase.imag) * sy),
                        complex(left + (col % 2) * sx, (row % 2) * sy_target),
                    )
                    for col, row in ((i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1))
                ]
            )
    return charts


@dataclass
class Chart:
    vertex_ids: tuple
    origin: Vec3
    u: Vec3
    v: Vec3
    length: float
    tip: complex
    height: float
    depth: float
    flap: complex

    def lift(self, z):
        y, inward = z.imag, 0.0
        if y < 0:
            fraction = y / self.flap.imag
            y = fraction * self.tip.imag / 3
            inward = fraction * self.depth
        return (
            self.origin
            + (self.u * z.real + self.v * y - self.u.cross(self.v) * inward)
            * self.length
        )


def _chart(mesh, face, depth, reference):
    a, b = max(
        sides(face),
        key=lambda edge: (mesh.vertices[edge[0]] - mesh.vertices[edge[1]]).norm(),
    )
    c = next(v for v in face if v not in (a, b))
    origin = mesh.vertices[a]
    base, arm = mesh.vertices[b] - origin, mesh.vertices[c] - origin
    length = base.norm()
    u = base * (1 / length)
    v = u.cross(arm).normalized().cross(u)
    tip = complex(arm.dot(u) / length, arm.dot(v) / length)
    height = repeat_height(length, reference)
    depth /= length
    flap = complex((1 + tip.real) / 3, -hypot(tip.imag / 3, depth))
    chart = Chart((a, b, c), origin, u, v, length, tip, height, depth, flap)
    # Reject an unrepresentably thin flap before enumerating the folds on
    # a short shared edge. Even a strip of zero width needs this padding.
    _grid(chart, 0, 0j)
    return chart


def _reserve_site(polys, site):
    """Replace the congruent facet's coplanar fragments with one paper face."""
    if not site:
        return polys
    edges = [(a, (b - a) / abs(b - a)) for (a, _), (b, _) in sides(site)]
    result = [list(site)]
    for poly in polys:
        inside = poly
        outside = []
        for a, d in edges:
            ds = [_cross(d, p - a) for p, _ in inside]
            ds = [0.0 if abs(v) < TOL else v for v in ds]
            if max(ds) <= 0:
                inside = []
                break
            if min(ds) < 0:
                outside.append(_clip(inside, [-v for v in ds]))
                inside = _clip(inside, ds)
        if inside and _area(inside) > TOL**2:
            result.extend(outside)
        else:
            result.append(poly)
    return result


def _tile(chart, placement, phase=0j):
    width, height = placement.width, chart.height / chart.length
    anchors = list(placement.site)
    for x, profile in zip((0, width), placement.junctions):
        if profile:
            anchors.extend((complex(x, y), w) for y, w in profile.turns(height))
    polys = _background(chart, width, phase)
    for a, b in anchors:
        polys = _anchor(polys, a, b)
    result = []
    for poly in polys:
        for axis, limit, sign in (
            ("real", 0, 1),
            ("real", width, -1),
            ("imag", 0, 1),
            ("imag", height, -1),
        ):
            ds = [sign * (getattr(p, axis) - limit) for p, _ in poly]
            ds = [0 if abs(v) < TOL else v for v in ds]
            if max(ds) <= 0:
                poly = []
                break
            if min(ds) < 0:
                poly = _clip(poly, ds)
        if len(poly) >= 3 and _area(poly) > TOL**2:
            # This line becomes the actual 3D hinge of the tuck.
            heights = [0 if abs(w.imag) < TOL else w.imag for _, w in poly]
            if min(heights) < 0 < max(heights):
                result.extend(
                    _clip(poly, ds) for ds in (heights, [-v for v in heights])
                )
            else:
                result.append(poly)
    return _reserve_site(result, placement.site)


def _walk(mesh, root):
    adjacency = [dict() for _ in mesh.faces]
    for edge, fs in mesh.edge_to_faces().items():
        if len(fs) == 2:
            i, j = fs
            adjacency[i][j] = adjacency[j][i] = edge
    if not 0 <= root < len(adjacency):
        raise ValueError("root_face out of range")
    walk = [root]
    unseen = set(range(len(adjacency))) - {root}
    while unseen:
        start = walk[-1]
        available = unseen.intersection(adjacency[start])
        if available:
            nxt = min(
                available, key=lambda i: (len(unseen.intersection(adjacency[i])), i)
            )
            walk.append(nxt)
            unseen.remove(nxt)
            continue
        queue, parent = deque([start]), {start: None}
        while queue:
            here = queue.popleft()
            if here in unseen:
                break
            for nxt in adjacency[here]:
                if nxt not in parent:
                    queue.append(nxt)
                    parent[nxt] = here
        else:
            raise ValueError(
                "No single-sheet solution: the target has disconnected face components"
            )
        path = []
        while here != start:
            path.append(here)
            here = parent[here]
        walk.extend(reversed(path))
        unseen.remove(walk[-1])
    gates = [None, *(adjacency[i][j] for i, j in zip(walk, walk[1:])), None]
    return [(fi, gates[i], gates[i + 1]) for i, fi in enumerate(walk)]


@dataclass
class Tile:
    flat: list
    landing: list
    faces: list
    edges: list
    folds: list
    angles: list
    flap_faces: list


def _assemble(chart, polys, placement):
    flat, landing, faces = [], [], []
    buckets, raw = defaultdict(list), defaultdict(list)
    width, height = placement.width, chart.height / chart.length
    eps = 1e-9

    def node(p, w):
        x, y = round(p.real / eps), round(p.imag / eps)
        for ix in range(x - 1, x + 2):
            for iy in range(y - 1, y + 2):
                for i in buckets.get((ix, iy), ()):
                    if abs(flat[i] - p) < eps:
                        if abs(landing[i] - w) > 5 * eps:
                            raise ValueError("discontinuous tile landing")
                        return i
        i = len(flat)
        buckets[x, y].append(i)
        flat.append(p)
        landing.append(w)
        return i

    signs, flap_faces = [], []
    accepted_area = 0.0
    for poly in polys:
        ring = []
        for p, w in poly:
            i = node(p, w)
            if not ring or ring[-1] != i:
                ring.append(i)
        if len(ring) > 1 and ring[0] == ring[-1]:
            ring.pop()
        if len(set(ring)) < 3:
            continue
        paper_area = sum(
            _cross(flat[a] - flat[ring[0]], flat[b] - flat[ring[0]])
            for a, b in sides(ring)
        )
        if paper_area <= eps**2:
            continue
        accepted_area += paper_area / 2
        target_area = sum(
            _cross(landing[a] - landing[ring[0]], landing[b] - landing[ring[0]])
            for a, b in sides(ring)
        )
        if abs(paper_area - abs(target_area)) > 2e-8 * max(1, paper_area):
            raise ValueError("non-isometric wrap panel")
        # A rigid transform must fit every corner, including diagonals of
        # polygons with more than three sides.
        a = ring[0]
        b = max(ring, key=lambda v: abs(flat[v] - flat[a]))
        base = flat[b] - flat[a]
        for k in ring:
            ratio = (flat[k] - flat[a]) / base
            if target_area < 0:
                ratio = ratio.conjugate()
            if abs(landing[a] + ratio * (landing[b] - landing[a]) - landing[k]) > 2e-8:
                raise ValueError("wrap panel fails rigid transform check")
        for a, b in sides(ring):
            if abs(abs(flat[b] - flat[a]) - abs(landing[b] - landing[a])) > 5 * eps:
                raise ValueError("wrap panel changes length")
            raw[tuple(sorted((a, b)))].append(len(faces))
        signs.append(target_area > 0)
        flap_faces.append(sum(landing[i].imag for i in ring) < 0)
        faces.append(ring)
    # Later cone insertions can leave endpoints on earlier chart edges.
    # Weld these T-junctions into the same edge on both incident polygons.
    ends = {v for edge, fs in raw.items() if len(fs) == 1 for v in edge}
    splits = {}
    for (a, b), fs in raw.items():
        if len(fs) != 1:
            continue
        v = flat[b] - flat[a]
        length = abs(v)
        direction = v / length
        hits = []
        for i in ends:
            arm = (flat[i] - flat[a]) * direction.conjugate()
            if eps < arm.real < length - eps and abs(arm.imag) < eps:
                hits.append((arm.real, i))
        if hits:
            ids = [i for _, i in sorted(hits)]
            splits[a, b] = ids
            splits[b, a] = ids[::-1]
    inc = defaultdict(list)
    for i, ring in enumerate(faces):
        complete = []
        for a, b in sides(ring):
            complete.append(a)
            complete.extend(splits.get((a, b), ()))
        faces[i] = complete
        for a, b in sides(complete):
            inc[tuple(sorted((a, b)))].append(i)
    edge_ids, folds, angles = [], [], []
    for (a, b), fs in inc.items():
        angle = None
        p, q = flat[a], flat[b]
        if len(fs) == 1:
            at_left = max(abs(p.real), abs(q.real)) < eps
            at_right = max(abs(p.real - width), abs(q.real - width)) < eps
            if not (
                at_left
                or at_right
                or max(abs(p.imag), abs(q.imag)) < eps
                or max(abs(p.imag - height), abs(q.imag - height)) < eps
            ):
                raise ValueError("open internal seam in wrap tile")
            profile = (
                placement.junctions[int(at_right)] if at_left or at_right else None
            )
            if profile is not None:
                for i in (a, b):
                    if abs(landing[i] - profile.at(flat[i].imag)) > 1e-8:
                        raise ValueError("neighboring tiles disagree on mesh edge")
            kind = "B"
        elif len(fs) == 2:
            i, j = fs
            if flap_faces[i] != flap_faces[j]:
                surface_normal = chart.u.cross(chart.v)
                flap_normal = chart.u.cross(
                    (chart.v * (chart.tip.imag / 3) - surface_normal * chart.depth)
                    * (1 / chart.flap.imag)
                )
                n, m = (
                    (flap_normal if flap_faces[f] else surface_normal)
                    * (1 if signs[f] else -1)
                    for f in fs
                )
                direction = chart.lift(landing[b]) - chart.lift(landing[a])
                if faces[i][(faces[i].index(a) + 1) % len(faces[i])] != b:
                    direction = direction * (-1)
                if direction.norm() == 0:
                    raise ValueError("zero length tuck hinge")
                angle = -degrees(
                    atan2(direction.normalized().dot(n.cross(m)), n.dot(m))
                )
                kind = "M" if angle < 0 else "V"
            else:
                kind = "U" if signs[i] != signs[j] else "J"
                if kind == "J":
                    angle = 0
        else:
            raise ValueError("non-manifold wrap tile")
        edge_ids.append((a, b))
        folds.append(kind)
        angles.append(angle)
    used = {v for f in faces for v in f}
    if (
        len(used) - len(inc) + len(faces) != 1
        or abs(accepted_area - width * height) > 1e-8
    ):
        raise ValueError("wrap tile does not cover its rectangle")
    # The connected panel map is non-expanding on the convex tile. Fixing
    # these three source anchors forces the whole congruent target triangle.
    for site_point, w in placement.site:
        if not any(
            abs(p - site_point) < 1e-8 and abs(q - w) < 1e-8
            for p, q in zip(flat, landing)
        ):
            raise ValueError("wrap tile lost its rigid target face")
    for w in landing:
        page = (0j, 1 + 0j, chart.tip) if w.imag >= 0 else (1 + 0j, 0j, chart.flap)
        if any(_cross(b - a, w - a) < -1e-8 for a, b in sides(page)):
            raise ValueError("material leaves its certified tuck volume")
    return Tile(flat, landing, faces, edge_ids, folds, angles, flap_faces)


class SurfaceWrap:
    def __init__(self, mesh, root, shape):
        self.walk = _walk(mesh, root)
        edges = {
            e: (mesh.vertices[e[1]] - mesh.vertices[e[0]]).norm()
            for e in mesh.edge_to_faces()
        }
        reference = max(edges.values())
        self.charts = [
            _chart(mesh, f, d, reference) for f, d in zip(mesh.faces, tuck_depths(mesh))
        ]
        self.placements = []
        covered = set()
        entrance = None
        for i, _, right in self.walk:
            c = self.charts[i]
            uv = dict(zip(c.vertex_ids, (0j, 1 + 0j, c.tip)))
            # Orient the exit along the positive boundary of this target
            # triangle; the next strip inherits exactly the same orientation.
            exit_edge = next(
                (e for e in sides(mesh.faces[i]) if tuple(sorted(e)) == right), None
            )
            junctions = tuple(
                EdgeProfile(
                    uv[e[0]],
                    uv[e[1]],
                    repeat_height(edges[tuple(sorted(e))], reference) / c.length,
                )
                if e
                else None
                for e in (entrance, exit_edge)
            )
            self.placements.append(
                place_site(uv, junctions, c.height / c.length, i not in covered)
            )
            covered.add(i)
            entrance = exit_edge
        self.width = sum(
            p.width * self.charts[i].length
            for (i, _, _), p in zip(self.walk, self.placements)
        )
        # The top row may be trimmed to the square. Keep every designated
        # surface triangle and one full traversal of every connection.
        if shape == "square":
            top = max(
                self.charts[i].length
                * max(
                    [p.imag for p, _ in layout.site]
                    + [g.pitch - g.slack for g in layout.junctions if g]
                )
                for (i, _, _), layout in zip(self.walk, self.placements)
            )
            if self.width < top:
                last = self.placements[-1]
                length = self.charts[self.walk[-1][0]].length
                self.placements[-1] = replace(
                    last, width=last.width + (top - self.width) / length
                )
                self.width = top
        self.height = (
            self.width if shape == "square" else max(c.height for c in self.charts)
        )
        self.shape = shape
        self.warnings = [
            *mesh.warnings,
            "面の裏にひだを配置し、一部の紙は表面にも重なります。層の順序、180度折りの山谷、実際の折り手順は未検証です。",
            "FOLDは各区間の平面・折り後のタイルと、用紙全体への反復配置を収録します。",
        ]

    def tiles(self):
        x = 0.0
        for (i, _, _), placement in zip(self.walk, self.placements):
            c = self.charts[i]
            # Moving the arbitrary background grid avoids nearly coincident
            # crease intersections without moving the facet or its seams.
            for phase in (0j, 0.173 + 0.317j, 0.419 + 0.113j):
                polys = _tile(c, placement, phase)
                try:
                    tile = _assemble(c, polys, placement)
                    break
                except ValueError as exc:
                    error = exc
            else:
                raise ValueError(f"surface wrap face {i}: {error}") from error
            yield x, i, c, placement, tile
            x += placement.width * c.length
