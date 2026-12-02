"""A square tiled by vertical strips of material folded onto adjacent mesh faces.

Within one tile the map takes values in a target triangle and its reverse-side flap. Brehm's
piecewise-isometric extension fixes a congruent copy of the target and imposes
the same unit-speed accordion on each side of a shared mesh edge. Repeating
each tile with alternating reflections fills the entire blank.
"""

from __future__ import annotations

from collections import defaultdict, deque
from dataclasses import dataclass
from math import atan2, ceil, degrees, floor, hypot, log2

from .geometry import Vec3
from .mesh import sides
from .tuck_volume import tuck_depths

TOL = 2e-11  # coordinates inside each tile use the longest target edge as unit


def _cross(a, b):
    return a.real * b.imag - a.imag * b.real


def _area(poly):
    a = poly[0][0]
    return sum(_cross(p[0] - a, q[0] - a) for p, q in zip(poly[1:], poly[2:])) / 2


def _clip(poly, distances):
    """Clip a chart to d >= 0. Interpolate in both paper and target planes."""
    result = []
    for i, (p, w) in enumerate(poly):
        a, b = distances[i - 1], distances[i]
        if a * b < 0:
            t = a / (a - b)
            q, z = poly[i - 1]
            result.append((q + (p - q) * t, z + (w - z) * t))
        if b >= 0:
            result.append((p, w))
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
        ds = [abs(w - b) ** 2 - abs(p - a) ** 2 for p, w in poly]
        ds = [0 if abs(v) < TOL else v for v in ds]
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
        inner = _clip(poly, ds)
        for (p, w), (q, z) in sides(inner):
            if (
                abs(abs(w - b) ** 2 - abs(p - a) ** 2) < 5 * TOL
                and abs(abs(z - b) ** 2 - abs(q - a) ** 2) < 5 * TOL
                and _cross(p - a, q - a) > TOL**2
            ):
                fans.append([(a, b), (p, w), (q, z)])
    return kept + fans


def _background(width, height, tip):
    # An accordion in each coordinate fits the whole plane into a rectangle
    # inside the unfolded reverse-side flap. Insertions stay in the convex
    # union of the surface triangle and the flap across its longest edge.
    sx, sy = 0.5, abs(tip.imag) * 0.5
    left = tip.real * 0.5
    charts = []
    rows = range(floor(-1.1 / sy), ceil((height + 1.1) / sy))
    cols = range(floor(-1.1 / sx), ceil((width + 1.1) / sx))
    if rows.stop - rows.start > 100_000 // len(cols):
        raise ValueError("細長い三角面のひだが1区間の計算容量を超えました。")
    for j in rows:
        for i in cols:
            charts.append(
                [
                    (
                        complex(col * sx, row * sy),
                        complex(left + (col % 2) * sx, -(row % 2) * sy),
                    )
                    for col, row in ((i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1))
                ]
            )
    return charts


def _gate(edge, uv, height, step, x):
    a, b = (uv[v] for v in edge)
    direction = (b - a) / abs(b - a)
    mid = (a + b) * 0.5
    n = round(height / step)
    for i in range(n + 1):
        yield complex(x, i * step), mid + direction * (step * (0.5 if i % 2 else -0.5))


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


def _chart(mesh, face, depth):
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
    height = 2.0 ** ceil(log2(1.2 * tip.imag * length))
    depth /= length
    flap = complex((1 + tip.real) / 3, -hypot(tip.imag / 3, depth))
    return Chart((a, b, c), origin, u, v, length, tip, height, depth, flap)


def _tile(chart, gates, steps):
    width, height, tip = 3.5, chart.height / chart.length, chart.tip
    uv = dict(zip(chart.vertex_ids, (0j, 1 + 0j, tip)))
    offset = complex((width - 1) * 0.5, (height - tip.imag) * 0.5)
    anchors = [(p + offset, p) for p in uv.values()]
    for x, edge in zip((0, width), gates):
        if edge is not None:
            anchors.extend(_gate(edge, uv, height, steps[edge] / chart.length, x))
    polys = _background(width, height, chart.flap)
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
    return result, offset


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


def _assemble(chart, polys, offset, gates, steps):
    flat, landing, faces = [], [], []
    buckets, raw = defaultdict(list), defaultdict(list)
    width, height = 3.5, chart.height / chart.length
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
    uv = dict(zip(chart.vertex_ids, (0j, 1 + 0j, chart.tip)))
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
            gate = gates[int(at_right)] if at_left or at_right else None
            if gate is not None:
                u, v = (uv[k] for k in gate)
                step = steps[gate] / chart.length
                for i in (a, b):
                    y = flat[i].imag
                    wave = step * 0.5 - abs(y % (2 * step) - step)
                    expected = (u + v) * 0.5 + (v - u) / abs(v - u) * wave
                    if abs(landing[i] - expected) > 1e-8:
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
    for w in uv.values():
        if not any(
            abs(p - offset - w) < 1e-8 and abs(q - w) < 1e-8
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
        self.charts = [
            _chart(mesh, f, d) for f, d in zip(mesh.faces, tuck_depths(mesh))
        ]
        self.steps = {}
        edge_faces = mesh.edge_to_faces()
        for _, left, right in self.walk:
            for edge in (left, right):
                if edge is None or edge in self.steps:
                    continue
                i, j = edge_faces[edge]
                length = (mesh.vertices[edge[1]] - mesh.vertices[edge[0]]).norm()
                self.steps[edge] = 2.0 ** floor(
                    log2(min(self.charts[i].height, self.charts[j].height, length))
                )
        self.width = sum(3.5 * self.charts[i].length for i, _, _ in self.walk)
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
        for i, left, right in self.walk:
            c = self.charts[i]
            polys, offset = _tile(c, (left, right), self.steps)
            try:
                tile = _assemble(c, polys, offset, (left, right), self.steps)
            except ValueError as exc:
                raise ValueError(f"surface wrap face {i}: {exc}") from exc
            yield x, i, c, tile
            x += 3.5 * c.length
