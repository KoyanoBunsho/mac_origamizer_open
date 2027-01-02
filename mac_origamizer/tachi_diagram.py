"""Adaptive digons and the Voronoi crease graph of a Tachi molecule map."""

from collections import defaultdict
from math import atan2, pi, sin

import numpy as np
from scipy.spatial import Delaunay, QhullError

from .geometry import Vec2, polygon_area_2d
from .mesh import sides, paper_boundary
from .unfold import CreaseSegment, Face2D, UnfoldedPattern

MAX_SITES = 2048


def _divide(cell, theta, count):
    """Insert zero-area digons along concentric arcs (§7.1)."""
    a, c, h, b = cell
    lines = [(a, b)]
    for i in range(1, count):
        half = theta / 2
        angle = half * i / count
        scale = sin(angle) / sin(half) if half else i / count
        lines.append(
            tuple(p + (q - p).rotate(half - angle) * scale for p, q in ((a, c), (b, h)))
        )
    lines.append((c, h))
    return lines


def _sites(fan, lines):
    sites, ids = [], []
    for k, sign, _ in fan:
        if k >= len(lines):
            # The free chord joins the incoming and outgoing boundary digons.
            sites.append(lines[fan[-1][0]][-1][1])
            ids.append(None)
        else:
            n = len(lines[k]) - 1
            for j in reversed(range(n)) if sign > 0 else range(n):
                sites.append(lines[k][j + 1][0] if sign > 0 else lines[k][j][1])
                ids.append((k, j, sign))
    return sites, ids


def _violations(sites, ids, gamma):
    # The largest inscribed angle subtended by an oriented side selects
    # the incident Delaunay triangle. Also check the empty-circle condition
    # on the opposite side, since a subdivided arc can be concave.
    z = np.array([complex(p.x, p.y) for p in sites])
    a = z[:, None] - z[None, :]
    products = np.roll(a, -1, axis=0) * a.conj()
    angles = np.arctan2(products.imag, products.real)
    idx = np.arange(len(z))
    angles[idx, idx] = angles[idx, (idx + 1) % len(z)] = 0
    high, low = angles.max(axis=1), angles.min(axis=1)
    for i, entry in enumerate(ids):
        if entry is None:
            continue
        k = entry[0]
        if high[i] - low[i] > pi + 1e-8 or high[i] > pi / 2 + gamma[k] + 1e-8:
            yield k


def _half_angle(pairs):
    (a, b), (c, h) = pairs[:2]
    return atan2(((a - b) + (c - h)).norm(), (a - c).norm() + (b - h).norm())


def _reduce_splits(mapping, counts, adjacent, lines, rings, gamma):
    """Try smaller equal subdivisions, holding every other edge fixed.

    Arc feasibility need not be monotone. Test each count and all sides
    in both affected fans. Each accepted move strictly lowers the total.
    """
    changed = True
    while changed:
        changed = False
        for k, old in enumerate(lines):
            for count in range(int(counts[k]), len(old) - 1):
                lines[k] = _divide(mapping.cells[k], mapping.theta[k], count)
                gamma[k] = _half_angle(lines[k])
                trial = {i: _sites(mapping.fans[i], lines) for i in adjacent[k]}
                if all(
                    next(_violations(*ring, gamma), None) is None
                    for ring in trial.values()
                ):
                    for i, ring in trial.items():
                        rings[i] = ring
                    changed = True
                    break
            else:
                lines[k] = old
                gamma[k] = _half_angle(old)


def _split(mapping, minimum=1, *, compact=False):
    counts = np.broadcast_to(minimum, (len(mapping.cells),))
    lines = [
        _divide(cell, theta, int(count))
        for cell, theta, count in zip(mapping.cells, mapping.theta, counts)
    ]
    adjacent = defaultdict(list)
    for i, fan in enumerate(mapping.fans):
        for k, _, _ in fan:
            adjacent[k].append(i)
    gamma = [0.0] * len(lines)
    refresh = set(range(len(lines)))
    rings = [None] * len(mapping.fans)
    initial = 0
    for step in range(32):
        active = set()
        for k in refresh:
            active.update(adjacent[k])
            gamma[k] = _half_angle(lines[k])
        bad = set()
        for i in active:
            if (
                sum(
                    len(lines[k]) - 1 if k < len(lines) else 1
                    for k, _, _ in mapping.fans[i]
                )
                > MAX_SITES
            ):
                raise ValueError("too many sites in a vertex molecule")
            rings[i] = _sites(mapping.fans[i], lines)
            bad.update(_violations(*rings[i], gamma))
        if step == 0:
            initial = len(bad)
        if not bad:
            if compact:
                _reduce_splits(mapping, counts, adjacent, lines, rings, gamma)
            return lines, rings, initial
        refresh = set()
        for k in bad:
            count = 2 * (len(lines[k]) - 1)
            if count <= 128:
                lines[k] = _divide(mapping.cells[k], mapping.theta[k], count)
                refresh.add(k)
        if len(refresh) != len(bad):
            break
    raise ValueError(
        f"edge splitting left {len(bad)} unresolved edges (condition 9 or Delaunay)"
    )


def _circumcenter(a, b, c):
    u, v = b - a, c - a
    det = 2 * u.cross(v)
    if det <= 0:
        raise ValueError("degenerate Delaunay triangle")
    return a + Vec2(
        u.dot(u) * v.y - v.dot(v) * u.y, v.dot(v) * u.x - u.dot(u) * v.x
    ) * (1 / det)


def _centers(sites):
    # The convex hull also contains the outside of concave digon arcs.
    # Flood only the interior across non-boundary Delaunay edges.
    n = len(sites)
    if n == 3:
        triangles = [(0, 1, 2)]
    else:
        xy = np.array([(p.x, p.y) for p in sites])
        try:
            triangles = Delaunay(
                (xy - xy[0]) / np.ptp(xy, axis=0).max()
            ).simplices.tolist()
        except QhullError as exc:
            raise ValueError(
                "vertex sites do not admit a stable Delaunay triangulation"
            ) from exc
    thirds = {
        (a, b): c
        for u, v, w in triangles
        for a, b, c in ((u, v, w), (v, w, u), (w, u, v))
    }
    boundary = set(sides(list(range(n))))
    centers = {}
    pending = list(boundary)
    while pending:
        a, b = pending.pop()
        if (a, b) in centers:
            continue
        if (a, b) not in thirds:
            raise ValueError("missing Delaunay edge after splitting")
        c = thirds[a, b]
        p = _circumcenter(sites[a], sites[b], sites[c])
        for i, j in ((a, b), (b, c), (c, a)):
            centers[i, j] = p
            if (i, j) not in boundary:
                pending.append((j, i))
    if len(centers) != 3 * (n - 2):
        raise ValueError("invalid vertex triangulation")
    return centers


class _Diagram:
    def __init__(self, tol):
        self.tol = tol
        self.grid = defaultdict(list)
        self.points = []
        self.faces = []
        self.sources = []
        self.kinds = {}

    def node(self, p):
        x, y = round(p.x / self.tol), round(p.y / self.tol)
        for i in range(x - 1, x + 2):
            for j in range(y - 1, y + 2):
                for v in self.grid.get((i, j), ()):
                    if (self.points[v] - p).norm() < self.tol:
                        return v
        self.grid[x, y].append(len(self.points))
        self.points.append(p)
        return len(self.points) - 1

    def panel(self, poly, kinds, clips=(), source=None):
        # Clip a Voronoi cell at an open paper edge. Each label belongs
        # to the side ending at the corresponding vertex.
        corners = list(zip(poly, kinds[-1:] + kinds[:-1]))
        for a, b in clips:
            d = (b - a).normalized()
            result = []
            for (p, _), (q, kind) in sides(corners):
                u, v = (d.cross(z - a) for z in (p, q))
                if abs(u) < self.tol:
                    u = 0.0
                if abs(v) < self.tol:
                    v = 0.0
                if u * v < 0:
                    result.append(
                        (p + (q - p) * (u / (u - v)), kind if u > 0 else "boundary")
                    )
                if v >= 0:
                    result.append((q, kind if u >= 0 or v > 0 else "boundary"))
            corners = result
        nodes = [(self.node(p), k) for p, k in corners]
        ids = []
        for (i, _), (j, kind) in sides(nodes):
            if i != j:
                ids.append(i)
                self.kinds[min(i, j), max(i, j)] = kind
        if len(ids) < 3:
            return
        # A half-trapezoid can have a reflex corner at a Voronoi spoke.
        for pos in range(len(ids)):
            seq = ids[pos:] + ids[:pos]
            triangles = [(seq[0], u, v) for u, v in zip(seq[1:], seq[2:])]
            if all(
                (self.points[b] - self.points[a]).cross(self.points[c] - self.points[a])
                > 0
                for a, b, c in triangles
            ):
                break
        else:
            raise ValueError("inverted Voronoi panel")
        for tri in triangles:
            self.faces.append(
                Face2D(len(self.faces), tri, tuple(self.points[i] for i in tri))
            )
            self.sources.append(source)

    def pattern(self, mapping, warnings):
        incidence = defaultdict(list)
        for face in self.faces:
            for i, j in sides(face.vertex_ids):
                incidence[min(i, j), max(i, j)].append(face.face_index)
        loop = paper_boundary([f.vertex_ids for f in self.faces])
        # With consistently oriented triangles, a convex boundary of
        # winding one and paired interior edges rule out global overlap.
        outline = [self.points[i] for i in loop]
        vectors = [(b - a).normalized() for a, b in sides(outline)]
        turns = [atan2(a.cross(b), a.dot(b)) for a, b in sides(vectors)]
        if min(turns) < -1e-6 or abs(sum(turns) - 2 * pi) > 1e-7:
            raise ValueError("nonconvex boundary after Voronoi clipping")
        if len(self.points) - len(incidence) + len(self.faces) != 1:
            raise ValueError("Voronoi panels do not form a disk")
        area = polygon_area_2d(mapping.outline)
        total = sum(polygon_area_2d(f.points) for f in self.faces)
        if abs(total - area) > 1e-8 * area:
            raise ValueError("Voronoi panels do not cover the mapped paper")
        creases = []
        for (i, j), group in incidence.items():
            if len(group) > 2:
                raise ValueError("overlapping tuck panels")
            kind = "boundary" if len(group) == 1 else self.kinds.get((i, j), "join")
            if kind == "boundary" and len(group) == 2:
                raise ValueError("internal edge marked as a paper boundary")
            angle = 180.0 if kind == "tuck_valley" else 0.0 if kind == "join" else None
            creases.append(
                CreaseSegment(
                    self.points[i], self.points[j], kind, (i, j), angle, tuple(group)
                )
            )
        return UnfoldedPattern(
            self.faces,
            creases,
            warnings,
            surface_sources=self.sources,
            paper_shape="convex",
        )


def subdivide(mapping, minimum=1):
    """Collect paired triangles and mirror walls, including exterior clipping."""
    lines, rings, before = _split(mapping, minimum)
    caps = {}
    vertices = []
    for sites, ids in rings:
        centers = _centers(sites)
        clips = []
        ridges = []
        if ids[0] is None:
            a, b = sites[:2]
            clips = [(a, b)]
            p = centers[0, 1]
            # A circumcenter beyond the paper edge is handled by clipping
            # the adjacent cells, without inserting an inverted triangle.
            if (b - a).cross(p - a) > mapping.scale * 1e-8 * (b - a).norm():
                ridges.append((a, b, (a + b) * 0.5, p))
        for i, key in enumerate(ids):
            if key is not None:
                caps[key] = (centers[i, (i + 1) % len(sites)], clips)
        for (i, j), p in centers.items():
            if i < j and (j, i) in centers:
                q = centers[j, i]
                if (p - q).norm() > mapping.scale * 1e-8:
                    ridges.append((sites[i], sites[j], q, p))
        vertices.append((next(key for key in ids if key), ridges, clips))
    walls = []
    for k, pairs in enumerate(lines):
        for j, ((a, b), (c, h)) in enumerate(zip(pairs, pairs[1:])):
            p, first = caps[k, j, 1]
            q, second = caps[k, j, -1]
            walls.append((k, a, b, c, h, p, q, first + second))
    return vertices, walls, before


def diagram(mapping, minimum=1):
    vertices, walls, before = subdivide(mapping, minimum)
    paper = _Diagram(mapping.scale * 1e-8)
    mountain, valley = "tuck_mountain", "tuck_valley"
    for f in mapping.faces:
        paper.panel(f.points, ["mountain"] * 3, source=f.face_index)
    for _, ridges, clips in vertices:
        for a, b, p, q in ridges:
            paper.panel([a, p, q], [mountain, valley, mountain], clips)
            paper.panel([b, q, p], [mountain, valley, mountain], clips)
    for _, a, b, c, h, p, q, clips in walls:
        paper.panel([a, p, q, b], [mountain, valley, mountain, "mountain"], clips)
        paper.panel([c, h, q, p], ["mountain", mountain, valley, mountain], clips)
    warnings = [
        "2D study only. Crimps, 3D containment and layer order remain unverified.",
        f"Edge molecules {mapping.n} → {len(walls)}. Initial conflicts {before}. Final condition (9) violations 0.",
    ]
    return paper.pattern(mapping, warnings)
