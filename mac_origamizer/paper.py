"""Fold a rectangular blank down to an existing convex single-sheet pattern."""

from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass
from math import floor

from .geometry import Vec2, Vec3, polygon_area_2d
from .mesh import sides
from .unfold import CreaseSegment, Face2D, UnfoldedPattern

# All clipping and welding is done in units of the longer side of the paper.
EPS = 1e-10


def _hull(points):
    points = sorted(set(points), key=lambda p: (p.x, p.y))

    def half(sequence):
        chain = []
        for p in sequence:
            while len(chain) >= 2:
                e = chain[-1] - chain[-2]
                v = p - chain[-1]
                if e.cross(v) > EPS * e.norm() * v.norm():
                    break
                chain.pop()
            chain.append(p)
        return chain

    return half(points)[:-1] + half(reversed(points))[:-1]


def _paper_frame(hull, shape):
    # Try the original axes, edge-aligned boxes and diagonal alignments.
    axes = [Vec2(1, 0)]
    for a, b in sides(hull):
        e = (b - a).normalized()
        axes.append(e)
        if shape == "square":
            axes.append(Vec2(e.x - e.y, e.x + e.y).normalized())
    best = None
    for u in axes:
        v = Vec2(-u.y, u.x)
        xs, ys = [p.dot(u) for p in hull], [p.dot(v) for p in hull]
        w, h = max(xs) - min(xs), max(ys) - min(ys)
        if shape == "square":
            w = h = max(w, h)
        if best is None or w * h < best[0] * (1 - EPS):
            left, bottom = (min(xs) + max(xs) - w) / 2, (min(ys) + max(ys) - h) / 2
            best = w * h, u, v, left, bottom, w, h
    _, u, v, left, bottom, w, h = best
    scale = max(w, h)

    def transform(p):
        return Vec2((p.dot(u) - left) / scale, (p.dot(v) - bottom) / scale)

    return transform, scale, w / scale, h / scale


@dataclass(frozen=True)
class _Point:
    paper: Vec2
    landing: Vec2  # position in the plane after the margin folds


def _split(poly, origin, normal):
    inside, outside = [], []
    ds = [(p.landing - origin).dot(normal) for p in poly]
    ds = [0.0 if abs(d) <= EPS else d for d in ds]
    if min(ds) >= 0:
        return poly, []
    if max(ds) <= 0:
        return [], poly
    for i, p in enumerate(poly):
        d, prev = ds[i], ds[i - 1]
        if d * prev < 0:
            q = poly[i - 1]
            t = prev / (prev - d)
            cut = _Point(
                q.paper + (p.paper - q.paper) * t,
                q.landing + (p.landing - q.landing) * t,
            )
            inside.append(cut)
            outside.append(cut)
        if d >= 0:
            inside.append(p)
        if d <= 0:
            outside.append(p)
    return inside, outside


def _inward(a, b):
    e = (b - a).normalized()
    return Vec2(-e.y, e.x)


def _fold_margins(hull, w, h):
    corners = [Vec2(0, 0), Vec2(w, 0), Vec2(w, h), Vec2(0, h)]
    cells = [([_Point(p, p) for p in corners], 0)]
    lines = [(a, _inward(a, b)) for a, b in sides(hull)]
    step = 0
    while True:
        previous = step
        for origin, n in lines:
            pieces = []
            moved = False
            for poly, history in cells:
                inside, outside = _split(poly, origin, n)
                if inside:
                    pieces.append((inside, history))
                if outside:
                    # Fold the whole outside packet behind the inside half-plane.
                    moved = True
                    reflected = [
                        _Point(
                            p.paper, p.landing - n * (2 * (p.landing - origin).dot(n))
                        )
                        for p in outside
                    ]
                    pieces.append((reflected, history | (1 << step)))
            cells = pieces
            if moved:
                step += 1
            if len(cells) > 4096 or step > 4096:
                raise ValueError(
                    "the paper margin requires too many folds for this layout"
                )
        if previous == step:
            return cells


class _Nodes:
    def __init__(self, w, h, scale):
        self.w, self.h, self.scale = w, h, scale
        self.flat, self.folded = [], []
        self.bins = defaultdict(list)

    def add(self, p, target):
        def snap(value, limit):
            if abs(value) < EPS:
                return 0.0
            if abs(value - limit) < EPS:
                return limit
            return value

        p = Vec2(snap(p.x, self.w), snap(p.y, self.h))
        x, y = floor(p.x / EPS), floor(p.y / EPS)
        for i in range(x - 1, x + 2):
            for j in range(y - 1, y + 2):
                for node in self.bins.get((i, j), ()):
                    if (self.flat[node] - p).norm() <= EPS:
                        if (self.folded[node] - target).norm() > self.scale * 1e-8:
                            raise ValueError("discontinuous folded margin")
                        return node
        node = len(self.flat)
        self.bins[x, y].append(node)
        self.flat.append(p)
        self.folded.append(target)
        return node


def _overlay(pattern, transform, cells, nodes):
    fragments = []
    for fi, face in enumerate(pattern.faces):
        a, b, c = map(transform, face.points)
        ta, tb, tc = (pattern.folded_vertices[i] for i in face.vertex_ids)
        ab, ac = b - a, c - a
        det = ab.cross(ac)
        clips = [(p, _inward(p, q)) for p, q in sides((a, b, c))]
        for cell, history in cells:
            poly = cell
            for origin, normal in clips:
                poly, _ = _split(poly, origin, normal)
                if len(poly) < 3:
                    break
            if len(poly) < 3 or polygon_area_2d([p.paper for p in poly]) <= EPS**2:
                continue
            ids = []
            for p in poly:
                offset = p.landing - a
                target = (
                    ta
                    + (tb - ta) * (offset.cross(ac) / det)
                    + (tc - ta) * (ab.cross(offset) / det)
                )
                node = nodes.add(p.paper, target)
                if not ids or node != ids[-1]:
                    ids.append(node)
            if ids and ids[0] == ids[-1]:
                ids.pop()
            if len(ids) >= 3 and len(set(ids)) == len(ids):
                fragments.append((ids, fi, history))
    return fragments


def _triangulate(fragments, nodes):
    # A reflected crease can end on the middle of the adjacent cell's edge.
    # Insert that vertex on both sides before triangulating the material.
    counts = Counter(
        tuple(sorted(pair)) for ids, _, _ in fragments for pair in sides(ids)
    )
    ends = {v for edge, count in counts.items() if count == 1 for v in edge}
    splits = {}
    for (a, b), count in counts.items():
        if count != 1:
            continue
        p, q = nodes.flat[a], nodes.flat[b]
        e = q - p
        length = e.norm()
        direction = e * (1 / length)
        hits = []
        for v in ends - {a, b}:
            arm = nodes.flat[v] - p
            t = arm.dot(direction)
            if EPS < t < length - EPS and abs(arm.cross(direction)) <= EPS:
                hits.append((t, v))
        if hits:
            ordered = [v for _, v in sorted(hits)]
            splits[a, b] = ordered
            splits[b, a] = ordered[::-1]
    panels, owners = [], []
    for ids, fi, history in fragments:
        ring = []
        for a, b in sides(ids):
            ring.append(a)
            ring.extend(splits.get((a, b), ()))
        if len(ring) == 3:
            triangles = [tuple(ring)]
        else:
            weight = 1 / len(ring)
            p = sum((nodes.flat[i] for i in ring), Vec2(0, 0)) * weight
            anchor = nodes.folded[ring[0]]
            target = (
                anchor
                + sum((nodes.folded[i] - anchor for i in ring), Vec3(0, 0, 0)) * weight
            )
            center = nodes.add(p, target)
            triangles = [(a, b, center) for a, b in sides(ring)]
        panels.extend(triangles)
        owners.extend([(fi, history)] * len(triangles))
    return panels, owners


def _on_border(p, q, w, h):
    return (p.x == q.x and p.x in (0.0, w)) or (p.y == q.y and p.y in (0.0, h))


def rectangular_paper(pattern: UnfoldedPattern, shape: str) -> UnfoldedPattern:
    """Pull the base crease pattern back through successive flat margin folds."""
    if shape not in ("square", "rectangle"):
        raise ValueError("expected square or rectangle paper")
    if pattern.folded_vertices is None or pattern.surface_sources is None:
        raise ValueError("paper margins require a folded single-sheet pattern")
    hull = _hull(p for face in pattern.faces for p in face.points)
    transform, scale, w, h = _paper_frame(hull, shape)
    cells = _fold_margins([transform(p) for p in hull], w, h)
    nodes = _Nodes(w, h, scale)
    fragments = _overlay(pattern, transform, cells, nodes)
    panels, owners = _triangulate(fragments, nodes)
    incidence = defaultdict(list)
    area = 0.0
    for i, ids in enumerate(panels):
        a, b, c = (nodes.flat[v] for v in ids)
        signed_area = (b - a).cross(c - a) / 2
        if signed_area <= 0:
            raise ValueError("inverted paper panel")
        area += signed_area
        for u, v in sides(ids):
            flat = (nodes.flat[u] - nodes.flat[v]).norm() * scale
            folded = (nodes.folded[u] - nodes.folded[v]).norm()
            if abs(flat - folded) > scale * 1e-8:
                raise ValueError("paper margin fails folded length check")
            incidence[tuple(sorted((u, v)))].append(i)
    if (
        abs(area - w * h) > EPS * 10 * w * h
        or len(nodes.flat) - len(incidence) + len(panels) != 1
    ):
        raise ValueError("panels do not tile the rectangular paper")
    original = {
        tuple(sorted(c.face_ids)): c for c in pattern.creases if len(c.face_ids) == 2
    }
    coords = [p * scale for p in nodes.flat]
    creases = []
    for (u, v), fs in incidence.items():
        border = _on_border(nodes.flat[u], nodes.flat[v], w, h)
        if len(fs) != (1 if border else 2):
            raise ValueError("paper has an open seam or an invalid outer edge")
        angle, kind = 0.0, "boundary"
        if not border:
            (a, ha), (b, hb) = (owners[i] for i in fs)
            if ha != hb:
                # The first differing reflection made this fully folded crease.
                # Its sign depends on which side of the paper was up at that step.
                first = (ha ^ hb) & -(ha ^ hb)
                reversed_before = (ha & (first - 1)).bit_count() % 2
                angle = 180.0 if reversed_before else -180.0
                kind = "tuck_valley" if angle > 0 else "tuck_mountain"
            elif a == b:
                kind = "join"
            else:
                crease = original.get(tuple(sorted((a, b))))
                if crease is None:
                    raise ValueError("margin does not meet a base crease continuously")
                angle = crease.angle * (-1 if ha.bit_count() % 2 else 1)
                kind = crease.kind
                if angle:
                    prefix = "tuck_" if ha or kind.startswith("tuck_") else ""
                    kind = prefix + ("mountain" if angle < 0 else "valley")
        creases.append(
            CreaseSegment(coords[u], coords[v], kind, (u, v), angle, tuple(fs))
        )
    return UnfoldedPattern(
        [Face2D(i, ids, tuple(coords[v] for v in ids)) for i, ids in enumerate(panels)],
        creases,
        pattern.warnings.copy(),
        pattern.unit,
        dict(enumerate(nodes.folded)),
        [None if hist else pattern.surface_sources[i] for i, hist in owners],
        paper_shape=shape,
    )
