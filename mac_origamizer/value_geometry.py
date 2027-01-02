"""Exact geometry for area bounds, using a common integer coordinate grid."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product

from .origamizer_exact import _check_facet, dot, edges, norm2, sub


def _component(start, graph):
    seen = {start}
    stack = [start]
    while stack:
        for v in graph[stack.pop()]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return seen


def disk_topology(points, faces, cuts):
    """Split the link of each vertex at cut edges. Return original vertex IDs.

    Each cut contributes two sides, even for a single slit whose endpoints
    are both unsplit. Connectivity and Euler characteristic are checked on
    the resulting surface. Embedded geometry remains an input precondition.
    """
    incidence = defaultdict(list)
    at = [set() for _ in points]
    for fi, face in enumerate(faces):
        if (
            len(face) < 3
            or len(set(face)) != len(face)
            or any(type(i) is not int or not 0 <= i < len(points) for i in face)
        ):
            raise ValueError("Invalid face indices.")
        _check_facet([points[i] for i in face])
        for a, b in edges(face):
            incidence[min(a, b), max(a, b)].append(fi)
            at[a].add(fi)
    seams = {tuple(sorted(e)) for e in cuts}
    if not seams <= incidence.keys() or not all(at):
        raise ValueError("Unknown cut edge or unused vertex.")
    dual = defaultdict(set)
    links = [defaultdict(set) for _ in points]
    boundary, interior = [], []
    sides = []
    for edge, owners in incidence.items():
        if len(owners) > 2:
            raise ValueError("Nonmanifold edge.")
        if len(owners) == 1 or edge in seams:
            boundary.append(edge)
            sides.extend((*edge, k) for k in owners)
        else:
            interior.append(edge)
            a, b = owners
            dual[a].add(b)
            dual[b].add(a)
            for v in edge:
                links[v][a].add(b)
                links[v][b].add(a)
    if not boundary or len(_component(0, dual)) != len(faces):
        raise ValueError("The cut must give a connected surface with boundary.")
    # Preserve the original ID for the first copy of each vertex.
    sources = list(range(len(points)))
    corner = {}
    for i, fan in enumerate(at):
        first = True
        while fan:
            component = _component(min(fan), links[i])
            if not first and not seams:
                raise ValueError("Disconnected vertex fan.")
            copy = i if first else len(sources)
            if not first:
                sources.append(i)
            for fi in component:
                corner[i, fi] = copy
            fan.difference_update(component)
            first = False
    degree = Counter(corner[v, fi] for i, j, fi in sides for v in (i, j))
    if (
        any(d != 2 for d in degree.values())
        or len(sources) - len(interior) - len(sides) + len(faces) != 1
    ):
        raise ValueError("The cut must give a topological disk.")
    return sources, corner, set(degree), boundary, interior, len(sides)


def _segment(p, a, b):
    v, w = sub(b, a), sub(p, a)
    x, den = dot(v, w), norm2(v)
    if x <= 0:
        return norm2(w)
    if x >= den:
        return norm2(sub(p, b))
    return norm2(w) - F(x * x, den)


def _triangle(p, a, b, c):
    u, v, w = sub(b, a), sub(c, a), sub(p, a)
    uu, vv, uv, uw, vw = norm2(u), norm2(v), dot(u, v), dot(u, w), dot(v, w)
    den = uu * vv - uv * uv
    left = vv * uw - uv * vw
    right = uu * vw - uv * uw
    if left >= 0 and right >= 0 and left + right <= den:
        return norm2(w) - F(left * uw + right * vw, den)
    return min(_segment(p, x, y) for x, y in ((a, b), (b, c), (c, a)))


class DistanceIndex:
    """Exact nearest segment/triangle search with bounding-box pruning."""

    def __init__(self, items):
        self.low = tuple(
            min(a) for a in zip(*(p for _, simplex in items for p in simplex))
        )
        self.high = tuple(
            max(a) for a in zip(*(p for _, simplex in items for p in simplex))
        )
        self.leaf = len(items) <= 4
        if self.leaf:
            self.items = items
        else:
            axis = max(range(3), key=lambda i: self.high[i] - self.low[i])
            ordered = sorted(items, key=lambda pair: sum(p[axis] for p in pair[1]))
            m = len(items) // 2
            self.children = (DistanceIndex(ordered[:m]), DistanceIndex(ordered[m:]))

    def _bound(self, p):
        return sum(
            max(lo - x, 0, x - hi) ** 2 for lo, x, hi in zip(self.low, p, self.high)
        )

    def distance2(self, p, exclude=None, best=None):
        if self.leaf:
            for face, points in self.items:
                if exclude is not None and exclude in face:
                    continue
                d = (_segment if len(points) == 2 else _triangle)(p, *points)
                if best is None or d < best:
                    best = d
        else:
            for child in sorted(self.children, key=lambda box: box._bound(p)):
                if best is None or child._bound(p) < best:
                    best = child.distance2(p, exclude, best)
        return best


def box_min_side_sq(V, faces):
    """Recognize a closed box cut along its edges; no face subdivisions."""
    if len(faces) != 6 or any(len(f) != 4 for f in faces) or len(set(V)) != 8:
        return None
    neighbors = defaultdict(set)
    physical_edges = defaultdict(int)
    for f in faces:
        for i, j in edges(f):
            a, b = V[i], V[j]
            neighbors[a].add(b)
            neighbors[b].add(a)
            physical_edges[tuple(sorted((a, b)))] += 1
    if any(n != 2 for n in physical_edges.values()) or any(
        len(n) != 3 for n in neighbors.values()
    ):
        return None
    a = V[0]
    axes = [sub(p, a) for p in neighbors[a]]
    if any(dot(u, v) for i, u in enumerate(axes) for v in axes[:i]):
        return None
    points = {
        tuple(a[i] + sum(t * u[i] for t, u in zip(bits, axes)) for i in range(3))
        for bits in product((0, 1), repeat=3)
    }
    if points != set(V):
        return None
    moves = set(axes) | {tuple(-x for x in u) for u in axes}
    if not all(sub(x, y) in moves for x, y in physical_edges):
        return None
    return min(map(norm2, axes))
