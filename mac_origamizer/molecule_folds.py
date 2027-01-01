"""Fold mirror-paired edge and vertex subcells onto inward tuck walls.

The diagram here is local to one convex vertex molecule. Its sites are the
copies of a mesh vertex, with no obstacles in the interior. Paper coordinates
and target coordinates are carried together through every subdivision.
"""

from collections import defaultdict
from math import atan2, ceil, cos, sin

from .geometry import Vec2, polygon_area_2d
from .mesh import sides


class MoleculePaper:
    def __init__(self, tolerance):
        self.tol = tolerance
        self.buckets = defaultdict(list)
        self.flat = []
        self.folded = []
        self.panels = []
        self.sources = []
        self.flat_angles = {}

    def node(self, p, q):
        x, y = round(p.x / self.tol), round(p.y / self.tol)
        for u in range(x - 1, x + 2):
            for v in range(y - 1, y + 2):
                for i in self.buckets.get((u, v), ()):
                    if (p - self.flat[i]).norm() <= self.tol:
                        if (self.folded[i] - q).norm() > 3 * self.tol:
                            raise ValueError(
                                "adjacent tuck cells have different folded positions"
                            )
                        return i
        self.buckets[x, y].append(len(self.flat))
        self.flat.append(p)
        self.folded.append(q)
        return len(self.flat) - 1

    def polygon(self, flat, folded, source=None):
        ids = []
        for p, q in zip(flat, folded, strict=True):
            k = self.node(p, q)
            if not ids or ids[-1] != k:
                ids.append(k)
        if len(ids) > 1 and ids[0] == ids[-1]:
            ids.pop()
        if len(ids) < 3:
            return
        if polygon_area_2d([self.flat[v] for v in ids]) < 0:
            ids.reverse()
        for b, c in zip(ids[1:], ids[2:]):
            tri = [ids[0], b, c]
            if polygon_area_2d([self.flat[v] for v in tri]) <= self.tol**2:
                raise ValueError("degenerate tuck cell")
            self.panels.append(tri)
            self.sources.append(source)

    def crease(self, a, b, angle):
        self.flat_angles[tuple(sorted((a, b)))] = angle


def _clip(poly, origin, ray, sign, tol):
    result = []
    for p, q in sides(poly):
        a, b = (sign * ray.cross(z - origin) for z in (p, q))
        a, b = (0 if abs(v) <= tol else v for v in (a, b))
        if a >= 0:
            result.append(p)
        if a * b < 0:
            result.append(p + (q - p) * (a / (a - b)))
    return result


def _crimp_sectors(opening, folded):
    """Angular intervals and their images after alternating flat folds."""
    excess = (opening - folded) / 2
    if folded < 1e-10:
        return [(0, opening / 2, 0, 1), (opening / 2, opening, opening / 2, -1)]
    if excess < -1e-9:
        raise ValueError("edge tuck cannot open to its target angle")
    if excess <= 1e-10:
        return [(0.0, opening, 0.0, 1)]
    # A crimp runs forward then backward within the target wall sector.
    # Subdivide a large excess so no panel passes through the joint axis.
    count = ceil(3 * excess / folded)
    if count > 1024:
        raise ValueError("edge tuck requires too many crimp folds")
    step = excess / count
    cuts = [0.0, *(folded / 2 + k * step for k in range(1, 2 * count + 1)), opening]
    image, direction = 0.0, 1
    sectors = []
    for lo, hi in zip(cuts, cuts[1:]):
        sectors.append((lo, hi, image, direction))
        image += direction * (hi - lo)
        direction *= -1
    return sectors


def fold_edge(
    paper,
    a,
    b,
    other_a,
    other_b,
    origin,
    tip,
    joint,
    far_joint=None,
    inward=None,
    *,
    caps=None,
):
    """Fold two reflected half-trapezoids onto the wall through a mesh edge.

    The near boundary runs along joint. If both ends are constrained,
    the caps can terminate at Voronoi vertices beyond the end chords.
    """
    m, n = (a + other_a) * 0.5, (b + other_b) * 0.5
    axis = (n - m).normalized()

    def reflect(p):
        return m + axis * (2 * (p - m).dot(axis)) - (p - m)

    if max((reflect(a) - other_a).norm(), (reflect(b) - other_b).norm()) > paper.tol:
        raise ValueError("edge copies are not mirror paired")
    e = (tip - origin).normalized()
    if far_joint is None:
        _fold_pair(paper, [a, b, n, m], m, axis, reflect, origin, e, joint)
        return

    # Leave the entire surface edge as one hinge. A shared point halfway
    # along the ridge separates the two independent corner crimps.
    mid = (m + n) * 0.5
    first, last = caps if caps is not None else (m, n)
    if caps is not None:
        if max(abs(axis.cross(p - m)) for p in caps) > paper.tol:
            raise ValueError("Voronoi vertex is off the wall axis")
        if (last - first).dot(axis) <= paper.tol:
            raise ValueError("Voronoi wall ends overlap")
        if min((mid - first).dot(axis), (last - mid).dot(axis)) <= paper.tol:
            mid = (first + last) * 0.5
    along = (b - a).normalized()
    target = origin + e * along.dot(mid - a) + inward * abs(along.cross(mid - a))
    triangle = [a, b, mid]
    paper.polygon(triangle, [origin, tip, target])
    paper.polygon([reflect(p) for p in triangle], [origin, tip, target])
    for corner, cap, start, ray, edge_axis in (
        (a, first, origin, joint, e),
        (b, last, tip, far_joint, e * -1),
    ):
        if (cap - corner).norm() > paper.tol:
            if ray.dot(edge_axis) > (target - start).normalized().dot(edge_axis) + 1e-9:
                raise ValueError(
                    "opposite corner crimps require overlapping wall sectors"
                )
            _fold_pair(
                paper,
                [corner, mid, cap],
                m,
                axis,
                reflect,
                start,
                (target - start).normalized(),
                ray,
            )


def _fold_pair(paper, half, ridge, axis, reflect, origin, e, end, page=None):
    # Both subcells are clipped by the same radial creases, then glued along
    # their common mirror. Thus even a crimp ending on the mirror has a mate.
    a = half[0]
    along = (half[1] - a).normalized()
    perp = Vec2(-along.y, along.x)
    sign = 1 if (half[-1] - a).dot(perp) > 0 else -1
    perp = perp * sign
    opening = atan2((half[-1] - a).dot(perp), (half[-1] - a).dot(along))
    folded = atan2(e.cross(end).norm(), e.dot(end))
    direction = page if folded < 1e-10 else end
    if direction is None:
        raise ValueError("collapsed tuck requires a radial wall")
    sectors = _crimp_sectors(opening, folded)
    toward = (direction - e * direction.dot(e)).normalized()
    for k, (lo, hi, angle, direction) in enumerate(sectors):
        ray = along * cos(lo) + perp * sin(lo)
        last = along * cos(hi) + perp * sin(hi)
        poly = _clip(half, a, ray, sign, paper.tol)
        poly = _clip(poly, a, last, -sign, paper.tol)
        if len(poly) < 3:
            raise ValueError("empty crimp sector")
        normal = Vec2(-ray.y, ray.x) * sign
        u, v = (
            e * cos(angle) + toward * sin(angle),
            (toward * cos(angle) - e * sin(angle)) * direction,
        )
        xyz = [origin + u * (p - a).dot(ray) + v * (p - a).dot(normal) for p in poly]
        mirror = [reflect(p) for p in poly]
        paper.polygon(poly, xyz)
        paper.polygon(mirror, xyz)
        for i, j in sides(list(range(len(poly)))):
            if all(abs(axis.cross(poly[t] - ridge)) <= paper.tol for t in (i, j)):
                paper.crease(
                    paper.node(poly[i], xyz[i]), paper.node(poly[j], xyz[j]), 180.0
                )
            if k and all(abs(ray.cross(poly[t] - a)) <= paper.tol for t in (i, j)):
                for points, mv in ((poly, direction), (mirror, -direction)):
                    paper.crease(
                        paper.node(points[i], xyz[i]),
                        paper.node(points[j], xyz[j]),
                        mv * sign * 180.0,
                    )


def clip_folded_cell(paper, cell, a, b):
    """Transfer the part to the left of a directed paper boundary."""
    along = (b - a).normalized()
    distances = [along.cross(v - a) for v in cell.flat]
    distances = [0 if abs(d) <= paper.tol else d for d in distances]

    def crossing(i, j):
        t = distances[i] / (distances[i] - distances[j])
        return (
            cell.flat[i] + (cell.flat[j] - cell.flat[i]) * t,
            cell.folded[i] + (cell.folded[j] - cell.folded[i]) * t,
        )

    for tri in cell.panels:
        if max(distances[i] for i in tri) <= 0:
            continue
        corners = []
        for i, j in sides(tri):
            if distances[i] >= 0:
                corners.append((cell.flat[i], cell.folded[i]))
            if distances[i] * distances[j] < 0:
                corners.append(crossing(i, j))
        flat, xyz = zip(*corners)
        paper.polygon(flat, xyz)
    for (i, j), angle in cell.flat_angles.items():
        if min(distances[i], distances[j]) < 0 and max(distances[i], distances[j]) <= 0:
            continue
        nodes = [
            paper.node(cell.flat[u], cell.folded[u])
            if distances[u] >= 0
            else paper.node(*crossing(i, j))
            for u in (i, j)
        ]
        if nodes[0] != nodes[1]:
            paper.crease(*nodes, angle)
