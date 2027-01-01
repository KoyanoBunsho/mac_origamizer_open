"""Transverse surface contacts and open sinks for the experimental pose."""

from collections import defaultdict

import numpy as np
from scipy.spatial import cKDTree

from .mesh import sides
from .molecule_folds import MoleculePaper


def _unit(v):
    return v / np.linalg.norm(v, axis=-1, keepdims=True)


def _normals(t):
    return _unit(np.cross(t[:, 1] - t[:, 0], t[:, 2] - t[:, 0]))


def _straddling(triangles, origins, normals, tol):
    heights = np.einsum("ijk,ik->ij", triangles - origins[:, None], normals)
    mask = (heights.min(axis=1) < -tol) & (heights.max(axis=1) > tol)
    return mask, heights[mask]


def _interval(t, heights, axis):
    """Intersect a straddling triangle with the other plane along axis."""
    proj = np.einsum("ijk,ik->ij", t, axis)
    other = np.roll(heights, -1, axis=1)
    crossing = (heights >= 0) != (other >= 0)
    a, b = np.nonzero(crossing)
    u, v = heights[a, b], other[a, b]
    hits = ((u * proj[a, (b + 1) % 3] - v * proj[a, b]) / (u - v)).reshape(-1, 2)
    return hits.min(axis=1), hits.max(axis=1)


class Surface:
    """Report only proper crossings. Coplanar contact needs separate layer tests."""

    def __init__(self, triangles, tol):
        self.triangles = triangles
        self.low, self.high = triangles.min(axis=1), triangles.max(axis=1)
        self.normals = _normals(triangles)
        self.tree = cKDTree((self.low + self.high) / 2)
        self.radius = np.linalg.norm((self.high - self.low) / 2, axis=1).max()
        self.tol = tol

    def crossings(self, panels):
        """Indices of tuck triangles that cross at least one target triangle."""
        bad = set()
        for offset in range(0, len(panels), 1024):
            a = panels[offset : offset + 1024]
            b = self.triangles
            p, q = a.min(axis=1), a.max(axis=1)
            near = self.tree.query_ball_point(
                (p + q) / 2, self.radius + np.linalg.norm((q - p) / 2, axis=1)
            )
            i = np.repeat(np.arange(len(a)), list(map(len, near)))
            j = np.array([v for row in near for v in row], int)
            mask = ((self.high[j] > p[i]) & (self.low[j] < q[i])).all(axis=1)
            i, j = i[mask], j[mask]
            mask, x = _straddling(a[i], b[j, 0], self.normals[j], self.tol)
            i, j = i[mask], j[mask]
            normals = _normals(a)
            mask, y = _straddling(b[j], a[i, 0], normals[i], self.tol)
            i, j, x = i[mask], j[mask], x[mask]
            line = _unit(np.cross(normals[i], self.normals[j]))
            l1, r1 = _interval(a[i], x, line)
            l2, r2 = _interval(b[j], y, line)
            mask = np.minimum(r1, r2) > np.maximum(l1, l2) + self.tol
            bad.update((i[mask] + offset).tolist())
        return bad


def sink(cell, origin, axis, depth):
    """Reflect a whole stack, subdividing every panel on the same plane."""
    out = MoleculePaper(cell.tol)
    distances = [(q - origin).dot(axis) - depth for q in cell.folded]
    distances = [0.0 if abs(d) < cell.tol else d for d in distances]
    old = {}
    cuts = {}

    def node(i):
        if i not in old:
            old[i] = out.node(
                cell.flat[i], cell.folded[i] - axis * (2 * max(0, distances[i]))
            )
        return old[i]

    def cut(i, j):
        key = min(i, j), max(i, j)
        if key not in cuts:
            t = distances[i] / (distances[i] - distances[j])
            cuts[key] = out.node(
                cell.flat[i] + (cell.flat[j] - cell.flat[i]) * t,
                cell.folded[i] + (cell.folded[j] - cell.folded[i]) * t,
            )
        return cuts[key]

    for face in cell.panels:
        for side in (1, -1):
            if max(distances[i] * side for i in face) <= 0:
                continue
            ids = []
            plane = []
            for i, j in sides(face):
                if distances[i] * side >= 0:
                    ids.append(node(i))
                    if distances[i] == 0:
                        plane.append(node(i))
                if distances[i] * distances[j] < 0:
                    ids.append(cut(i, j))
                    plane.append(cut(i, j))
            if len(plane) == 2:
                out.crease(*plane, -180.0)
            out.polygon([out.flat[i] for i in ids], [out.folded[i] for i in ids])
    for (i, j), angle in cell.flat_angles.items():
        if distances[i] * distances[j] < 0:
            for v in (i, j):
                out.crease(node(v), cut(i, j), angle if distances[v] < 0 else -angle)
        else:
            out.crease(
                node(i),
                node(j),
                angle if max(distances[i], distances[j]) <= 0 else -angle,
            )
    return out


def improve(cells, surface, normals, anchors):
    """Choose a sink only where it reduces the measured surface penetrations."""

    def evaluate(parts):
        owners = []
        triangles = []
        for v, cell in parts.items():
            pts = np.array([(q.x, q.y, q.z) for q in cell.folded])
            if cell.panels:
                triangles.append(pts[cell.panels])
                owners.extend((v, t) for t in cell.panels)
        result = defaultdict(list)
        if triangles:
            for i in surface.crossings(np.concatenate(triangles)):
                v, t = owners[i]
                result[v].append(t)
        return result

    hits = evaluate(cells)
    before = sum(map(len, hits.values()))
    count = 0
    for _ in range(4):
        progress = False
        original = {
            v: (cells[v], triangles) for v, triangles in hits.items() if triangles
        }
        if not original:
            break
        for axis, factor in (
            ("normal", 0.60),
            ("tip", 0.60),
            ("tip", 0.78),
            ("tilted", 0.6),
        ):
            trials = {}
            for v, (cell, triangles) in original.items():
                if not hits[v]:
                    continue
                normal = normals[v]
                if axis != "normal":
                    offsets = (cell.folded[i] - v for tri in triangles for i in tri)
                    tip = max(offsets, key=lambda p: p.norm()).normalized()
                    if axis == "tilted":
                        tip -= normal * 0.65
                    normal = tip.normalized()
                far = max((q - v).dot(normal) for q in cell.folded)
                # A patch shares just the rays to the rigid middle triangles
                # with its neighbours. Keep the entire rays on the fixed side.
                bound = max(0.0, max(p.dot(normal) for p in anchors[v]))
                depth = max(bound + 1e5 * cell.tol, far * factor)
                # Avoid introducing tiny slivers through existing corners.
                if depth < far - cell.tol and all(
                    abs((q - v).dot(normal) - depth) > 1e4 * cell.tol
                    for q in cell.folded
                ):
                    trials[v] = sink(cell, v, normal, depth)
            after = evaluate(trials)
            for v, trial in trials.items():
                if len(after[v]) < len(hits[v]):
                    hits[v] = after[v]
                    cells[v] = trial
                    progress = True
        count += sum(cell is not cells[v] for v, (cell, _) in original.items())
        if not progress:
            break
    return before, count
