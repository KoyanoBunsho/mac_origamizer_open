"""Molecule mapping for triangular surfaces (Tachi, TVCG 2010, sections 5–8).

An edge is oriented as in its first incident face. A positive theta opens
towards its second vertex. Fan entries use the sign at the local endpoint.
"""

from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import chain
from math import atan2, pi, sin, tau, sqrt

import numpy as np
from scipy import sparse
from scipy.optimize import minimize
from scipy.sparse.linalg import factorized

from .geometry import Vec2, face_normal, polygon_area_2d
from .mesh import sides
from .tachi_diagram import MAX_SITES, diagram
from .unfold import _place_face


def _edge(u, v):
    return min(u, v), max(u, v)


def _cuts(mesh, root, fixed, prune):
    """Glue a dual breadth-first tree, then glue back leaf seams (§8.1)."""
    adjacency = mesh.edge_to_faces()
    if not fixed <= adjacency.keys():
        raise ValueError("cut edge does not exist")
    seen = {root}
    queue = deque([root])
    cut = set(adjacency)
    while queue:
        i = queue.popleft()
        for u, v in sides(mesh.faces[i]):
            e = _edge(u, v)
            if e not in fixed:
                for k in adjacency[e]:
                    if k not in seen:
                        seen.add(k)
                        queue.append(k)
                        cut.remove(e)
    if len(seen) != len(mesh.faces):
        raise ValueError("surface must stay connected across uncut edges")
    graph = defaultdict(set)
    for u, v in cut:
        graph[u].add(v)
        graph[v].add(u)
    leaves = [u for u in graph if len(graph[u]) == 1]
    # Keep longer branches on large models. A perimeter of order sqrt(F)
    # is a heuristic. Explicit candidates specify the number of leaf rounds.
    target = sqrt(5 * len(mesh.faces)) if prune is None else 2
    while leaves and len(cut) > target and prune != 0:
        next_round = []
        for u in sorted(leaves):
            if len(cut) <= 2 or len(graph[u]) != 1:
                continue
            (v,) = graph[u]
            e = _edge(u, v)
            if e in fixed or len(adjacency[e]) == 1:
                continue
            graph[u].remove(v)
            graph[v].remove(u)
            cut.remove(e)
            if len(graph[v]) == 1:
                next_round.append(v)
        leaves = next_round
        if prune is not None:
            prune -= 1
    return cut


@dataclass
class Edge:
    u: int
    v: int
    left: int
    right: int | None
    length: float


def _schema(mesh, cut):
    # Each boundary half-edge gets a distinct, zero-area outer digon.
    edges = []
    owner = {(u, v): i for i, face in enumerate(mesh.faces) for u, v in sides(face)}
    lookup = {}
    for f, face in enumerate(mesh.faces):
        for u, v in sides(face):
            if (f, u) in lookup:
                continue
            lookup[f, u] = len(edges)
            if _edge(u, v) not in cut:
                lookup[owner[v, u], v] = len(edges)
                right = owner[v, u]
            else:
                right = None
            edges.append(
                Edge(u, v, f, right, (mesh.vertices[v] - mesh.vertices[u]).norm())
            )
    # Boundary fans first, then closed fans. A corner belongs to exactly
    # one copy of the original vertex even at a branch of the cut tree.
    starts = [(e.left, e.u) for e in edges if e.right is None]
    seen = set()
    fans = []
    outer = len(edges)
    for f, u in starts + list(lookup):
        if (f, u) in seen:
            continue
        ring = []
        boundary = edges[lookup[f, u]].right is None
        if boundary:
            ring.append((outer, 1, 0.0))
            outer += 1
        i = f
        angle = 0.0
        while (i, u) not in seen:
            seen.add((i, u))
            k = lookup[i, u]
            ring.append((k, 1 if edges[k].u == u else -1, angle))
            face = mesh.faces[i]
            j = face.index(u)
            v, w = face[(j + 1) % 3], face[j - 1]
            a, b = (mesh.vertices[x] - mesh.vertices[u] for x in (v, w))
            angle = atan2(a.cross(b).norm(), a.dot(b))
            k = lookup[i, w]
            if edges[k].right is None:
                ring.append((k, -1, angle))
                break
            i = owner[u, w]
        if not boundary:
            ring[0] = (*ring[0][:2], angle)
        fans.append(ring)
    if outer != 3 * len(fans) - 3 or len(starts) < 3:
        raise ValueError("cuts do not form a triangular disk")
    return edges, fans


def _projected(C, target, seed, penalty, iterations=500):
    # Equations (16), (18), using a reused sparse LU instead of forming
    # either the dense pseudoinverse or the null-space projection.
    try:
        solve = factorized((C @ C.T).tocsc())
    except RuntimeError as exc:
        raise ValueError("singular molecule closure system") from exc

    def remove(y):
        return C.T @ solve(y)

    base = seed + remove(target - C @ seed)

    def objective(x):
        z = base + x - remove(C @ x)
        loss, grad = penalty(z)
        return loss, grad - remove(C @ grad)

    result = minimize(
        objective,
        np.zeros(len(seed)),
        jac=True,
        method="L-BFGS-B",
        options=dict(gtol=1e-10, ftol=1e-16, maxiter=iterations),
    )
    x = base + result.x - remove(C @ result.x)
    x += remove(target - C @ x)
    if not np.isfinite(x).all() or np.max(np.abs(C @ x - target)) > 1e-8:
        raise ValueError("molecule closure residual exceeds tolerance")
    return x


def _arc_penalty(m):
    # Only negative endpoints can fail (19). Group apex candidates by base.
    nxt = m.prev.argsort()
    ii, jj = [], []
    for st, fan in zip(m.start, m.fans):
        for j, (k, sign, _) in enumerate(fan):
            if k < m.n and sign * m.theta[k] < 0:
                for offset in range(2, len(fan)):
                    ii.append(st + j)
                    jj.append(st + (j + offset) % len(fan))
    if not ii:
        return lambda w: (0.0, np.zeros_like(w))
    i, j = np.array(ii), np.array(jj)
    end = nxt[i]
    start = np.r_[0, np.flatnonzero(np.diff(i)) + 1]
    lengths = np.diff(np.r_[start, len(i)])
    angle = m.theta[m.ids[i]] * m.sign[i] / 2

    def energy(w):
        # The aperture derivative is undefined for collapsed polygons.
        # Reject a line search trial outside the positive width domain.
        if w.min() <= 1.0e-4:
            return 1.0e10, np.minimum(w - 0.05, 0.0)
        # Angles at the left and right base vertices and the opposite site.
        delta = (w[m.ids] + m.offset) * m.unit
        p = np.cumsum(delta)
        p -= p[m.start][m.row]
        p = p[m.prev]
        a = p[j] - p[i]
        b = p[j] - p[end]
        aa = np.angle(a * m.unit[i].conj())
        bb = np.pi - np.angle(b * m.unit[i].conj())
        both = aa + bb
        sel = np.flatnonzero(
            both <= np.repeat(np.minimum.reduceat(both, start), lengths) + 1e-9
        )
        # One maximizing apex per base even on a cocircular tie.
        sel = sel[np.r_[True, np.diff(i[sel]) != 0]]
        left = aa[sel] < bb[sel]
        e = np.minimum(np.minimum(aa[sel], bb[sel]) + angle[sel], 0.0)
        grad = np.where(left, 1j / a[sel].conj(), -1j / b[sel].conj()) * e
        dp = np.zeros(len(nxt), dtype=complex)
        np.add.at(dp, j[sel], grad)
        np.add.at(dp, np.where(left, i[sel], end[sel]), -grad)
        # d arg(z) = Im(dz/z). Reverse the prefix sum that built the
        # sites, then accumulate the two endpoint derivatives of each width.
        s = -np.cumsum(dp)
        return 0.5 * (e @ e), np.bincount(
            m.ids, (s * m.unit.conj()).real, minlength=len(w)
        )

    return energy


class Mapping:
    """Sparse incidence and turn matrices, with lengths in mean-edge units."""

    def __init__(self, edges, fans):
        if any(len(fan) > MAX_SITES for fan in fans):
            raise ValueError("too many sites in a vertex molecule")
        self.edges, self.fans = edges, fans
        self.n = len(edges)
        self.lengths = np.array([e.length for e in edges])
        self.scale = self.lengths.mean()
        self.row = np.repeat(np.arange(len(fans)), list(map(len, fans)))
        ids, sign, self.alpha = np.array([entry for fan in fans for entry in fan]).T
        self.ids = ids.astype(int)
        self.sign = sign
        self.start = np.r_[0, np.cumsum(list(map(len, fans)))[:-1]]
        prev = np.arange(len(ids)) - 1
        prev[self.start] = np.r_[self.start[1:], len(ids)] - 1
        self.prev = prev
        self.C = sparse.csr_matrix((sign, (self.row, self.ids)))
        endpoints = sparse.csr_matrix((sign, (np.arange(len(ids)), self.ids)))
        self.turns = (endpoints + endpoints[prev]) * 0.5

    def rotate(self, seed=None):
        n, m = self.n, self.C.shape[1]
        if seed is None:
            seed = np.zeros(m)
            seed[n:] = pi + tau / (m - n)

        def penalty(theta):
            t = self.alpha + self.turns @ theta
            e = t - np.clip(t, 0.025, pi - 0.025)
            a = theta - np.clip(theta, -pi + 0.025, pi - 0.025)
            a[n:] = np.minimum(theta[n:] - pi, 0)
            return 0.5 * (e @ e + a @ a), a + self.turns.T @ e

        g = tau - np.bincount(self.row, self.alpha)
        self.theta = _projected(self.C, g, seed, penalty)
        self.turn = self.alpha + self.turns @ self.theta
        if (
            self.turn.min() < -1e-9
            or self.turn.max() >= pi
            or self.theta[n:].min() < pi - 1e-9
            or np.abs(self.theta[:n]).max() >= pi
        ):
            raise ValueError("rotation violates convexity (4, 6, 8)")
        # Local coordinate frames suffice for each pair of closure rows.
        directions = np.cumsum(self.turn)
        directions -= directions[self.start][self.row]
        self.unit = np.exp(1j * directions)
        lengths = np.zeros(m)
        lengths[:n] = self.lengths / self.scale
        delta = 2 * lengths * np.sin(self.theta / 2)
        self.offset = np.maximum(-self.sign * delta[self.ids], 0.0)
        self.A = sparse.csr_matrix(
            (
                np.r_[self.unit.real, self.unit.imag],
                (np.r_[2 * self.row, 2 * self.row + 1], np.tile(self.ids, 2)),
            )
        )
        off = np.add.reduceat(self.offset * self.unit, self.start)
        self.b = -np.column_stack([off.real, off.imag]).ravel()

    def translate(self):
        def penalty(w):
            e = np.minimum(w - 0.05, 0)
            return 0.5 * (e @ e), e

        self.w = _projected(self.A, self.b, np.zeros(self.A.shape[1]), penalty)
        if self.w.min() <= 1.0e-4:
            raise ValueError("no positive solution for molecule widths (5, 7)")

    def refine(self):
        # Minimize the splitting penalty (19) on positive polygons. A small
        # regularizer favors compact layouts. (19) is sufficient only, so
        # always verify the actual subdivided geometry and (9) afterwards.
        arc = _arc_penalty(self)

        def penalty(w):
            val, grad = arc(w)
            e = np.minimum(w - 0.055, 0.0)
            return val + 12.5 * (e @ e) + 0.0015 * (w @ w), grad + 25 * e + 0.003 * w

        trial = _projected(self.A, self.b, self.w, penalty, iterations=500)
        if trial.min() > 1.0e-4 and penalty(trial)[0] <= penalty(self.w)[0]:
            self.w = trial

    def place(self, mesh, root):
        adj = defaultdict(list)
        for k, e in enumerate(self.edges):
            adj[e.left].append(k)
            if e.right is not None:
                adj[e.right].append(k)
        u, v, _ = mesh.faces[root]
        p, q = Vec2(0.0, 0.0), Vec2((mesh.vertices[u] - mesh.vertices[v]).norm(), 0.0)
        faces = {root: _place_face(mesh, root, u, v, p, q)}
        queue = deque([root])
        cells = {}
        error = 0.0
        while queue:
            f = queue.popleft()
            for k in adj[f]:
                if k in cells:
                    continue
                e = self.edges[k]
                left = e.left == f
                other = e.right if left else e.left
                a, b = (faces[f].point_for_vertex(i) for i in (e.u, e.v))
                theta = self.theta[k] * (1 if left else -1)
                d = (b - a).normalized().rotate(-theta / 2)
                normal = Vec2(d.y, -d.x) * (1 if left else -1)
                delta = 2 * e.length * sin(self.theta[k] / 2)
                w = self.w[k] * self.scale
                c = a + normal * (w + max(-delta, 0.0))
                h = b + normal * (w + max(delta, 0.0))
                if other is not None:
                    if other not in faces:
                        faces[other] = _place_face(mesh, other, e.u, e.v, c, h)
                        queue.append(other)
                    g = faces[other]
                    cc, hh = (g.point_for_vertex(i) for i in (e.u, e.v))
                    error = max(error, (cc - c).norm(), (hh - h).norm())
                    c, h = cc, hh
                cells[k] = (a, c, h, b) if left else (c, a, b, h)
        vtms = []
        for fan in self.fans:
            pts = []
            for k, sign, _ in fan:
                if k >= self.n:
                    pts.append(cells[fan[-1][0]][2])
                else:
                    pts.append(cells[k][1 if sign > 0 else 3])
            vtms.append(pts)
        boundary = {c[1]: c[2] for k, c in cells.items() if self.edges[k].right is None}
        boundary.update(
            {pts[0]: pts[1] for pts, fan in zip(vtms, self.fans) if fan[0][0] >= self.n}
        )
        loop = [next(iter(boundary))]
        while loop[-1] in boundary:
            loop.append(boundary.pop(loop[-1]))
        if boundary or loop[0] != loop[-1] or error > 1e-8 * self.scale:
            raise ValueError("inconsistent placement around a closed fan")
        self.outline = loop[:-1]
        self.cells = [cells[i] for i in range(self.n)]
        self.faces = [faces[i] for i in range(len(mesh.faces))]
        self.vtms = vtms
        area = polygon_area_2d(self.outline)
        surface = sum(polygon_area_2d(f.points) for f in self.faces)
        total = surface + sum(polygon_area_2d(p) for p in self.cells + vtms)
        if (
            area <= 0
            or abs(total - area) > area * 1e-8
            or any(polygon_area_2d(p) <= 0 for p in self.cells + vtms)
        ):
            raise ValueError("inverted molecule or incomplete paper coverage")
        self.utilization = surface / area


def _require_convex(mesh):
    """The radial proxy only certifies closed convex targets."""
    if any(len(fs) != 2 for fs in mesh.edge_to_faces().values()):
        raise ValueError(
            "3D tuck walls require a closed convex mesh. Use tachi-map for 2D."
        )
    ids = sorted({i for f in mesh.faces for i in f})
    points = np.array([(p.x, p.y, p.z) for p in mesh.vertices])
    used = points[ids]
    tol = 1e-9 * np.ptp(used, axis=0).max()
    for f in mesh.faces:
        n = face_normal(mesh.vertices, f)
        if np.max((used - points[f[0]]) @ [n.x, n.y, n.z]) > tol:
            raise ValueError(
                "3D tuck walls require a convex mesh. Use tachi-map for 2D."
            )


def construct(
    mesh, root, *, cuts=(), candidate=None, candidates=3, folded=False, crimp=False
):
    """Map a disk, changing the cut tree if a configuration is infeasible."""
    from .tachi_fold import fold_map
    from .single_sheet import NoSingleSheetSolution

    if folded:
        _require_convex(mesh)
    fixed = {_edge(u, v) for u, v in cuts}
    seen = set()
    failure = "no admissible cut"
    rounds = (
        [candidate] if candidate is not None else chain([None], range(candidates - 1))
    )
    for prune in rounds:
        cut = _cuts(mesh, root, fixed, prune)
        if frozenset(cut) in seen:
            continue
        seen.add(frozenset(cut))
        try:
            m = Mapping(*_schema(mesh, cut))
            m.rotate()
            m.translate()
            original = m.w
            m.refine()
        except ValueError as exc:
            failure = str(exc)
            continue
        # A change in the Delaunay triangulation can defeat the local
        # refinement. Retain the original solution of (5), (7) as a retry.
        trials = (m.w,) if m.w is original else (m.w, original)
        for widths in trials:
            m.w = widths
            try:
                m.place(mesh, root)
                if crimp:
                    from .tachi_crimp import crimp_map

                    pattern = crimp_map(mesh, m)
                elif folded:
                    pattern = fold_map(mesh, m)
                else:
                    pattern = diagram(m)
            except ValueError as exc:
                failure = str(exc)
                continue
            pattern.paper_shape = "convex"
            pattern.tachi = True
            pattern.warnings.extend(mesh.warnings)
            pattern.warnings.append(
                f"Tachi 2010 · {len(m.faces)} faces · {len(m.fans)} vertex molecules · {m.utilization:.2%} surface area."
            )
            return pattern
    raise NoSingleSheetSolution(len(seen), failure)
