"""Metric pose of a Tachi diagram, allowing different axes at Voronoi nodes.

This relaxation of the common joint axis is for open or concave targets.
Isometry and hinge closure do not imply collision freedom or a layer order.
"""

from collections import Counter, defaultdict
from math import atan2, cos, sin

import numpy as np
from scipy.optimize import minimize
from scipy.spatial import ConvexHull

from .geometry import Vec3, face_normal, polygon_area_2d
from .mesh import paper_boundary
from .molecule_folds import MoleculePaper
from .single_sheet import _assemble_sheet, _check_crease_pose
from .tachi_diagram import _Diagram, subdivide
from .tachi_fold import _transfer
from .tachi_clearance import Surface, improve


def _angle(u, v):
    return atan2(abs(u.cross(v)), u.dot(v))


def _array(vectors):
    return np.array([(v.x, v.y, v.z) for v in vectors], dtype=float)


def _dot(a, b):
    return (a * b).sum(axis=1)


def _directions(seed, pairs, ends, openings):
    """Fit unit directions. A crimp can reduce, but cannot enlarge, a sector."""
    a, b = np.asarray(pairs, dtype=int).T
    initial = _array(seed)
    fixed = _array(ends)
    limit = np.asarray(openings)
    # Leave a little room to construct a nondegenerate fold at each constraint.
    goal = limit - np.minimum(0.003, 0.1 * limit)

    def evaluate(x, check=False):
        xyz = x.reshape(-1, 3)
        norm = np.linalg.norm(xyz, axis=1, keepdims=True)
        rays = xyz / norm
        vertices = np.vstack([rays, fixed])
        u, v = vertices[a], vertices[b]
        cosine = np.clip(_dot(u, v), -1, 1)
        angles = np.arccos(cosine)
        if check:
            return rays, angles - limit
        error = np.maximum(angles - goal, 0)
        weight = -error / np.sqrt(np.maximum(1 - cosine**2, 1e-22))
        gradient = np.zeros_like(vertices)
        np.add.at(gradient, a, weight[:, None] * v)
        np.add.at(gradient, b, weight[:, None] * u)
        g = gradient[: len(rays)]
        g -= rays * _dot(rays, g)[:, None]
        return 0.5 * (error @ error), (g / norm).ravel()

    result = minimize(
        evaluate,
        initial.ravel(),
        method="L-BFGS-B",
        jac=True,
        options=dict(maxiter=140, gtol=1e-11, ftol=1e-15),
    )
    rays, residual = evaluate(result.x, True)
    if not np.isfinite(residual).all():
        raise ValueError("nonfinite joint angle")
    return [Vec3(*map(float, v)) for v in rays], residual


def _layout(mesh, mapping, counts, surface):
    vertices, walls, _ = subdivide(mapping, counts)
    normals = [face_normal(mesh.vertices, f) * -1 for f in mesh.faces]
    inward = [Vec3(0, 0, 0)] * len(mesh.vertices)
    for face, normal in zip(mesh.faces, normals):
        for v in face:
            inward[v] += normal

    index = _Diagram(mapping.scale * 1e-8)
    seeds, ends, pairs, openings = [], [], [], []

    def node(p, v):
        i = index.node(p)
        if i == len(seeds):
            seeds.append(inward[v].normalized())
        return i

    corners = []
    for (k, _, sign), ridges, clips in vertices:
        edge = mapping.edges[k]
        v, w = (edge.u, edge.v) if sign > 0 else (edge.v, edge.u)
        origin = mesh.vertices[v]
        page = (mesh.vertices[w] - origin).normalized()
        for a, b, p, q in ridges:
            pairs.append((node(p, v), node(q, v)))
            openings.append(_angle(p - a, q - a))
            corners.append((a, b, p, q, origin, page, clips))

    central = []
    for k, a, b, c, h, p, q, clips in walls:
        edge = mapping.edges[k]
        start, tip = mesh.vertices[edge.u], mesh.vertices[edge.v]
        axis = (tip - start).normalized()
        normal = normals[edge.left]
        if edge.right is not None:
            normal = (normal + normals[edge.right]).normalized()
        # A rigid triangle leaves the full surface edge as one hinge.
        # Its apex splits the mirror into two independent crimp intervals.
        m, n = (a + c) * 0.5, (b + h) * 0.5
        mid = (m + n) * 0.5
        if min((mid - p).dot(n - m), (q - mid).dot(n - m)) <= 0:
            mid = (p + q) * 0.5
        along = (b - a).normalized()
        target = start + axis * along.dot(mid - a) + normal * abs(along.cross(mid - a))
        central.append((a, b, c, h, mid, start, tip, target, clips))
        for u, other, end, i in ((a, c, p, edge.u), (b, h, q, edge.v)):
            origin = mesh.vertices[i]
            # Turn from the middle toward the joint. Turning in the other
            # direction can send the overhang back through the surface.
            pairs.append((node(end, i), -len(ends) - 1))
            ends.append((target - origin).normalized())
            openings.append(_angle(end - u, mid - u))
            corners.append((u, other, mid, end, origin, axis, clips))

    # If a rigid middle triangle hits the target, narrow its entire
    # edge molecule and recompute the Voronoi cells at both ends.
    triangles = _array([point for row in central for point in row[5:8]]).reshape(
        -1, 3, 3
    )
    bad = {walls[i][0] for i in surface.crossings(triangles)}
    # The negative indices refer to prescribed rays, in reverse order.
    rays, residual = _directions(seeds, pairs, ends[::-1], openings)
    fixed = rays + ends[::-1]
    bad.update(
        walls[j // 2][0] for j, d in enumerate(residual[-len(ends) :]) if d > 1e-10
    )
    if bad or residual.max() > 1e-10:
        if not bad:
            raise ValueError("Voronoi joint angles cannot be contracted")
        sizes = Counter(w[0] for w in walls)
        for k in sizes:
            counts[k] = sizes[k] * (2 if k in bad else 1)
        return None
    directions = [
        (fixed[i], fixed[j]) if j >= 0 else (fixed[j], fixed[i]) for i, j in pairs
    ]
    normals = {v: n.normalized() for v, n in zip(mesh.vertices, inward) if n.norm()}
    return central, corners, directions, normals


def _pair(paper, a, b, p, q, origin, page, x, y):
    """Fold mirror triangles apq and bqp together, contracting angle paq.

    Let the flat and target angles be w and f. Turn forward by (w+f)/2
    then back by (w-f)/2. The ray meets pq at the sine-rule division below.
    """
    u, v = p - a, q - a
    w = _angle(u, v)
    f = atan2(x.cross(y).norm(), x.dot(y))
    if f > w + 1e-9:
        raise ValueError("crimp would have to enlarge a paper angle")
    left, right = (w + f) * 0.5, (w - f) * 0.5
    first, last = origin + x * u.norm(), origin + y * v.norm()
    pts, targets = [p], [first]
    if right > 1e-10:
        perp = y - x * x.dot(y)
        if perp.norm() < 1e-10:
            perp = page - x * x.dot(page)
        z = u.norm() * sin(left)
        r = p + (q - p) * (z / (z + v.norm() * sin(right)))
        if min((r - p).norm(), (r - q).norm()) > paper.tol:
            pts.append(r)
            targets.append(
                origin
                + (x * cos(left) + perp.normalized() * sin(left)) * (r - a).norm()
            )
    pts.append(q)
    targets.append(last)
    for apex, sign in ((a, 1), (b, -1)):
        for i in range(len(pts) - 1):
            paper.polygon(
                [apex, pts[i], pts[i + 1]], [origin, targets[i], targets[i + 1]]
            )
            paper.crease(
                paper.node(pts[i], targets[i]),
                paper.node(pts[i + 1], targets[i + 1]),
                180.0,
            )
            if i:
                paper.crease(
                    paper.node(apex, origin),
                    paper.node(pts[i], targets[i]),
                    (-180.0 if u.cross(v) > 0 else 180.0) * sign,
                )


def _pose(mesh, mapping, layout, surface):
    central, corners, directions, normals = layout
    anchors = defaultdict(set)
    paper = MoleculePaper(mapping.scale * 1e-9)
    for f in mapping.faces:
        paper.polygon(f.points, [mesh.vertices[i] for i in f.vertex_ids], f.face_index)
    for a, b, c, h, mid, start, tip, target, clips in central:
        cell = MoleculePaper(paper.tol) if clips else paper
        for origin in (start, tip):
            anchors[origin].add(target - origin)
        for u, v in ((a, b), (c, h)):
            cell.polygon([u, v, mid], [start, tip, target])
        _transfer(paper, cell, clips)
    patches = defaultdict(lambda: MoleculePaper(paper.tol))
    for (a, b, p, q, origin, page, clips), (x, y) in zip(
        corners, directions, strict=True
    ):
        patch = patches[origin]
        cell = MoleculePaper(paper.tol) if clips else patch
        _pair(cell, a, b, p, q, origin, page, x, y)
        _transfer(patch, cell, clips)
    before, sinks = improve(patches, surface, normals, anchors)
    for patch in patches.values():
        ids = [paper.node(p, q) for p, q in zip(patch.flat, patch.folded, strict=True)]
        for tri in patch.panels:
            paper.panels.append([ids[v] for v in tri])
            paper.sources.append(None)
        for (i, j), angle in patch.flat_angles.items():
            paper.crease(ids[i], ids[j], angle)
    rim = paper_boundary(paper.panels)
    xy = np.array([(p.x, p.y) for p in paper.flat])
    hull = ConvexHull(xy)
    area = polygon_area_2d(mapping.outline)
    total = sum(polygon_area_2d([paper.flat[i] for i in t]) for t in paper.panels)
    if (
        max(
            abs(hull.volume - area),
            abs(total - area),
            abs(polygon_area_2d([paper.flat[i] for i in rim]) - area),
        )
        > 1e-9 * area
    ):
        raise ValueError("crimps do not tile the convex paper")
    # Recheck the welded, clipped result and report the actual panel IDs.
    offset = len(mapping.faces)
    triangles = _array(paper.folded)[paper.panels[offset:]]
    crossings = sorted(offset + i for i in surface.crossings(triangles))
    warnings = [
        "Experimental crimp pose. Edge lengths and hinge closure only.",
        f"Open sinks {sinks}. Tuck triangles crossing the surface {before} → {len(crossings)}.",
        "Tuck collisions, containment, layer order and folding sequence are not resolved.",
        f"Edge molecules {mapping.n} → {len(central)}. Joint angle violations 0.",
    ]
    pattern = _assemble_sheet(
        paper.flat,
        paper.panels,
        paper.folded,
        paper.sources,
        warnings,
        np.ptp(xy, axis=0).max() * 1e-10,
        paper.flat_angles,
    )
    _check_crease_pose(pattern)
    pattern.crimp_crossings = crossings
    pattern.molecule_folds = True
    return pattern


def crimp_map(mesh, mapping):
    counts = np.ones(mapping.n, dtype=int)
    surface = Surface(_array(mesh.vertices)[mesh.faces], mapping.scale * 1e-8)
    for _ in range(8):
        layout = _layout(mesh, mapping, counts, surface)
        if layout is not None:
            return _pose(mesh, mapping, layout, surface)
        if counts.max() > 128:
            break
    raise ValueError("angle-constrained edge subdivision did not converge")
