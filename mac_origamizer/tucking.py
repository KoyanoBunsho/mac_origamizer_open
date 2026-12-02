"""Diagnostic overlays on the cut net. Physical tuck panels live in single_sheet."""

from dataclasses import replace
from itertools import combinations
from math import inf

from .geometry import Vec2, polygon_area_2d
from .mesh import sides
from .molecules import build_molecule_mesh
from .unfold import CreaseSegment

GUIDE_WARNING = "Experimental molecule guides can cross the surface panels."


def _guides(pattern, creases):
    return replace(
        pattern,
        creases=creases,
        warnings=list(dict.fromkeys([*pattern.warnings, GUIDE_WARNING])),
    )


def add_edge_tucking_bridges(pattern):
    molecules = build_molecule_mesh(pattern)
    paired = {m.edge for m in molecules.edge_molecules}
    creases = [c for c in pattern.creases if c.kind != "cut" or c.edge not in paired]
    for molecule in molecules.edge_molecules:
        left, right = molecule.copies
        creases.extend(replace(c, kind="molecule", angle=None) for c in molecule.copies)
        a, b = (left.a + right.a) * 0.5, (left.b + right.b) * 0.5
        if a != b:
            creases.append(CreaseSegment(a, b, "tuck_valley", molecule.edge))
    return _guides(pattern, creases)


def _voronoi_creases(points, edge):
    """Clip each site bisector to the polygon and both sites' nearest region."""
    scale = max((p - q).norm() for p, q in sides(points))
    tol = scale * 1e-9
    if polygon_area_2d(points) <= tol * scale or any(
        (p - points[i - 1]).cross(points[(i + 1) % len(points)] - p) < -tol * scale
        for i, p in enumerate(points)
    ):
        return []
    valleys, mountains, centers = [], set(), []
    for a, b in combinations(points, 2):
        delta = b - a
        if delta.norm() <= tol:
            continue
        origin = (a + b) * 0.5
        direction = Vec2(-delta.y, delta.x).normalized()
        # On q = origin + t*direction, each half-plane is slope*t <= bound.
        constraints = [
            (-(v - u).cross(direction), (v - u).cross(origin - u))
            for u, v in sides(points)
        ]
        constraints.extend(
            ((p - a).dot(direction), (p - a).dot((p + a) * 0.5 - origin))
            for p in points
            if p != a and p != b
        )
        lo, hi = -inf, inf
        for slope, bound in constraints:
            if abs(slope) <= tol:
                if bound < -tol * scale:
                    break
            elif slope > 0:
                hi = min(hi, bound / slope)
            else:
                lo = max(lo, bound / slope)
        else:
            if hi - lo <= tol:
                continue
            segment = []
            for t in (lo, hi):
                p = origin + direction * t
                # Adjacent bisectors share a node, including cocircular ties.
                p = next((q for q in centers if (q - p).norm() <= tol), p)
                nearest = [
                    v for v in points if abs((v - p).norm() - (a - p).norm()) <= tol
                ]
                if len(nearest) >= 3 and p not in centers:
                    centers.append(p)
                    mountains.update((p, v) for v in nearest)
                segment.append(p)
            valleys.append(CreaseSegment(*segment, "tuck_valley", edge))
    return valleys + [
        CreaseSegment(p, v, "tuck_mountain", edge)
        for p, v in sorted(mountains, key=lambda pair: tuple((q.x, q.y) for q in pair))
    ]


def add_vertex_tucking_molecules(pattern):
    creases = pattern.creases.copy()
    warnings = []
    for molecule in build_molecule_mesh(pattern).vertex_molecules:
        pts = molecule.points
        edge = (molecule.vertex, molecule.vertex)
        if len(pts) == 2:
            a, b = pts
            creases.append(CreaseSegment(a, b, "vertex_molecule", edge))
            creases.append(CreaseSegment(a, (a + b) * 0.5, "tuck_mountain", edge))
            continue
        for a, b in sides(pts):
            creases.append(CreaseSegment(a, b, "vertex_molecule", edge))
        diagram = _voronoi_creases(pts, edge)
        if not diagram:
            warnings.append(f"No convex vertex molecule at vertex {molecule.vertex}.")
        creases.extend(diagram)
    result = _guides(pattern, creases)
    result.warnings.extend(warnings)
    return result


def add_experimental_tucking_molecules(pattern):
    return add_vertex_tucking_molecules(add_edge_tucking_bridges(pattern))
