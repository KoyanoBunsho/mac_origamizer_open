"""Check the actual Tachi-map sample. Run with python3 -m scripts.verify_bunny.

This is a necessary-condition test, not a foldability solver. Check the flat
margin separately from rigidity of the unmodified panels in the target pose.
All reported vertex and face numbers are zero-based.
"""

import argparse
import base64
from collections import defaultdict
import gzip
from itertools import combinations
import json
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.spatial import ConvexHull

from mac_origamizer.geometry import Vec2, polygon_area_2d
from mac_origamizer.mesh import paper_boundary, read_mesh, sides
from mac_origamizer.paper import _Point, _split

ROOT = Path(__file__).resolve().parents[1]


def sample():
    html = (ROOT / "samples/bunny-tachi.html").read_text(encoding="utf-8")

    def data(tag):
        return html.split(f'id="{tag}">', 1)[1].split("</script>", 1)[0]

    doc = json.loads(gzip.decompress(base64.b64decode(data("foldData"))))
    target = json.loads(data("mesh"))
    mesh = read_mesh(
        ROOT / "mac_origamizer/static/bunny.obj"
    ).ensure_consistent_normals()
    if target["v"] != [[p.x, p.y, p.z] for p in mesh.vertices] or target["f"] != [
        list(f) for f in mesh.faces
    ]:
        raise ValueError("Viewer and OBJ targets differ")
    if doc["mo:tuckMethod"] != "tachi-map":
        raise ValueError("Expected the planar Tachi study before crimp folds")
    return doc, np.asarray(target["v"])[target["f"]]


def minimum_square(points):
    hull = points[ConvexHull(points).vertices]
    dx, dy = (np.roll(hull, -1, axis=0) - hull).T
    events = np.unique(np.r_[0, np.arctan2(dy, dx) % (np.pi / 2), np.pi / 2])

    def rotate(t):
        c, s = np.cos(t), np.sin(t)
        return hull @ np.array([[c, -s], [s, c]])

    def difference(t):
        w, h = np.ptp(rotate(t), axis=0)
        return w - h

    # Between support changes, each width has second derivative -width.
    # The larger width can attain a minimum only at an end or a crossing.
    candidates = list(events)
    for a, b in zip(events, events[1:]):
        if difference(a) * difference(b) < 0:
            candidates.append(brentq(difference, a, b))
    side, angle = min((np.ptp(rotate(t), axis=0).max(), t) for t in candidates)
    rotated = rotate(angle)
    center = (rotated.max(axis=0) + rotated.min(axis=0)) / 2
    return (rotated - center) / side + 0.5, side, angle


def check_disk(doc):
    """Check that using the convex hull does not fill a cutout in the sheet."""
    xy = np.asarray(doc["vertices_coords"])
    faces = doc["faces_vertices"]
    rim = paper_boundary(faces)
    incidence = defaultdict(list)
    for i, tri in enumerate(faces):
        for u, v in sides(tri):
            incidence[min(u, v), max(u, v)].append(i)
    for (u, v), kind, ids in zip(
        doc["edges_vertices"],
        doc["edges_assignment"],
        doc["edges_mo:faceIds"],
        strict=True,
    ):
        if incidence.pop((min(u, v), max(u, v))) != sorted(ids) or len(ids) != (
            1 if kind == "B" else 2
        ):
            raise ValueError("Inconsistent panel adjacency")
    a, b, c = xy[faces].transpose(1, 0, 2)
    areas = (
        (b[:, 0] - a[:, 0]) * (c[:, 1] - a[:, 1])
        - (b[:, 1] - a[:, 1]) * (c[:, 0] - a[:, 0])
    ) / 2
    hull = ConvexHull(xy)
    if (
        incidence
        or len(xy) - len(doc["edges_vertices"]) + len(faces) != 1
        or areas.min() <= 0
        or abs(areas.sum() / hull.volume - 1) > 1e-9
        or not set(hull.vertices).issubset(rim)
    ):
        raise ValueError("The paper does not tile a convex disk")
    return dict(
        panels=len(areas),
        boundary_edges=len(rim),
        relative_area_error=abs(areas.sum() / hull.volume - 1),
    )


def margins(hull):
    """Reflect entire outside packets behind the paper, in unit-square coordinates."""
    delta = np.roll(hull, -1, axis=0) - hull
    normals = np.column_stack((-delta[:, 1], delta[:, 0]))
    normals /= np.linalg.norm(normals, axis=1)[:, None]
    offsets = (normals * hull).sum(axis=1)
    corners = [Vec2(0, 0), Vec2(1, 0), Vec2(1, 1), Vec2(0, 1)]
    cells = [[_Point(p, p) for p in corners]]
    order = []
    # Cut the most protruding corner of the stationary piece first. This
    # avoids sweeping an ever-growing stack along hundreds of short sides.
    pending = set(range(len(hull)))
    while pending:
        stationary = np.array([(p.paper.x, p.paper.y) for p in cells[0]])
        gap = (stationary @ normals.T).min(axis=0) - offsets
        i = min(pending, key=lambda j: (gap[j], j))
        pending.remove(i)
        a, n = Vec2(*map(float, hull[i])), Vec2(*map(float, normals[i]))
        pieces = []
        moved = False
        for cell in cells:
            inside, outside = _split(cell, a, n)
            if inside:
                pieces.append(inside)
            if outside:
                moved = True
                pieces.append(
                    [
                        _Point(p.paper, p.landing - n * (2 * (p.landing - a).dot(n)))
                        for p in outside
                    ]
                )
        if moved:
            order.append(i)
        cells = pieces

    # Every piece is convex. Testing vertices against every supporting
    # half-plane therefore checks the entire stack, including the back layers.
    landed = np.array([(p.landing.x, p.landing.y) for cell in cells for p in cell])
    overhang = max(
        0.0,
        max(
            (offsets - landed[i : i + 1024] @ normals.T).max()
            for i in range(0, len(landed), 1024)
        ),
    )
    areas = [polygon_area_2d([p.paper for p in cell]) for cell in cells]
    error = max(
        abs((a.paper - b.paper).norm() - (a.landing - b.landing).norm())
        for cell in cells
        for a, b in sides(cell)
    )
    area = polygon_area_2d([Vec2(*p) for p in hull])
    if (
        min(areas) < -1e-12
        or max(abs(sum(areas) - 1), abs(areas[0] - area), error, overhang) > 1e-9
    ):
        raise ValueError("Flat margin verification failed")
    return dict(
        folds=len(order),
        pieces=len(cells),
        margin_fraction=1 - area,
        max_edge_error=error,
        max_overhang=overhang,
        area_error=abs(sum(areas) - 1),
        support_order=order,
    ), cells


def pin(point, flat, target, tolerance):
    """Bound a point whose distances to all three corners must be preserved."""
    b, c = np.linalg.solve((flat[1:] - flat[0]).T, point - flat[0])
    weights = np.array([1 - b - c, b, c])
    center = target[0] + weights[1:] @ (target[1:] - target[0])
    lengths = np.linalg.norm(flat - point, axis=1)
    # For any position X, sum_i w_i (|X-T_i|² - |center-T_i|²)
    # equals |X-center|². Allow either sign of the distance errors, even
    # for negative barycentric weights (points outside the triangle).
    residual = lengths**2 - ((target - center) ** 2).sum(axis=1)
    bound = abs(weights @ residual) + abs(weights) @ (
        tolerance * (2 * lengths + tolerance)
    )
    return center, np.sqrt(bound)


def rigid_check(doc, target, tolerance, *, across_joins):
    xy = np.asarray(doc["vertices_coords"])
    faces = doc["faces_vertices"]
    sources = doc["faces_mo:surface"]
    panels = {
        src: tri for src, tri in zip(sources, faces, strict=True) if src is not None
    }
    if sorted(panels) != list(range(len(target))) or len(panels) != len(
        sources
    ) - sources.count(None):
        raise ValueError("Expected one paper triangle per target face")
    fixed = np.asarray([panels[i] for i in range(len(target))])

    # _place_face retains the source OBJ corner order. Check ordered lengths.
    def lengths(triangles):
        return np.linalg.norm(triangles - np.roll(triangles, 1, axis=1), axis=2)

    edge_error = np.max(abs(lengths(xy[fixed]) - lengths(target)))
    if edge_error > tolerance:
        raise ValueError("Source-to-paper corner correspondence failed")

    neighbours = defaultdict(set)
    edges = doc["edges_vertices"]
    for a, b in edges:
        neighbours[a].add(b)
        neighbours[b].add(a)
    if across_joins:
        # J is a zero-angle triangulation diagonal. The opposite two
        # corners of its two panels therefore also have fixed separation.
        for kind, angle, group in zip(
            doc["edges_assignment"],
            doc["edges_foldAngle"],
            doc["edges_mo:faceIds"],
            strict=True,
        ):
            if kind == "J" and angle == 0:
                i, j = group
                a, b = set(faces[i]) ^ set(faces[j])
                neighbours[a].add(b)
                neighbours[b].add(a)

    pins = defaultdict(list)
    for src, (a, b, c) in panels.items():
        for p in neighbours[a] & neighbours[b] & neighbours[c]:
            center, radius = pin(xy[p], xy[[a, b, c]], target[src], tolerance)
            pins[p].append((src, center, radius))

    def conflicts(u, v, pairs):
        flat = np.linalg.norm(xy[u] - xy[v])
        for (f, x, r), (g, y, s) in pairs:
            distance = np.linalg.norm(x - y)
            gap = abs(flat - distance) - r - s - tolerance
            if gap > 0:
                yield dict(
                    vertices=[u, v],
                    faces=[f, g],
                    paper=flat,
                    target=distance,
                    error_bound=r + s + tolerance,
                    discrepancy_at_least=gap,
                )

    duplicates = [
        hit
        for p, positions in pins.items()
        for hit in conflicts(p, p, combinations(positions, 2))
    ]
    # Only count edges with one independent prediction for each endpoint.
    checked = 0
    failed = []
    for index, (u, v) in enumerate(edges):
        if len(pins.get(u, ())) == len(pins.get(v, ())) == 1:
            checked += 1
            for hit in conflicts(u, v, [(pins[u][0], pins[v][0])]):
                failed.append(
                    dict(hit, edge=index, assignment=doc["edges_assignment"][index])
                )
    failed.sort(key=lambda hit: -hit["discrepancy_at_least"])
    return dict(
        surface_faces=len(target),
        max_surface_edge_error=edge_error,
        pinned_vertices=len(pins),
        conflicting_vertices=len({h["vertices"][0] for h in duplicates}),
        vertex_witnesses=duplicates,
        checked_edges=checked,
        conflicting_edges=len(failed),
        edge_witnesses=failed,
    )


def check_pose(doc, target, tolerance):
    """Check all new edges, even if subdivision removed the old witnesses."""
    from mac_origamizer.tachi_clearance import Surface

    xy = np.asarray(doc["vertices_coords"])
    xyz = np.asarray(doc["file_frames"][0]["vertices_coords"])
    a, b = np.asarray(doc["edges_vertices"]).T
    error = np.abs(
        np.linalg.norm(xy[a] - xy[b], axis=1) - np.linalg.norm(xyz[a] - xyz[b], axis=1)
    )
    sources = doc["faces_mo:surface"]
    triangles = xyz[doc["faces_vertices"]]
    visible = [i for i, src in enumerate(sources) if src is not None]
    fixed = target[[sources[i] for i in visible]]
    placement = np.linalg.norm(triangles[visible] - fixed, axis=2).max()
    if not np.isfinite(xyz).all() or max(error.max(), placement) > tolerance:
        raise ValueError("3D frame does not preserve the sheet and target")
    tucks = np.array([i for i, src in enumerate(sources) if src is None], int)
    hits = Surface(target, tolerance).crossings(triangles[tucks])
    return dict(
        checked_edges=len(error),
        max_edge_error=error.max(),
        max_surface_error=placement,
        crossing_panels=len(hits),
        tuck_panels=len(tucks),
    )


def verify(fold=None):
    doc, target = sample()
    if fold:
        from mac_origamizer.exporters import read_fold
        from mac_origamizer.single_sheet import _check_crease_pose

        del doc
        _check_crease_pose(read_fold(fold))
        doc = json.loads(fold.read_text())
    disk = check_disk(doc)
    xy = np.asarray(doc["vertices_coords"])
    hull, side, angle = minimum_square(xy)
    flat, cells = margins(hull)
    tol = side * 1e-10
    report = dict(
        square_side=side,
        angle_degrees=np.degrees(angle),
        tolerance=tol,
        disk=disk,
        flat=flat,
        direct=rigid_check(doc, target, tol, across_joins=False),
        with_joins=rigid_check(doc, target, tol, across_joins=True),
    )
    if fold:
        report["pose"] = check_pose(doc, target, tol)
    return report, hull, cells


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--fold", type=Path, help="Check a regenerated Bunny crimp pose"
    )
    print(json.dumps(verify(parser.parse_args().fold)[0], indent=2, allow_nan=False))
