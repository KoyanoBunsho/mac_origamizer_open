"""Reproduce area-only certificates for Bunny or every labelled box cut."""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import lcm
from pathlib import Path

from mac_origamizer.mesh import read_obj
from mac_origamizer.origamizer_exact import _cross3, dot, edges, sub
from mac_origamizer.origamizer_value import compute

BUNNY = Path(__file__).resolve().parents[1] / "mac_origamizer/static/bunny.obj"


def _invalid_contact(p, q, triangle):
    """Clip [p,q] against the triangle plane and its three closed half-planes."""
    if p in triangle and q in triangle:
        return False
    a, b, c = triangle
    normal = _cross3(sub(b, a), sub(c, a))
    h, k = dot(normal, sub(p, a)), dot(normal, sub(q, a))
    if h * k > 0:
        return False
    lo, hi = (F(h, h - k),) * 2 if h != k else (0, 1)
    for x, y in edges(triangle):
        side = _cross3(normal, sub(y, x))
        s, t = dot(side, sub(p, x)), dot(side, sub(q, x))
        if s < 0 and t < 0:
            return False
        if s < 0:
            lo = max(lo, F(s, s - t))
        elif t < 0:
            hi = min(hi, F(s, s - t))
        if lo > hi:
            return False
    return not ((p in triangle and hi == 0) or (q in triangle and lo == 1))


def check_embedding(vertices, faces):
    """Recheck the bundled triangulation exactly, before making any cuts."""
    scale = lcm(*(x.denominator for p in vertices for x in p))
    points = [tuple(int(x * scale) for x in p) for p in vertices]
    triangles = [tuple(points[i] for i in face) for face in faces]
    boxes = []
    for i, tri in enumerate(triangles):
        x, y, z = zip(*tri)
        boxes.append((min(x), max(x), min(y), max(y), min(z), max(z), i))
    active = []
    pairs = 0
    for box in sorted(boxes):
        x, _, y, yy, z, zz, i = box
        active = [b for b in active if b[1] >= x]
        for _, _, by, byy, bz, bzz, j in active:
            if yy < by or byy < y or zz < bz or bzz < z:
                continue
            pairs += 1
            # Any excess intersection has a point on some triangle edge.
            for a, b in ((i, j), (j, i)):
                if any(
                    _invalid_contact(p, q, triangles[b]) for p, q in edges(triangles[a])
                ):
                    raise ValueError(f"Intersection between faces {i} and {j}")
        active.append(box)
    return pairs


def box_mesh(scale):
    corners = list(product((0, 1), repeat=3))
    vertices = [tuple(x * s for x, s in zip(p, scale)) for p in corners]
    faces = []
    for axis, val in product(range(3), range(2)):
        a, b, c, d = [i for i, p in enumerate(corners) if p[axis] == val]
        faces.append([a, b, d, c])
    return vertices, faces


def box_trees():
    """All nonempty connected acyclic edge sets, including a single edge."""
    vertices, _ = box_mesh((1, 1, 1))
    edges = [
        (i, j)
        for i, j in combinations(range(8), 2)
        if sum(a != b for a, b in zip(vertices[i], vertices[j])) == 1
    ]
    for k in range(1, 8):
        for cut in combinations(edges, k):
            if len({v for edge in cut for v in edge}) != k + 1:
                continue
            seen = {cut[0][0]}
            for _ in range(k):
                for i, j in cut:
                    if i in seen or j in seen:
                        seen.update((i, j))
            if len(seen) == k + 1:
                yield cut


def all_boxes():
    counts = Counter()
    for cuts in box_trees():
        for scale, expected in [((1, 1, 1), "121/20"), ((2, 3, 5), "311/5")]:
            points, faces = box_mesh(scale)
            r = compute(points, faces, "1/10", cuts=cuts)
            if (
                r["status"] != "STRICT_GAP"
                or r["box_total_area_at_least"] != expected
                or r["failed_midpoint_checks"]
                or r["boundary_edges"] != 2 * len(cuts)
                or len(r["positive_curvature_bounds"]) != 7 - len(cuts)
            ):
                raise AssertionError((scale, cuts, r))
        counts[len(cuts)] += 1
    return dict(cuts_by_edge_count=dict(counts), per_box=sum(counts.values()))


def bunny(epsilons, root=1200, prune=51, budget=None, details=None):
    from mac_origamizer.tachi import _cuts

    mesh = read_obj(BUNNY, exact=True)
    if not 0 <= root < len(mesh.faces) or prune < 0:
        raise ValueError("Invalid root or pruning count.")
    cuts = sorted(_cuts(mesh, root, set(), prune))
    xyz = [(p.x, p.y, p.z) for p in mesh.vertices]
    pairs = check_embedding(xyz, mesh.faces)
    results = []
    for eps in epsilons:
        r = compute(xyz, mesh.faces, eps, cuts=cuts, budget=budget)
        if details:
            details.mkdir(parents=True, exist_ok=True)
            (details / f"bunny-{len(results)}.json").write_text(
                json.dumps(
                    dict(root=root, prune=prune, epsilon=eps, cuts=cuts, **r), indent=2
                )
                + "\n"
            )
        results.append(
            dict(
                epsilon=eps,
                status=r["status"],
                disk_vertices=r["disk_vertices"],
                boundary_edges=r["boundary_edges"],
                interior_edges=r["interior_edges"],
                defect_count=len(r["defect_vertices"]),
                failed_midpoints=len(r.get("failed_midpoint_checks", [])),
                positive_witnesses=len(r.get("positive_curvature_bounds", [])),
                disjoint_count=len(r.get("disjoint_vertices", [])),
                surface_area_interval=r["surface_area_interval"],
                surface_area_approx=float(F(r["surface_area_interval"][0])),
                added_area_lower=r["added_area_lower"],
                total_area_lower=r["total_area_lower"],
                total_area_lower_approx=float(F(r["total_area_lower"])),
                budget=r.get("budget"),
                decision=r.get("decision"),
            )
        )
    return dict(
        root=root,
        prune=prune,
        faces=len(mesh.faces),
        checked_pairs=pairs,
        values=results,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-boxes", action="store_true")
    parser.add_argument("--epsilon", action="append")
    parser.add_argument("--root-face", type=int, default=1200)
    parser.add_argument("--prune", type=int, default=51)
    parser.add_argument("--budget")
    parser.add_argument("--details", type=Path)
    args = parser.parse_args()
    result = (
        all_boxes()
        if args.all_boxes
        else bunny(
            args.epsilon or ["1/10000"],
            args.root_face,
            args.prune,
            args.budget,
            args.details,
        )
    )
    print(json.dumps(result, indent=2))
