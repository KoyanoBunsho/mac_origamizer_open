from fractions import Fraction as F
from itertools import product
import json
import math
from random import Random

import pytest

from mac_origamizer.origamizer_value import (
    _angle,
    _atan_lower,
    _exact_imaginary,
    _PI_LOW,
    classify,
    compute,
    main,
    pyramid,
)
from mac_origamizer.value_geometry import DistanceIndex
from scripts.verify_value import all_boxes, box_mesh, box_trees, bunny, check_embedding

CORNER = dict(
    vertices=[
        [0, 0, 0],
        [1, 0, 0],
        [0, 1, 0],
        [0, 0, 1],
        [1, 1, 0],
        [1, 0, 1],
        [0, 1, 1],
    ],
    faces=[[0, 1, 4, 2], [0, 2, 6, 3], [0, 3, 5, 1]],
)
SQUARE = [(0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0)]


def test_value_budget_and_irrational_exact_area(tmp_path, capsys):
    disk = dict(vertices=SQUARE, faces=[[0, 1, 2], [0, 2, 3]], epsilon="1/10")
    assert compute(**disk, budget=1)["decision"] == "YES"
    assert compute(**disk, budget="99/100")["decision"] == "NO"
    strip = dict(
        vertices=[
            [x, y, z] for x, z in [(0, 0), (1, 2), (3, 5), (4, 9)] for y in (0, 1)
        ],
        faces=[[2 * i, 2 * i + 2, 2 * i + 3, 2 * i + 1] for i in range(3)],
        epsilon="1/5",
    )
    path = tmp_path / "strip.json"
    path.write_text(json.dumps(strip))
    main([str(path), "--budget", "10"])
    result = json.loads(capsys.readouterr().out)
    assert (
        result["status"] == "EXACT"
        and result["optimum"] == "sqrt(5) + sqrt(13) + sqrt(17)"
    )
    assert result["decision"] == "YES"
    assert compute(**strip, budget=9)["decision"] == "NO"
    # Compare budgets closer than a binary64 ulp, on both sides of sqrt(2)/2.
    t = dict(vertices=[(0, 0, 0), (1, 0, 0), (0, 1, 1)], faces=[[0, 1, 2]], epsilon=1)
    floor = math.isqrt(10**160 // 2)
    assert compute(**t, budget=F(floor, 10**80))["decision"] == "NO"
    assert compute(**t, budget=F(floor + 1, 10**80))["decision"] == "YES"


def test_corner_bound_and_unknown():
    r = compute(**CORNER, epsilon="1/10", budget="3.63617")
    assert (
        r["status"] == "STRICT_GAP" and r["decision"] == "NO" and r["optimum"] is None
    )
    assert r["disjoint_vertices"] == [0]
    assert r["positive_curvature_bounds"][0]["radius"] == "(1 - 1/10)"
    assert F("3.6361725123519330") < F(r["total_area_lower"]) < F("3.636172512351934")
    assert compute(**CORNER, epsilon="1/10", budget=4)["decision"] == "UNKNOWN"
    assert compute(**CORNER, epsilon=2, budget=3)["status"] == "UNKNOWN"
    assert compute(**CORNER, epsilon=2, budget=2)["decision"] == "NO"


def test_signed_turns_and_symbolic_fallback():
    assert classify([(1, 1)] * 8, True) == "equal"
    assert classify([(1, 1)] * 9, True) == "greater"
    assert classify([(1, 7), (-1, 7)], False) == "equal"
    assert classify([(1, 7), (-1, 6)], False) == "greater"
    assert classify([(1, 7), (-1, 8)], False) == "less"
    assert classify([(F(1, 3), F(7, 9)), (-1, 7)], False) == "equal"
    assert classify([(1, 7), (-1, 7)] * 2, True) == "equal"
    rng = Random(177)
    for _ in range(120):
        angles = [
            (rng.randrange(-5, 6), rng.randrange(1, 14))
            for _ in range(rng.randrange(1, 7))
        ]
        for interior in (False, True):
            z = 0
            for i in range(1, len(angles) + 1):
                sg = _exact_imaginary(angles[:i])
                if sg <= 0 if z == 0 else sg >= 0:
                    z += 1
                    if z == 1 + interior:
                        break
            expected = (
                "less"
                if z < 1 + interior
                else "equal"
                if i == len(angles) and sg == 0
                else "greater"
            )
            assert _angle(angles, interior)[0] == expected


def test_directed_trig_rounding():
    # Consecutive decimal bounds on pi.
    assert F("3.14159265358979323846264") < _PI_LOW < F("3.14159265358979323846265")
    for x in [F(0), F(1, 3), F(1, 2), F(3, 4), F(1), F(2), F(5), F(10**30)]:
        assert abs(float(_atan_lower(x)) - math.atan(x)) < 1e-15
    for c in [1, 2, 3]:
        assert abs(float(_angle([(0, 1)] * c, True)[1]) - (4 - c) * math.pi / 2) < 1e-14


def test_flat_saddle_reflex_and_cut_copies():
    fan = [[0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 1]]
    flat = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [-1, 0, 0], [0, -1, 0]]
    assert compute(flat, fan, "1/100")["optimum"] == "2"
    slit = compute(flat, fan, "1/100", cuts=[(0, 1)])
    assert slit["status"] == "UNKNOWN" and slit["disk_vertices"] == 6
    explicit = compute(
        flat + [flat[1]], fan[:-1] + [[0, 4, 5]], "1/100", cut_copies=True
    )
    assert explicit["status"] == "UNKNOWN"
    saddle = [[0, 0, 0], [1, 0, 1], [0, 1, -1], [-1, 0, 1], [0, -1, -1]]
    r = compute(saddle, fan, "1/100")
    assert r["status"] == "STRICT_GAP" and 0 in r["defect_vertices"]
    concave = compute(
        [
            [0, 0, 0],
            [1, 0, 0],
            [2, 0, 0],
            [0, 1, 0],
            [1, 1, 0],
            [2, 1, 0],
            [0, 2, 0],
            [1, 2, 0],
        ],
        [[0, 1, 4, 3], [1, 2, 5, 4], [3, 4, 7, 6]],
        "1/10",
        budget=3,
    )
    assert concave["status"] == "STRICT_GAP" and concave["decision"] == "NO"


def test_invalid_input():
    with pytest.raises(ValueError, match="disk|boundary"):
        compute(*box_mesh((1, 1, 1)), epsilon="1/10")
    with pytest.raises(ValueError, match="cut"):
        compute(SQUARE, [[0, 1, 2, 3]], 1, cuts=[[1, 3]])
    with pytest.raises(ValueError, match="planar"):
        compute(SQUARE[:3] + [(0, 1, 1)], [[0, 1, 2, 3]], 1)
    with pytest.raises(TypeError):
        compute(SQUARE, [[0, 1, 2, 3]], 0.1)
    with pytest.raises(ValueError):
        compute(SQUARE, [[0, 1, 2, 3]], 0)


def test_all_primal_cut_trees_and_box_threshold():
    assert all_boxes() == dict(
        cuts_by_edge_count={1: 12, 2: 24, 3: 56, 4: 120, 5: 252, 6: 400, 7: 384},
        per_box=1248,
    )
    points, faces = box_mesh((1, 1, 1))
    cuts = next(c for c in box_trees() if len(c) == 7)
    assert compute(points, faces, "1/10", cuts=cuts, budget="6.049")["decision"] == "NO"
    assert (
        compute(points, faces, "1/10", cuts=cuts, budget="6.05")["decision"]
        == "UNKNOWN"
    )
    assert "box_total_area_at_least" not in compute(
        points, faces, "0.100001", cuts=cuts
    )
    assert F(149, 768) < F(441, 1000) ** 2
    assert F(707, 1000) ** 2 < F(1, 2)
    assert 3 * F(26, 100) ** 2 / 4 > F(1, 20)


def test_box_with_explicit_duplicates():
    v = [
        [0, 0, 1],
        [1, 0, 1],
        [1, 1, 1],
        [0, 1, 1],
        [0, 0, 0],
        [1, 0, 0],
        [1, 0, 0],
        [1, 1, 0],
        [1, 1, 0],
        [0, 1, 0],
        [0, 1, 0],
        [0, 0, 0],
        [0, 1, 0],
        [1, 1, 0],
    ]
    cube = compute(
        v,
        [
            [0, 1, 2, 3],
            [1, 0, 4, 5],
            [2, 1, 6, 7],
            [3, 2, 8, 9],
            [0, 3, 10, 11],
            [5, 4, 12, 13],
        ],
        "1/10",
        cut_copies=True,
    )
    assert cube["box_total_area_at_least"] == "121/20"


def test_pyramid_square_class_independence():
    for n in range(3, 10):
        mesh = pyramid(n)
        r = compute(**mesh)
        assert r["status"] == "EXACT" and r["optimum"].count("sqrt") == n
        verts = mesh["vertices"]
        rad = []
        for i, j, k in mesh["faces"][:-1]:
            (x, y, _), (u, v, _) = verts[j], verts[k]
            rad.append((x - u) ** 2 + (y - v) ** 2 + (x * v - y * u) ** 2)
        for mask in range(1, 2**n):
            t = math.prod(d for k, d in enumerate(rad) if mask >> k & 1)
            assert math.isqrt(t) ** 2 != t


def test_distance_index_against_brute_force():
    triangles = [({i}, ((i, 0, 0), (i, 2, 0), (i, 0, 2))) for i in range(13)]
    tree = DistanceIndex(triangles)
    for p in product((0, 3, 10, 15), (-2, 0, 1, 4), (0, 1, 3)):
        for excluded in (None, 3):
            brute = min(
                DistanceIndex([t]).distance2(p)
                for t in triangles
                if excluded not in t[0]
            )
            assert tree.distance2(p, exclude=excluded) == brute


def test_embedding_allows_only_shared_simplices():
    assert check_embedding(SQUARE, [(0, 1, 2), (0, 2, 3)]) == 1
    face = [(0, 0, 0), (4, 0, 0), (0, 4, 0)]
    for extra in [
        [(1, 1, 0), (2, 1, 0), (1, 2, 0)],
        [(1, 1, -1), (1, 1, 1), (1, 2, 1)],
        [(1, 1, 0), (1, 1, 1), (1, 2, 1)],
    ]:
        with pytest.raises(ValueError, match="Intersection"):
            check_embedding(face + extra, [(0, 1, 2), (3, 4, 5)])
    with pytest.raises(ValueError, match="Intersection"):
        check_embedding(face + [(1, 1, 0)], [(0, 1, 2), (0, 1, 3)])


def test_bunny_value_budget(tmp_path):
    pytest.importorskip("scipy")
    result = bunny(["1/10000"], budget="0.05659", details=tmp_path)
    assert result["checked_pairs"] == 32746
    r = result["values"][0]
    assert (r["disk_vertices"], r["boundary_edges"], r["interior_edges"]) == (
        2604,
        238,
        7333,
    )
    assert r["failed_midpoints"] == 0 and r["positive_witnesses"] == 1332
    assert r["decision"] == "NO" and r["status"] == "STRICT_GAP"
    assert F(r["surface_area_interval"][1]) < F("0.05659") < F(r["total_area_lower"])
    cert = json.loads((tmp_path / "bunny-0.json").read_text())
    kept = set(cert["disjoint_vertices"])
    assert len(kept) == r["disjoint_count"] == 587
    assert sum(
        F(c["gain_lower"])
        for c in cert["positive_curvature_bounds"]
        if c["vertex"] in kept
    ) == F(r["added_area_lower"])
