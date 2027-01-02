from fractions import Fraction as F
from pathlib import Path
from random import Random
from xml.etree import ElementTree

import pytest

from mac_origamizer.cli import run
from mac_origamizer.exporters import read_fold
from mac_origamizer.single_sheet import _check_crease_pose

from mac_origamizer.origamizer_exact import (
    convex_development,
    minimum_brook,
    brook_predicate,
    continuous_brook,
    minimum_banks,
    sub,
    cross,
    norm2,
    edges,
    trivalent_obstructions,
    segment_distance2,
)


def test_convex_development():
    # Three rectangular panels, including two right-angle folds.
    v = [(x, y, z) for x, z in [(0, 0), (2, 0), (2, 2), (4, 2)] for y in (0, 1)]
    faces = [[2 * i, 2 * i + 2, 2 * i + 3, 2 * i + 1] for i in range(3)]
    net = convex_development(v, faces)
    assert net["area"] == 6 and net["hinges"] == [(2, 3), (4, 5)]
    assert (
        convex_development(
            [(0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0)], [[0, 1, 2], [0, 2, 3]]
        )["hinges"]
        == []
    )
    # The two-facet disk in the output-size argument. Its natural net is nonconvex.
    w = [
        (-1, 0, 0),
        (1, 0, 0),
        ("1/8", 2, 0),
        ("-1/8", 2, 0),
        ("1/8", 2, 16),
        ("-1/8", 2, 16),
    ]
    assert convex_development(w, [[0, 1, 2, 3], [3, 2, 4, 5]]) is None


def test_brook_examples():
    # Pure length constraint: max gap 1/2, total length 9/4.
    pts = [F(i, 32) for i in range(73)]
    picked = minimum_brook(pts, "3/4", "5/8")
    assert len(picked) - 1 == 5
    assert list(continuous_brook(0, "9/4", "3/4", "5/8")) == picked
    # Contacts in the relative interior of a horizontal segment.
    line = [((-2, 1), (5, 1))]
    assert list(continuous_brook(0, 3, "3/4", 4, line)) == [0, 1, 2, 3]
    # Point contact at (0, 3/4) for the first unit gap.
    assert list(continuous_brook(0, 2, "3/4", 4, [((0, "3/4"), (0, "3/4"))])) == [
        0,
        1,
        2,
    ]


def test_continuous_contact():
    rng = Random(2017)
    for _ in range(80):
        obs = []
        for _ in range(2):
            x0, y0 = F(rng.randint(-5, 15), 5), F(rng.randint(2, 8), 5)
            dx, dy = rng.choice([(3, 4), (-3, 4), (0, 5), (5, 0), (0, 0)])
            sign = rng.choice([-1, 1])
            obs.append(((x0, sign * y0), (x0 + F(dx, 5), sign * (y0 + F(dy, 5)))))
        seq = list(continuous_brook(0, 3, "3/4", 3, obs))
        safe0 = brook_predicate("3/4", 3, obs)
        for x0, x1 in zip(seq, seq[1:]):
            assert safe0(x0, x1)
            # Each non-final gap must attain the size bound or have exact
            # contact with a closed obstacle away from its starting point.
            h, mid = (x1 - x0) / 2, (x0 + x1) / 2
            r2 = h * h * F(25, 16)
            assert (
                x1 == 3
                or 4 * r2 == 9
                or any(
                    segment_distance2((mid, h * s), a, b) == r2
                    for s in (F(3, 4), -F(3, 4))
                    for a, b in obs
                )
            )
        candidate_set = sorted(set(seq + [F(i, 8) for i in range(25)]))
        assert minimum_brook(candidate_set, "3/4", 3, obs) == seq
    assert minimum_brook([0, 1], 1, 2, [((F(1, 2), -1), (F(1, 2), 1))]) is None


def test_discrete_exhaustive():
    # Compare against all subsequences of the interior candidates.
    rng = Random(2017)
    for _ in range(300):
        n = rng.randint(3, 10)
        x = sorted(F(t, 8) for t in rng.sample(range(25), n))
        segs = [
            (
                (F(rng.randint(0, 24), 8), F(rng.randint(1, 12), 8)),
                (F(rng.randint(0, 24), 8), F(rng.randint(1, 12), 8)),
            )
            for _ in range(rng.randint(0, 3))
        ]
        args = (F(rng.randint(1, 7), 4), F(rng.randint(4, 24), 8), segs)
        solve = minimum_brook(x, *args)
        safe = brook_predicate(*args)
        pair = {(i, j): safe(x[i], x[j]) for i in range(n) for j in range(i + 1, n)}
        best = n + 1
        for mask in range(1 << (n - 2)):
            path = [0] + [k + 1 for k in range(n - 2) if mask & (1 << k)] + [n - 1]
            if all(pair[a, b] for a, b in zip(path, path[1:])):
                best = min(best, len(path))
        assert (n + 1 if solve is None else len(solve)) == best


def test_bank_examples():
    # Eight-fifths-wide strip, centers spaced at 6/5. Exact touching at
    # chosen cell corners when the half width is 4/5 and half gap is 3/5.
    strip = [(0, 0), (6, 0), (6, "8/5"), (0, "8/5")]
    row = [(F(i, 5), F(4, 5)) for i in range(31)]
    assert minimum_banks(strip, [], row, 1) == [3, 9, 15, 21, 27]
    assert minimum_banks(strip, row, [], 1) == []
    square = [(0, 0), (2, 0), (2, 2), (0, 2)]
    assert minimum_banks(square, square, [], 1) is None
    # Four corners and all four sides are covered, but a central hole remains.
    assert minimum_banks(square, square, [(1, 1)], 1) == [0]


def test_banks_exhaustive():
    square = [(0, 0), (2, 0), (2, 2), (0, 2)]

    # Check the sweep vs. exhaustive subsets, with a separate method for
    # the covered-area test: clip one nearest-site cell at a time.
    def complete(poly, sites, radius):
        if not sites:
            return False
        for a in sites:
            cell = [tuple(map(F, p)) for p in poly]
            for b in sites:

                def f(p):
                    return norm2(sub(p, a)) - norm2(sub(p, b))

                out = []
                for u, v0 in edges(cell):
                    fu, fv = f(u), f(v0)
                    if fu <= 0:
                        out.append(u)
                    if fu * fv < 0:
                        t = fu / (fu - fv)
                        out.append(tuple(x + t * (y - x) for x, y in zip(u, v0)))
                cell = out
            if any(norm2(sub(w, a)) > radius**2 for w in cell):
                return False
        return True

    from itertools import combinations

    rng = Random(173)
    for z in range(60):
        poly = [
            square,
            [(0, 0), (2, 0), (2, 1), (1, 2), (0, 2)],
            [(0, 0), (2, 0), (0, 2)],
        ][z % 3]
        sites = rng.sample(
            [
                (F(i, 2), F(j, 2))
                for i in range(5)
                for j in range(5)
                if all(
                    cross(sub(v, u), sub((F(i, 2), F(j, 2)), u)) >= 0
                    for u, v in edges(poly)
                )
            ],
            7,
        )
        rad = F(rng.randint(3, 7), 4)
        nfix = z % 3
        fixed, opts = sites[:nfix], sites[nfix:]
        ans = minimum_banks(poly, fixed, opts, rad)
        best = next(
            (
                k
                for k in range(len(opts) + 1)
                if any(
                    complete(poly, fixed + list(sel), rad)
                    for sel in combinations(opts, k)
                )
            ),
            None,
        )
        assert (None if ans is None else len(ans)) == best
        if ans is not None:
            assert complete(poly, fixed + [opts[i] for i in ans], rad)


def test_direct_preconditions_and_unavailable_roots():
    # First edge is irrational, but the second edge can seed the unfolding.
    assert convex_development([(0, 0, 0), (1, 1, 0), (1, 0, 0)], [[0, 1, 2]])[
        "area"
    ] == F(1, 2)
    with pytest.raises(NotImplementedError, match="square root"):
        convex_development([(0, 0, 0), (1, 0, 0), (0, 1, 1)], [[0, 1, 2]])
    with pytest.raises(ValueError, match="planar"):
        convex_development(
            [(0, 0, 0), (1, 0, 0), (1, 1, 0), ("1/9", "8/9", "4/9")], [[0, 1, 2, 3]]
        )
    with pytest.raises(ValueError, match="boundary"):
        convex_development(
            [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)],
            [[0, 1, 2], [0, 2, 3], [0, 3, 1], [1, 3, 2]],
        )


def test_trivalent_obstruction_is_cut_specific():
    vertices = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, "0.0000000000000000001")]
    tris = [(0, 1, 2), (0, 2, 3), (0, 3, 1)]
    assert trivalent_obstructions(vertices, tris) == [(0, (1, 2, 3), F(1, 10**19))]
    assert trivalent_obstructions(vertices, tris, [(3, 0)]) == []
    assert convex_development(vertices, tris) is None
    assert trivalent_obstructions(vertices[:3] + [(-1, -1, 0)], tris) == []


def test_exact_export_and_rejection(tmp_path):
    strip = Path(__file__).parents[1] / "samples/direct-strip.obj"
    svg, fold = tmp_path / "strip.svg", tmp_path / "strip.fold"
    _, _, warnings = run(
        str(strip), svg, fold, 0, sheet_method="exact", paper_shape="rectangle"
    )
    assert any("minimum paper area 6." in msg for msg in warnings)
    p = read_fold(fold)
    _check_crease_pose(p)
    assert p.surface_sources == list(range(6))
    assert sorted(c.angle for c in p.creases if c.angle) == [-90, 90]
    saved = svg.read_bytes()
    with pytest.raises(ValueError, match="square"):
        run(str(strip), svg, None, 0, sheet_method="exact", paper_shape="square")
    assert svg.read_bytes() == saved


def test_exact_square_axes_and_obj_decimal_input(tmp_path):
    obj, svg = tmp_path / "square.obj", tmp_path / "square.svg"
    # A rational diagonal starts the traversal. SVG bounds must be tight.
    obj.write_text("v 0 0 0\nv 0.2 0 0\nv 0.1 0.1 0\nv 0.1 -0.1 0\nf 1 2 3\nf 2 1 4\n")
    _, _, warnings = run(
        str(obj), svg, None, 0, sheet_method="exact", paper_shape="square"
    )
    assert any("minimum paper area 1/50." in msg for msg in warnings)
    root = ElementTree.parse(svg).getroot()
    for attr in ("data-paper-width", "data-paper-height"):
        assert float(root.get(attr)) == pytest.approx(0.02**0.5)


def test_brook_length_nine_and_exact_tangency():
    xs = minimum_brook(range(10), "3/4", "5/2")
    assert xs == [0, 2, 4, 6, 8, 9] == list(continuous_brook(0, 9, "3/4", "5/2"))
    assert minimum_brook([0, 1], "3/4", 3, [((0, "3/4"), (0, "3/4"))]) == [0, 1]
    with pytest.raises(ValueError, match="hits"):
        list(continuous_brook(0, 2, "3/4", 2, [((1, -1), (1, 1))]))
    with pytest.raises(TypeError):
        minimum_brook([0.0, 1], 1, 1)
    with pytest.raises(ValueError):
        minimum_brook([0, 1, 1], 1, 1)


def test_chord_disks_on_an_arc_are_not_nested():
    # The obstacle is outside both large disks for AC and inside one for AB.
    a, b, c = (-1, 0), (0, 1), (1, 0)
    p = (-F(11, 10), F(1, 10))

    def clear(end):
        x, y = sub(end, a)
        for t in (F(3, 4), -F(3, 4)):
            center = (a[0] + (x - t * y) / 2, a[1] + (y + t * x) / 2)
            if norm2(sub(p, center)) < norm2(sub(a, center)):
                return False
        return True

    assert clear(c) and not clear(b)


def test_bank_vertical_strip_and_duplicates():
    poly = [(0, 0), (0, 6), ("8/5", 6), ("8/5", 0)]
    row = [(F(4, 5), F(i, 5)) for i in range(31)]
    assert minimum_banks(poly, [], row, 1) == [3, 9, 15, 21, 27]
    square = [(0, 0), (2, 0), (2, 2), (0, 2)]
    assert minimum_banks(square, square, [(0, 0), (1, 1), (1, 1)], 1) == [1]
    assert minimum_banks(square, [(1, 1)], row, 2) == []
    with pytest.raises(ValueError, match="convex"):
        minimum_banks(square + [(1, 1)], [], [], 1)
