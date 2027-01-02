"""Exhaustive 4 by 4 audit, local packet tests and larger mesh checks.

This is a finite consistency check. It does not certify nonpenetration.
Run python3 -m scripts.verify_grid with assertions enabled.
"""

import json
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product

from mac_origamizer.grid_witness import yes_audit, check_walls

from mac_origamizer.origamizer_grid import (
    adjacent,
    check_mesh,
    flood,
    make_instance,
    normalized,
    parameters,
    perimeter,
)


def graph_sample():
    # All 4 by 4 induced connected graphs of minimum degree >= 2.
    points = list(product(range(4), repeat=2))
    masks = [
        sum(1 << j for j, q in enumerate(points) if adjacent(p, q)) for p in points
    ]
    for mask in range(1, 1 << 16):
        selected = [i for i in range(16) if mask >> i & 1]
        if any((masks[i] & mask).bit_count() < 2 for i in selected):
            continue
        vertices = [points[i] for i in selected]
        if len(
            flood(
                vertices[0],
                {p: [q for q in vertices if adjacent(p, q)] for p in vertices},
            )
        ) == len(vertices):
            yield vertices


def hamilton(points, cycle):
    start = min(points) if cycle else (0, 0)

    @lru_cache(None)
    def rec(x, left):
        if not left:
            return adjacent(start, x) if cycle else True
        return any(rec(y, left - {y}) for y in left if adjacent(x, y))

    return rec(start, frozenset(points) - {start})


def packet_tests():
    def nonalternating(word, pairs):
        # A repeated label represents a crease, a singleton a free end.
        indices = {x: j for j, x in enumerate(word)}
        mate = {}
        for i, j in pairs:
            assert i not in mate and j not in mate
            mate[i], mate[j] = j, i
        stack = []
        for x in word:
            if x not in mate:
                continue
            if indices[x] < indices[mate[x]]:
                stack.append(x)
            else:
                assert stack.pop() == mate[x]
        assert not stack

    # Actual vertical half-fold maps, scaled by 8. I is parameterized
    # by t in [-4a,-2a]. The tag J denotes O' in the proof.
    a = 8

    def images(x, t):
        p = []
        if t <= -2 * a:
            p.append(("I", (x, t + 4 * a)))
        if -2 * a <= t <= 0 and x >= t:
            p.append(("R", (x, -t)))
        if t >= 0 and x >= 0:
            p.append(("O", (x, t)))
        if t >= 0 and -t <= x <= 0:
            p.append(("J", (-x, t)))
        if x <= -abs(t):
            p.append(("K", (t, -x)))
        assert p and len({b for tag, b in p}) == 1
        return p

    folds = set()
    for x, t in product(range(-a, a + 1), range(-4 * a, 3 * a + 1)):
        pp = images(x, t)
        if len(pp) == 2 and -a < x < a:
            U, V = [p[0] for p in pp]
            folds.add(U + V)
            xx, z = pp[0][1]
            if U + V == "RK":
                assert xx < 0 and z == -xx
    assert folds == {"IR", "RO", "OJ", "JK", "RK"}
    # The last column is preserved under all reflections; for each fold
    # the through order reverses and all copies of that fold are nested.
    signs = {"I": 1, "R": -1, "O": 1, "J": -1, "K": 1}
    word = [0]
    for k in range(13):
        m = 1 << k
        assert len(word) == m and sorted(word) == list(range(m))
        if k:
            assert word[0] == 0 and word[-1] == 1
        for parity in (0, 1):
            nonalternating(word, [(i - 1, i) for i in range(1, m) if i % 2 == parity])
        for u, v in folds:
            assert signs[u] == -signs[v]
            section = [(t, i) for t in (u, v) for i in word[:: signs[t]]]
            nonalternating(section, [((u, i), (v, i)) for i in word])
        # Through packets at a 90-degree turn have the same oriented order.
        nonalternating(
            [(0, i) for i in word] + [(1, i) for i in reversed(word)],
            [((0, i), (1, i)) for i in word],
        )
        word = [2 * i + (i % 2) for i in word] + [
            2 * i + 1 - (i % 2) for i in reversed(word)
        ]

    # The normalized tooth is [0,16]^2. Front layer I covers the
    # incoming part; U covers the remaining diagonal trapezoid.
    for x, y in product(range(65), range(65)):
        intro = x + y <= 64
        exit_side = y <= x
        if 12 <= y <= 20:
            assert intro or exit_side
        if 28 <= x <= 36 and y <= 20:
            assert intro and exit_side
    # For a vertical excursion of length r after reaching the centre,
    # check the exact boundary maps for both transverse polarities.
    r = 1000
    for sign in [-1, 1]:
        for t in range(-8, 9):
            a = sign * t

            def enter(s):
                return (8 + s, 8 + a)

            def down(s):
                return (8 - a, 8 - s)

            def up(s):
                return (8 - a, 8 + s - 2 * r)

            def out(s):
                return (8 + s - 2 * r, 8 - a)

            assert enter(-a) == down(-a)
            assert down(r) == up(r)
            assert up(2 * r - a) == out(2 * r - a)


def audit_stretch():
    """Check exact diameter and both margins on YES and NO targets."""
    cases = []
    for shape in [(2, 2), (3, 2), (4, 4), None]:
        points = (
            list(product(range(shape[0]), range(shape[1])))
            if shape
            else sorted(normalized([]))
        )
        base = make_instance(points, stretch=1)
        nf = len(base["faces"])
        for J in (1, nf**7, 2**nf, 10**30, 10**100):
            out = make_instance(points, stretch=J)
            check_mesh(out)
            check_walls(out)
            if shape:
                assert yes_audit(points, out)["low_excursions"] == len(points) + 2
            H = out["diameter_lower_bound"]
            assert out["gap_YES"] < out["B"] < out["gap_NO"]
            assert out["faces"] == base["faces"] and out["epsilon"] == base["epsilon"]
            assert (
                F(out["epsilon"], H) == F(out["relative_error_upper_bound"]) < F(1, J)
            )
            for name in ("B", "gap_YES", "gap_NO"):
                assert out[name] == J * base[name]
            diameter2 = max(
                sum((a - b) ** 2 for a, b in zip(p, q))
                for p, q in combinations(out["vertices"], 2)
            )
            assert H**2 <= diameter2 < (2 * H) ** 2
            vertices = out["vertices"]
            shortest2 = min(
                sum((x - y) ** 2 for x, y in zip(vertices[i], vertices[j]))
                for face in out["faces"]
                for i, j in perimeter(face)
            )
            # Each narrow column has an edge of length 2d = 20 scaled units.
            assert shortest2 == 20**2
            n = len(points) + 1
            N = 1 << (n - 1).bit_length()
            assert out["scale"] == 40 * 16384 * N
            assert out["epsilon"] == 20 * 2**29 * (4 * n + 20) * N**3
            assert (
                10 * (out["gap_NO"] - out["B"])
                == H * out["scale"]
                == 10 * (out["B"] - out["gap_YES"])
            )
            cases.append(
                dict(
                    grid=shape,
                    faces=nf,
                    stretch=J,
                    diameter_squared=diameter2,
                    shortest_edge_squared=shortest2,
                    epsilon_over_shortest_edge=out["epsilon"] // 20,
                    necessary_ratio_at_budget=out["scale"] // 40,
                    relative_error_upper_bound=out["relative_error_upper_bound"],
                )
            )
    return cases


def audit():
    if not __debug__:
        raise RuntimeError("Run the audit without -O.")
    packet_tests()
    counts = Counter()
    unique = set()
    blocks = 0
    count = 0
    for sites in graph_sample():
        g = normalized(sites)
        key = tuple(sorted(g))
        hc = hamilton(g, True)
        hp = hamilton(g | {(-1, 1)}, False)
        assert hc == hp
        counts[hc] += 1
        if key not in unique:
            unique.add(key)
            mesh = make_instance(sites, stretch=1)
            check_mesh(mesh)
            check_walls(mesh)
            if hp:
                count += 1
                report = yes_audit(sites, mesh)
                assert report["low_excursions"] == len(g) + 2
                blocks += report["checked_faces"]

    assert counts == {True: 196, False: 186}
    assert (len(unique), count, blocks) == (284, 131, 21911)

    for n in [*range(5, 1001), *(2**k + r for k in range(11, 75) for r in [-1, 0, 1])]:
        p = parameters(n)
        b, W, U, M, H, Z, L, D, m, levels = [
            p[k] for k in "unit W U M H Z L D m levels".split()
        ]
        eta = F(1, 100 * n)
        assert F(2 * n * b, W) + F((W + 4 * n * b) ** 2, H**2) < eta
        assert (1 - 2 * eta) * (L + F(2 * b, 5)) > L + F(3 * b, 10)
        assert D - L == 16 * n * 16 and D < n * b
        assert (W + D) * (H + M) < H * (W + L + F(b, 10))
        assert 2 * M < m * W and (W + n * b) ** 2 + (H + M) ** 2 < 4 * H * H
        assert Z + 8 - H + 4 * W + 3 * W + 2 * n * (Z + 8 - H - b) < M
        assert U > m * D + 2 * b and levels[-1][0] == 16
        assert all(h + 2 * a < j for (a, h), (_, j) in zip(levels, levels[1:]))
        assert levels[-1][1] + 32 < Z
        rho = F(b, 100 * (W + n * b))
        assert (
            (1 + rho) * (W + L + F(b, 10))
            < W + L + F(b, 5)
            < (W + L + F(3 * b, 10)) / (1 + rho)
        )
    for i, j in ((6, 8), (3, 14), (21, 2)):
        check_mesh(make_instance(list(product(range(i), range(j)))))
    return dict(
        graphs=sum(counts.values()),
        yes=counts[True],
        no=counts[False],
        unique_targets=len(unique),
        yes_witnesses=count,
        panel_lifts=blocks,
    )


if __name__ == "__main__":
    print(json.dumps(dict(**audit(), stretch_checks=audit_stretch()), indent=2))
