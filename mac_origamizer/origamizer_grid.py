"""Construct the integer grid reduction. Generation never searches for a tour.

Run python3 -m mac_origamizer.origamizer_grid --example or supply a JSON
array of distinct grid points. The finite audit lives in scripts.verify_grid.
"""

import argparse
import json
from fractions import Fraction as F
from itertools import combinations, product
from collections import defaultdict


def adjacent(a, b):
    return abs(a[0] - b[0]) + abs(a[1] - b[1]) == 1


def flood(start, nbr):
    pending = [start]
    seen = set()
    while pending:
        p = pending.pop()
        if p not in seen:
            seen.add(p)
            pending.extend(nbr[p])
    return seen


def normalized(vertices):
    if not isinstance(vertices, (list, tuple)) or not all(
        isinstance(v, (list, tuple)) for v in vertices
    ):
        raise ValueError("Expected an array of grid points")
    if any(len(q) != 2 or any(type(c) is not int for c in q) for q in vertices):
        raise ValueError("Expected pairs of integers")
    g = set(map(tuple, vertices))
    if len(g) != len(vertices):
        raise ValueError("Expected distinct 2D integer grid vertices")
    ng = {q: {p for p in g if adjacent(p, q)} for q in g}
    if not g or min(map(len, ng.values())) < 2 or len(flood(min(g), ng)) != len(g):
        return {(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 2), (1, 2)}
    sx, sy = min(g)
    return {(x - sx, y - sy) for x, y in g}


def parameters(n, stretch=1):
    if type(stretch) is not int or stretch < 1:
        raise ValueError("stretch must be a positive integer")
    N = 1 << (n - 1).bit_length()
    # Lengths expressed in units of d. B is squared and then scaled by 100.
    unit = 65536 * N
    w = 16
    W = 16384 * N * N * unit
    m = W // unit
    U = 4 * m * n * unit
    M = 100 * (n + 1) * (U + 20 * W)
    H = 4096 * m * M * stretch
    Z = H + U + 10 * W
    L = n * unit - unit // 2
    D = L + 16 * n * w
    h = H + U + W
    a = W // 2
    levels = []
    while a >= w:
        levels.append((a, h))
        h += 3 * a
        a //= 2
    return dict(unit=unit, W=W, U=U, M=M, H=H, Z=Z, L=L, D=D, m=m, levels=levels)


def make_instance(vertices, *, ratio=None, stretch=None):
    """Return integer Q, epsilon and budgets. No options preserves the original 10H.

    Specify a positive rational ratio or a positive integer stretch to use the
    comb boundary. The multiplier stretches only the long lower faces.
    """
    if ratio is not None:
        if stretch is not None or isinstance(ratio, (float, bool)):
            raise ValueError("Specify only a rational ratio or an integer stretch")
        ratio = F(ratio)
        if ratio <= 0:
            raise ValueError("ratio must be positive")
        stretch = -(-ratio.denominator // ratio.numerator)
    g = normalized(vertices)
    S = g | {(-1, 1)}
    n = len(S)
    p = parameters(n, 1 if stretch is None else stretch)
    b, W, U, M, H, Z, L, D, m, levels = [
        p[k] for k in "unit W U M H Z L D m levels".split()
    ]
    X0 = -W - b // 2
    ymin, ymax = min(y for x, y in S), max(y for x, y in S)
    ids = {}
    faces = []

    def quad(pts):
        if len(set(pts)) != 4:
            raise ValueError("degenerate")
        faces.append([ids.setdefault(v, len(ids)) for v in pts])

    def rect(a, c, low, high):
        quad([(*a, low), (*c, low), (*c, high), (*a, high)])

    def column(a, c, lev):
        assert all(x < y for x, y in zip(lev, lev[1:]))
        for lo, hi in zip(lev, lev[1:]):
            rect(a, c, lo, hi)

    rect((X0, 0), (-b // 2, 0), 0, H)
    quad([(X0, 0, H), (-b // 2, 0, H), (X0 + 9, 0, H + b), (X0 + 7, 0, H + b)])
    column((X0 + 7, 0), (X0 + 9, 0), [H + b] + [h + 2 * a for a, h in levels] + [Z + 3])

    def bar(a, c):
        rect(a, c, Z + 3, Z + 5)

    bar((X0 + 7, 0), (X0 + 9, 0))
    bar((X0 + 9, 0), (X0 + 16, 0))
    way = [
        (X0 + 8, 0),
        (-W // 2, 0),
        (-W // 2, -2 * n * b),
        (-2 * n * b, -2 * n * b),
        (-2 * n * b, ymin * b),
    ]
    bar((X0 + 16, 0), way[1])
    for a, c in zip(way[1:], way[2:]):
        bar(a, c)

    for j in range(ymin, ymax + 1):
        direction = 1 if (j - ymin) % 2 == 0 else -1
        y = j * b
        last = way[-1]
        for i in sorted((x for x, y0 in S if y0 == j), reverse=direction < 0):

            def loc(x):
                return (i * b + direction * (x - 8), y)

            bar(last, loc(0))
            bar(loc(0), loc(7))
            bar(loc(7), loc(9))
            column(loc(7), loc(9), [0, H, H + b, Z, Z + 3])
            quad(
                [
                    (*loc(9), Z + 3),
                    (*loc(13), Z + 3),
                    (*loc(11), Z + 5),
                    (*loc(9), Z + 5),
                ]
            )
            quad(
                [
                    (*loc(13), Z + 3),
                    (*loc(16), Z + 3),
                    (*loc(16), Z + 5),
                    (*loc(11), Z + 5),
                ]
            )
            last = loc(16)
        end = (direction * 2 * n * b, y)
        way.append(end)
        if j < ymax:
            bar(last, end)
            way.append((end[0], y + b))
            bar(end, way[-1])
        else:
            bar(last, (end[0] - direction * b, y))
    T = sum(abs(a[0] - c[0]) + abs(a[1] - c[1]) for a, c in zip(way, way[1:]))
    M0 = Z + 8 - H + 4 * sum(a for a, h in levels) + T + 2 * n * (Z + 8 - H - b)
    assert T < 3 * W and U < M0 < M < m * W // 2 and U > m * D + 2 * b
    assert (W + D) * (H + M) < H * (W + L + b // 10)
    mesh = dict(
        vertices=[[10 * t for t in v] for v in ids],
        faces=faces,
        epsilon=100 * H,
        B=100 * H * (W + L) + 20 * H * b,
        gap_YES=100 * H * (W + L) + 10 * H * b,
        gap_NO=100 * H * (W + L) + 30 * H * b,
        scale=10 * b,
    )
    if stretch is not None:
        eps = U + 20 * W
        assert eps * 409600 * (n + 1) * m * stretch == H
        assert (W + b // 2 + 2 * n * b) ** 2 + (4 * n * b) ** 2 < (2 * W) ** 2
        assert (2 * W) ** 2 + (Z + 16 - H) ** 2 < (eps - W) ** 2
        mesh.update(
            epsilon=10 * eps,
            stretch=stretch,
            diameter_lower_bound=10 * H,
            relative_error_upper_bound=str(F(eps, H)),
        )
        if ratio is not None:
            assert F(eps, H) < ratio
    return mesh


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def perimeter(L):
    return zip(L, L[1:] + L[:1])


def facet_data(points):
    (axis,) = [i for i in [0, 1] if len({p[i] for p in points}) == 1]
    xy = [(p[1 - axis], p[2]) for p in points]
    turns = [orient(xy[j - 1], xy[j], xy[(j + 1) % 4]) for j in range(4)]
    assert min(turns) > 0 or max(turns) < 0
    bounds = [(min(c), max(c)) for c in zip(*points)]
    return axis, xy, bounds


def interval(polygon, x):
    z = []
    for (a, b), (c, d) in perimeter(polygon):
        if a == x:
            z.append(F(b))
        if min(a, c) < x < max(a, c):
            z.append(b + F((x - a) * (d - b), c - a))
    assert z
    return min(z), max(z)


def check_contact(A, B, common):
    # The broad phase has found overlapping 3D boxes.
    ax, p, box = A
    bx, q, other = B
    assert len(common) <= 2
    if ax == bx:
        # A supporting axis separates the closed convex polygons except
        # for a shared vertex or a whole shared edge.
        for poly in (p, q):
            for a, c in perimeter(poly):
                x = [orient(a, c, r) for r in p]
                y = [orient(a, c, r) for r in q]
                if max(x) < min(y) or max(y) < min(x):
                    assert not common
                    return
                if max(x) == min(y) or min(x) == max(y):
                    # Project contact sets onto the common line.
                    value = max(x) if max(x) == min(y) else min(x)

                    def proj(r):
                        return (c[0] - a[0]) * r[0] + (c[1] - a[1]) * r[1]

                    xx = [proj(r) for r, t in zip(p, x) if t == value]
                    yy = [proj(r) for r, t in zip(q, y) if t == value]
                    lo, hi = max(min(xx), min(yy)), min(max(xx), max(yy))
                    expected = set() if lo > hi else {lo, hi}
                    assert {proj((r[1 - ax], r[2])) for r in common} == expected
                    return
        raise AssertionError("coplanar interiors intersect")
    l1, r1 = interval(p, other[bx][0])
    l2, r2 = interval(q, box[ax][0])
    lo, hi = max(l1, l2), min(r1, r2)
    assert {r[2] for r in common} == (set() if lo > hi else {lo, hi})


def check_mesh(mesh):
    """Audit contacts, links, orientation, connectedness and topology."""
    if not __debug__:
        raise RuntimeError("Mesh audit requires Python assertions (disable -O).")
    v = list(map(tuple, mesh["vertices"]))
    fs = mesh["faces"]
    assert len(set(v)) == len(v)
    assert all(len(p) == 3 and all(type(x) is int for x in p) for p in v)
    assert all(
        len(f) == 4
        and len(set(f)) == 4
        and all(type(i) is int and 0 <= i < len(v) for i in f)
        for f in fs
    )
    E = defaultdict(list)
    links = [defaultdict(set) for _ in v]
    graph = defaultdict(set)
    pdata = []
    for f in fs:
        pdata.append(facet_data([v[i] for i in f]))
        for j, (a, c) in enumerate(perimeter(f)):
            E[tuple(sorted((a, c)))].append((a, c))
            graph[a].add(c)
            graph[c].add(a)
            links[a][f[j - 1]].add(c)
            links[a][c].add(f[j - 1])
    for i, j in combinations(range(len(fs)), 2):
        A, B = pdata[i], pdata[j]
        if any(left > r2 or l2 > r for (left, r), (l2, r2) in zip(A[2], B[2])):
            continue
        common = set(fs[i]) & set(fs[j])
        if len(common) == 2:
            assert all(common in [{x, y} for x, y in perimeter(fs[k])] for k in (i, j))
        check_contact(A, B, {v[k] for k in common})
    assert len(v) - len(E) + len(fs) == 1 and len(flood(0, graph)) == len(v)
    bd = defaultdict(set)
    for (a, c), edge in E.items():
        if len(edge) == 2:
            assert edge[0] == edge[1][::-1]
        else:
            assert len(edge) == 1
            bd[a].add(c)
            bd[c].add(a)
    assert len(flood(next(iter(bd)), bd)) == len(bd)
    assert all(len(a) == 2 for a in bd.values())
    for i, t in enumerate(links):
        assert len(flood(next(iter(t)), t)) == len(t)
        assert all(1 <= len(u) <= 2 for u in t.values())
        assert sum(len(u) == 1 for u in t.values()) == (2 if i in bd else 0)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--example", action="store_true")
    group.add_argument(
        "sites", type=argparse.FileType("r", encoding="utf-8"), nargs="?"
    )
    scale = parser.add_mutually_exclusive_group()
    scale.add_argument(
        "--ratio", help="Strict bound on epsilon / diameter, e.g. 1e-100"
    )
    scale.add_argument(
        "--stretch", type=int, help="Use the comb with integer height multiplier J"
    )
    parser.add_argument(
        "--audit-yes",
        action="store_true",
        help="Search for a tour on at most 20 vertices and check its face lifts and comb",
    )
    args = parser.parse_args(argv)
    try:
        if args.example:
            sites = list(product(range(3), range(2)))
        else:
            with args.sites as stream:
                sites = json.load(stream)
        if args.audit_yes and args.stretch is None and args.ratio is None:
            args.stretch = 1
        mesh = make_instance(sites, ratio=args.ratio, stretch=args.stretch)
        check_mesh(mesh)
        if args.audit_yes:
            from .grid_witness import yes_audit

            if len(sites) > 20:
                parser.error(
                    "--audit-yes is exponential and accepts at most 20 vertices"
                )
            mesh["audit"] = yes_audit(sites, mesh)
    except (ValueError, RuntimeError, ZeroDivisionError) as e:
        parser.error(str(e))
    print(json.dumps(mesh, indent=1))


if __name__ == "__main__":
    main()
