"""Finite witness checker for the comb construction. Search is exponential."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from math import isqrt

from .origamizer_grid import normalized, parameters, adjacent, perimeter, orient


def _excursions(heights, H):
    """Read the cyclic sequence, contracting only arcs entirely above H."""
    assert min(heights) == 0 and all(z == 0 or z >= H for z in heights)
    lows = 0
    for j, z in enumerate(heights):
        if z == 0 and heights[j - 1] > 0:
            assert heights[j - 1] == H
            assert heights[(j + 1) % len(heights)] == 0
            assert heights[(j + 2) % len(heights)] == H
            lows += 1
    assert heights.count(0) == 2 * lows
    return lows


def check_walls(mesh):
    """Verify the sufficient conditions for Walls.escape at every h in [0,H]."""
    vertices = mesh["vertices"]
    x0 = min(p[0] for p in vertices)
    H = mesh["diameter_lower_bound"]
    assert all(p[2] >= 0 for p in vertices)
    assert any(
        {tuple(vertices[i]), tuple(vertices[j])} == {(x0, 0, 0), (x0, 0, H)}
        for face in mesh["faces"]
        for i, j in perimeter(face)
    )
    for face in mesh["faces"]:
        x, y, z = zip(*(vertices[i] for i in face))
        # Every point below or on the equator of any relevant ball
        # belongs to a face on one of the finitely many row planes.
        # RowPanels in Relative.lean uses the unscaled lattice.
        assert (len(set(y)) == 1 and y[0] % mesh["scale"] == 0) or (
            len(set(x)) == 1 and min(z) > H
        )


def _interior_lift(
    face, target, pre, forward, boundary, gaps, W, D, H, U, m, full, top
):
    """Check all of a convex face except for the actual target boundary.

    After the last halving, x and 2w-x map to the same strip coordinate.
    If a visible copy touches u=0, use its *whole* reflected copy for
    interior coverage. Never reflect just one vertex of a polygon.
    """
    if min(v for _, v in pre) >= top - 8 and min(u for u, _ in pre) == 0:
        assert all(0 <= u <= 16 for u, _ in pre)
        pre = [(32 - u, v) for u, v in pre]
        assert all(forward(*uv) == pt for uv, pt in zip(pre, target))
    for u, v in pre:
        assert 0 <= u < W + D and 0 <= v < full
        assert v < H + U + m * (W - u)
    # On a convex quadrilateral a nonconstant affine inequality is
    # tight only on a supporting edge or at a single vertex.
    for coord in zip(*pre):
        zeros = {i for i, x in zip(face, coord) if x == 0}
        assert zeros <= boundary.keys()
        if len(zeros) > 1:
            assert len(zeros) == 2
            assert any({i, j} == zeros and boundary[i] == j for i, j in perimeter(face))
    x, y = zip(*pre)
    if min(y) <= H:
        assert all(max(x) < left or right < min(x) for left, right in gaps)


def yes_audit(sites, mesh):
    """Independent exact check of the exposed lifts. All lengths are in d.
    Find one witness by search, used ONLY by tests on small YES examples.
    """
    if not __debug__:
        raise RuntimeError("Witness checks require assertions")
    check_walls(mesh)
    S = normalized(sites) | {(-1, 1)}
    n = len(S)
    pp = parameters(n, mesh["stretch"])
    b, W, U, M, H, Z, L, D, m, levels = [
        pp[k] for k in "unit W U M H Z L D m levels".split()
    ]

    @lru_cache(None)
    def path(q, left):
        if not left:
            return (q,)
        for t in sorted(left):
            if adjacent(q, t):
                r = path(t, left - {t})
                if r:
                    return (q,) + r

    perm = path((0, 0), frozenset(S) - {(0, 0)})
    if not perm:
        raise ValueError("--audit-yes requires a YES instance")
    assert perm[-1] == (-1, 1)

    # Construct the lower cross section as true integral segments.
    pieces = []
    tails = {}
    A = (-b // 2, 0)

    def step(p):
        start = pieces[-1][2] if pieces else A
        d2 = sum((x - y) ** 2 for x, y in zip(start, p))
        length = isqrt(d2)
        assert length * length == d2 and length > 0
        s = pieces[-1][0] if pieces else 0
        pieces.append((s + length, start, p, length))

    for j, q in enumerate(perm):
        X, Y = (q[0] * b, q[1] * b)
        before = perm[j - 1] if j else (-1, 0)
        after = perm[j + 1] if j + 1 < n else (-2, 1)
        dx, dy = before[0] - q[0], before[1] - q[1]
        ex, ey = after[0] - q[0], after[1] - q[1]
        side = dx or -ex or dy
        step((X + 64 * dx, Y + 64 * dy))
        step((X + 48 * side, Y))
        tails[q] = (W + pieces[-1][0] + 48, -side)
        step((X - 48 * side, Y))
        if j + 1 < n:
            step((X + 64 * ex, Y + 64 * ey))
    assert L <= pieces[-1][0] <= L + 8 * n * 16
    step((pieces[-1][2][0] - (D - pieces[-1][0]), pieces[-1][2][1]))
    assert pieces[-1][0] == D

    def intersects(p0, p1, q0, q1):
        return (
            all(
                max(min(t[0:2]), min(t[2:4])) <= min(max(t[0:2]), max(t[2:4]))
                for t in zip(p0, p1, q0, q1)
            )
            and orient(p0, p1, q0) * orient(p0, p1, q1) <= 0
            and orient(q0, q1, p0) * orient(q0, q1, p1) <= 0
        )

    curve = [(0, (-W - b // 2, 0), A, W)] + pieces
    for i, j in combinations(range(len(curve)), 2):
        a, c = curve[i][1:3]
        g, h = curve[j][1:3]
        if j == i + 1:
            assert c == g and (
                orient(a, c, h)
                or sum((z - y) * (x - y) for x, y, z in zip(a, c, h)) < 0
            )
        else:
            assert not intersects(a, c, g, h)

    # Plan the top strip using centreline arclength. Straight pieces and
    # turns are independent of perm.
    X0 = -W - b // 2
    ymin, ymax = min(y for x, y in S), max(y for x, y in S)
    beta = [
        (X0 + 8, 0),
        (-W // 2, 0),
        (-W // 2, -2 * n * b),
        (-2 * n * b, -2 * n * b),
        (-2 * n * b, ymin * b),
    ]
    for j in range(ymin, ymax + 1):
        end = ((1 if (j - ymin) % 2 == 0 else -1) * 2 * n * b, j * b)
        beta.append(end)
        if j < ymax:
            beta.append((end[0], end[1] + b))
    ell = 0
    segments = []
    teeth = []
    for a, c in zip(beta, beta[1:]):
        length = abs(c[0] - a[0]) + abs(c[1] - a[1])
        dx, dy = (c[0] - a[0]) // length, (c[1] - a[1]) // length
        segments.append((ell, ell + length, a, dx, dy))
        for i, j in S:
            if dy == 0 and a[1] == j * b and 0 < (i * b - a[0]) * dx < length:
                teeth.append((ell + (i * b - a[0]) * dx, i * b, j * b, dx))
        ell += length
    teeth.sort()
    assert len(teeth) == n
    top = Z + 8 + 4 * sum(a for a, h in levels)
    r = Z + 8 - H - b
    full = top + ell + 2 * r * n
    assert H + U < full < H + M

    def forward(u, v):
        # Apply the original piecewise folding from paper to space.
        assert 0 <= u <= W + D and 0 <= v <= min(full, H + U + m * (W - u))
        if u > W:
            for end, a, c, length in pieces:
                if u - W <= end:
                    return tuple(
                        F(y) + F((z - y) * (end - u + W), length) for z, y in zip(a, c)
                    ) + (v,)
            raise AssertionError
        X = u
        z = v
        for a, h in levels:
            if z <= h + 2 * a:
                return X0 + X, 0, z
            t = z - h - 4 * a
            xi = a - X
            if t <= 0 and xi >= t:
                return X0 + X, 0, h - t
            if xi <= -abs(t):
                return X0 + a - t, 0, h - xi
            X = a - abs(xi)
            z -= 4 * a
        assert 0 <= X <= 16
        if z <= Z + X:
            return X0 + X, 0, z
        s = z - Z - 8
        alpha = X - 8
        for mid, i, j, dx in teeth:
            if s <= mid - alpha:
                break
            if s <= mid + r:
                return i - alpha * dx, j, Z + 8 - (s - mid)
            if s <= mid + 2 * r - alpha:
                return i - alpha * dx, j, Z + 8 + s - mid - 2 * r
            s -= 2 * r
            alpha = -alpha
        for start, h, a, dx, dy in segments:
            if s <= h:
                return a[0] + dx * (s - start), a[1] + dy * (s - start), Z + 8 + alpha
        raise AssertionError

    def lift(P):
        # Inverse rule selected from the declared frontmost panel at the
        # face centroid. Extend that affine rule to all four corners.
        x, y, z = [F(sum(t), 4) for t in zip(*P)]
        if z < H + b:
            if x < -b or (y == 0 and x < -2):
                return [(X - X0, V) for X, Y, V in P]
            q = ((x + b // 2) // b, (y + b // 2) // b)
            offset, direction = tails[q]
            return [(offset + direction * (X - q[0] * b), V) for X, Y, V in P]
        if X0 <= x < X0 + 16:
            extra = 4 * sum(a for a, h in levels if h + 2 * a < z)
            return [(X - X0, V + extra) for X, Y, V in P]
        for k, (mid, i, j, dx) in enumerate(teeth):
            if y == j and -8 < x * dx - i * dx < 8:

                def from_branch(Pt):
                    X, Y, V = Pt
                    pos = (X - i) * dx
                    alpha = (-1) ** k
                    if z < Z:
                        return exposed(
                            -alpha * pos, 3 * k + 2, mid + 2 * k * r + Z + 8 - V
                        )
                    if (x - i) * dx + 8 + z - Z < 16:
                        return exposed(
                            alpha * (V - Z - 8), 3 * k + 1, mid + 2 * k * r + pos
                        )
                    return exposed(
                        -alpha * pos, 3 * k + 3, mid + 2 * (k + 1) * r + V - Z - 8
                    )

                return list(map(from_branch, P))
        for start, h, a, dx, dy in segments:
            if (x - a[0]) * dy != (y - a[1]) * dx:
                continue
            s = start + dx * (x - a[0]) + dy * (y - a[1])
            if start < s < h:
                k = sum(mid < s for mid, i, j, dr in teeth)
                return [
                    exposed(
                        (-1) ** k * (V - Z - 8),
                        3 * k + 1,
                        start + dx * (X - a[0]) + dy * (Y - a[1]) + 2 * k * r,
                    )
                    for X, Y, V in P
                ]
        raise AssertionError(P)

    def exposed(alpha, flips, progress):
        a = 8 + alpha
        return (32 - a if flips % 2 else a, top + progress)

    def diameter2(p, q):
        return sum((x - y) ** 2 for x, y in zip(p, q))

    # Include both (0,H) and (W+D,H) as explicit points when checking
    # the cycle, though they are collinear with the actual side vertices.
    gaps = [(W + i * b + b // 8, W + i * b + b // 4) for i in range(n)]
    cpoly = [(0, 0)]
    for i, (left, right) in enumerate(gaps):
        cpoly.extend([(left, 0), (left, H), (right, H), (right, 0)])
        assert W < left < right < W + D
        center = tails[perm[i]][0]
        assert 0 <= center - W - i * b - b // 2 <= 8 * n * 16
        assert (
            right < center - 1 < center + 1 < (gaps[i + 1][0] if i + 1 < n else W + D)
        )
    cpoly.extend(
        [(W + D, 0), (W + D, H + U - m * D), (W - F(full - H - U, m), full), (0, full)]
    )
    assert H + 2 * b < H + U - m * D < full
    assert 0 < cpoly[-2][0] < W
    for u, v in cpoly:
        X, Y, z = forward(u, v)
        assert X0 <= X <= 2 * n * b and -2 * n * b <= Y <= 2 * n * b
        assert z == v if v <= H else H <= z <= Z + 16

    # Read the other boundary from the oriented target, without using
    # the tour. Label order need not agree between the two boundaries.
    directed = Counter(edge for face in mesh["faces"] for edge in perimeter(face))
    succ = {i: j for i, j in directed if (j, i) not in directed}
    first = mesh["vertices"].index([10 * X0, 0, 10 * H])
    chain = []
    cur = first
    for _ in range(len(succ)):
        assert cur not in chain
        chain.append(cur)
        cur = succ[cur]
    assert cur == first
    heights = [mesh["vertices"][i][2] for i in chain]
    lows = _excursions(heights, 10 * H)
    assert (
        lows
        == n + 1
        == _excursions(
            [H] + [v for _, v in cpoly[:-3]] + [H] + [v for _, v in cpoly[-3:]], H
        )
    )
    assert mesh["epsilon"] == 10 * (U + 20 * W)
    assert (2 * W) ** 2 + (Z + 16 - H) ** 2 < (U + 19 * W) ** 2
    polygon_list = []
    for face in mesh["faces"]:
        P = [tuple(t // 10 for t in mesh["vertices"][i]) for i in face]
        pre = lift(P)
        for i, j in combinations(range(4), 2):
            assert diameter2(P[i], P[j]) == diameter2(pre[i], pre[j])
        for uv, pt in zip(pre, P):
            assert forward(*uv) == pt, (P, pre, uv, pt, forward(*uv))
        centre = [F(sum(t), 4) for t in zip(*pre)]
        assert forward(*centre) == tuple(F(sum(t), 4) for t in zip(*P))
        x, y = zip(*pre)
        _interior_lift(face, P, pre, forward, succ, gaps, W, D, H, U, m, full, top)
        polygon_list.append((pre, min(x), max(x), min(y), max(y)))

    # Exact separating-axis test, allowing shared edges and endpoints.
    for (p, a, c, g, h), (q, e, f, j, k) in combinations(polygon_list, 2):
        if c <= e or f <= a or h <= j or k <= g:
            continue
        for t, u in list(perimeter(p)) + list(perimeter(q)):
            X = [orient(t, u, v) for v in p]
            Y = [orient(t, u, v) for v in q]
            if max(X) <= min(Y) or max(Y) <= min(X):
                break
        else:
            raise AssertionError((p, q))
    return dict(
        checked_faces=len(polygon_list),
        low_excursions=lows,
        effective_boundary=[
            [int(10 * x) if (10 * x) % 1 == 0 else str(10 * x) for x in row]
            for row in cpoly
        ],
        path=[list(q) for q in perm],
    )
