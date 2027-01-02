"""Area-only certificates under the assumptions of Demaine and Tachi §2.

Input is an embedded face-to-face disk with strictly convex planar facets.
Use cuts on an embedded mesh, or cut_copies=True on a pre-split disk.
Only distinct copies of the same physical vertex/edge may coincide.
No self-intersection check is performed. Run with python3 -m
mac_origamizer.origamizer_value mesh.json [--budget 6].
"""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from math import ceil, isqrt, lcm
import json

from .origamizer_exact import _cross3, dot, edges, norm2, q, sub
from .value_geometry import DistanceIndex, box_min_side_sq, disk_topology


def rr(x):
    """Nonnegative rational root if it exists, else None."""
    r = F(isqrt(x.numerator), isqrt(x.denominator))
    return r if r * r == x else None


def root_text(x):
    a = rr(x)
    return str(a) if a is not None else "sqrt(" + str(x) + ")"


def put(s, d, c):
    # s represents sum_d c_d sqrt(d). Combine equal square classes.
    if not c or not d:
        return
    for k in s:
        r = rr(d / k)
        if r is not None:
            s[k] += r * c
            if not s[k]:
                del s[k]
            return
    r = rr(d)
    if r is None:
        s[d] = c
    else:
        s[F(1)] = c * r


def sign(s):
    # Nonzero linear combinations of distinct square classes cannot be
    # zero. Enclose each root between rigorous dyadic bounds until separated.
    if not s:
        return 0
    if len(s) == 1:
        return 1 if next(iter(s.values())) > 0 else -1
    b = 16
    while True:
        lo = hi = F(0)
        for d, c in s.items():
            k = isqrt((d.numerator << (2 * b)) // d.denominator)
            a = c * k
            lo += min(a, a + c)
            hi += max(a, a + c)
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        b *= 2


def _exact_imaginary(corners):
    """Symbolic fallback for zeros and intervals straddling the real axis."""
    sx, sy = {F(1): F(1)}, {}
    for x, d in corners:
        ax, ay = {}, {}
        for k, c in sx.items():
            put(ax, k, c * x)
            put(ay, k * d, c)
        for k, c in sy.items():
            put(ax, k * d, -c)
            put(ay, k, c * x)
        sx, sy = ax, ay
    return sign(sy)


def _mul(pair, low, high):
    products = [a * b for a in pair for b in (low, high)]
    return min(products), max(products)


def _atan_series(value):
    """Lower sum for arctan on [-1/2,1/2], including negative arguments."""
    scale = 10**28
    # Round the argument and every term towards minus infinity.
    a = value.numerator * scale // value.denominator
    power, den = a, 1
    total = 0
    # Stop after a nonpositive term, whichever sign the argument has.
    for i in range(40 if a >= 0 else 41):
        total += power // (den * (2 * i + 1))
        power *= -a * a
        den *= scale * scale
    return F(total, scale)


# Machin's identity, with both terms rounded down.
_PI_LOW = 16 * _atan_series(F(1, 5)) + 4 * _atan_series(F(-1, 239))


def _atan_lower(t):
    if t > 2:
        return _PI_LOW / 2 + _atan_series(-1 / t)
    if t > F(1, 2):
        return _PI_LOW / 4 + _atan_series((t - 1) / (t + 1))
    return max(0, _atan_series(t))


def _angle(corners, interior):
    """Compare the sum to pi or 2pi. Also bound a positive angle deficit.

    Use enclosing integer intervals for the scaled product of complex
    directions. Arbitrarily close comparisons fall back to square classes.
    Only signs up to the first crossing of the target are needed.
    """
    re, im = (1, 1), (0, 0)
    norm_sq = 1
    past_pi = False
    scale = 1 << 80
    for i, (x, d) in enumerate(corners):
        if d <= 0:
            raise ValueError("Degenerate angle.")
        x *= scale
        d *= scale * scale
        root = isqrt(d)
        high = root + (root * root != d)
        a, b = _mul(re, x, x), _mul(im, root, high)
        c, e = _mul(im, x, x), _mul(re, root, high)
        re, im = (a[0] - b[1], a[1] - b[0]), (c[0] + e[0], c[1] + e[1])
        norm_sq *= x * x + d
        sg = 1 if im[0] > 0 else -1 if im[1] < 0 else _exact_imaginary(corners[: i + 1])
        last = i == len(corners) - 1
        if not past_pi and sg <= 0:
            if not interior:
                return ("equal" if not sg and last else "greater"), 0
            past_pi = True
        elif past_pi and sg >= 0:
            return ("equal" if not sg and last else "greater"), 0
    if not interior:
        return "less", 0
    # Bound the half-angle tangent of 2pi-theta (or pi-theta below pi).
    length = isqrt(norm_sq) + 1
    if not past_pi:
        half = F(max(0, im[0]), length - re[0])
        return "less", _PI_LOW + 2 * _atan_lower(half)
    if sg == 0:
        return "less", _PI_LOW
    half = F(max(0, -im[1]), length + re[1])
    return "less", 2 * _atan_lower(half)


def classify(corners, interior):
    """Compare rational pairs (dot product, squared cross-product norm)."""
    normalized = []
    for x, d in corners:
        x, d = q(x), q(d)
        scale = lcm(x.denominator, d.denominator)
        normalized.append((int(x * scale), int(d * scale * scale)))
    return _angle(normalized, interior)[0]


def _root_floor(x, scale):
    return isqrt((x.numerator * scale * scale) // x.denominator)


def _area_bounds(base, roots, scale):
    lower = base + F(sum(_root_floor(x, scale) for x in roots), scale)
    return lower, lower + F(len(roots), scale)


def _at_most(base, roots, budget):
    if not roots:
        return base <= budget
    # A sum of positive irrational square roots cannot be rational.
    scale = 1 << 64
    while True:
        low, high = _area_bounds(base, roots, scale)
        if low >= budget:
            return False
        if high <= budget:
            return True
        scale *= scale


def _disjoint(candidates, points, unit):
    """Greedily pack certified balls. All radii use the same denominator."""
    kept = []
    for value, i, r in sorted(candidates, key=lambda t: (-t[0], t[1])):
        if value and all(
            norm2(sub(points[i], points[j])) * unit**2 >= (r + t) ** 2
            for _, j, t in kept
        ):
            kept.append((value, i, r))
    return kept


def compute(vertices, faces, epsilon, cut_copies=False, *, cuts=(), budget=None):
    """Return EXACT, STRICT_GAP or UNKNOWN, optionally deciding A* <= budget.

    A returned NO is a strict lower bound above budget. YES requires a
    direct convex development. Distances are Euclidean in the supplied units.
    """
    coords = [tuple(map(q, p)) for p in vertices]
    eps = q(epsilon)
    if eps <= 0 or not coords or not faces or any(len(p) != 3 for p in coords):
        raise ValueError("Expected a polyhedral disk and positive epsilon.")
    if not cut_copies and len(set(coords)) != len(coords):
        raise ValueError("Set cut_copies for pre-split vertices.")
    # The factor two makes shared-edge midpoints integer grid points too.
    scale = 2 * lcm(*(x.denominator for p in coords for x in p))
    points = [tuple(int(x * scale) for x in p) for p in coords]
    sources, corner, bv, rim, internal, rim_count = disk_topology(points, faces, cuts)
    angles = [[] for _ in sources]
    groups = defaultdict(list)
    base = F(0)
    roots = []
    triangles = []
    for fi, face in enumerate(faces):
        for j, v in enumerate(face):
            u, w = (
                sub(points[face[k]], points[v]) for k in (j - 1, (j + 1) % len(face))
            )
            pair = (dot(u, w), norm2(_cross3(u, w)))
            angles[corner[v, fi]].append(pair)
            groups[points[v]].append(pair)
        normal = (0, 0, 0)
        members = frozenset(face)
        for j in range(1, len(face) - 1):
            a, b, c = points[face[0]], points[face[j]], points[face[j + 1]]
            triangles.append((members, (a, b, c)))
            normal = tuple(x + y for x, y in zip(normal, _cross3(sub(b, a), sub(c, a))))
        rad = F(norm2(normal), 4 * scale**4)
        exact = rr(rad)
        if exact is None:
            roots.append(rad)
        else:
            base += exact
    area = " + ".join(([str(base)] if base else []) + list(map(root_text, roots)))
    low, high = _area_bounds(base, roots, 10**22)
    states = [_angle(a, i not in bv) for i, a in enumerate(angles)]
    bad = [
        i
        for i, (z, _) in enumerate(states)
        if z == "greater" or (i not in bv and z != "equal")
    ]
    out = dict(
        status="EXACT" if not bad else "UNKNOWN",
        surface_area=area,
        surface_area_interval=[str(low), str(high)],
        defect_vertices=bad,
        optimum=None if bad else area,
        disk_vertices=len(sources),
        boundary_edges=rim_count,
        interior_edges=len(internal),
    )
    extra = F(0)
    if bad:
        boundary = DistanceIndex([((), (points[i], points[j])) for i, j in rim])
        near = []
        for i, j in internal:
            mid = tuple((a + b) // 2 for a, b in zip(points[i], points[j]))
            if boundary.distance2(mid) <= eps**2 * scale**2:
                near.append([i, j])
        forced = (not cut_copies and not cuts) or any(
            i not in bv or _angle(groups[points[sources[i]]], True)[0] == "less"
            for i in bad
        )
        if not near and forced:
            out["status"] = "STRICT_GAP"
        out["failed_midpoint_checks"] = near
        surface = DistanceIndex(triangles)
        balls = []
        witnesses = []
        unit = 1 << 64
        for i in bad:
            if i in bv or states[i][0] != "less":
                continue
            v = sources[i]
            p = points[v]
            d = F(boundary.distance2(p), scale**2)
            if d <= eps**2:
                continue
            other = surface.distance2(p, exclude=v)
            if other == 0:
                continue
            radius = "(" + root_text(d) + " - " + str(eps) + ")"
            r = _root_floor(d, unit * scale) - ceil(eps * unit * scale)
            if other is not None:
                distance = F(other, scale**2)
                radius = "min(" + radius + ", " + root_text(distance) + ")"
                r = min(r, _root_floor(distance, unit * scale))
            r = max(0, r)
            gain = states[i][1] * F(r * r, 2 * (unit * scale) ** 2)
            # Round each gain down before summation to bound denominator growth.
            gain = F(int(gain * 10**24), 10**24)
            balls.append((gain, v, r))
            theta = " + ".join(
                "pi/2" if not x else "atan2(" + root_text(d2) + ", " + str(x) + ")"
                for x, d2 in angles[i]
            )
            witnesses.append(
                dict(
                    vertex=v,
                    radius=radius,
                    added_area_at_least="(pi - (" + theta + ")/2) * " + radius + "^2",
                    radius_lower=str(F(r, unit * scale)),
                    gain_lower=str(gain),
                )
            )
        if witnesses:
            out["status"] = "STRICT_GAP"
        selected = _disjoint(balls, points, unit)
        extra = sum((g for g, _, _ in selected), F(0))
        out.update(
            positive_curvature_bounds=witnesses,
            disjoint_vertices=[v for _, v, _ in selected],
            disjoint_added_area_at_least=str(extra),
        )
        m = box_min_side_sq(points, faces)
        if m is not None and 100 * eps**2 * scale**2 <= m:
            box = F(m, 20 * scale**2)
            extra = max(extra, box)
            out.update(
                status="STRICT_GAP",
                box_added_area_at_least=str(box),
                box_total_area_at_least=str(base + box)
                if not roots
                else area + " + " + str(box),
            )
    out["added_area_lower"] = str(extra)
    out["total_area_lower"] = str(low + extra)
    if budget is not None:
        b = q(budget)
        out["budget"] = str(b)
        if not _at_most(base + extra, roots, b) or (
            out["status"] == "STRICT_GAP" and not roots and b == base
        ):
            out["decision"] = "NO"
        else:
            out["decision"] = "YES" if not bad else "UNKNOWN"
    return out


def pyramid(n):
    """Generate a closed convex pyramid with optimum of degree 2**n.

    The base has n vertices. Every lateral area has its own prime witness.
    The returned mesh contains two copies of every cut-chain vertex except
    the endpoints. No numerical polyhedral unfolding is needed.
    """
    if n < 3:
        raise ValueError("n must be at least 3")
    primes = []
    p = 5
    while len(primes) < n:
        if all(p % i for i in range(2, isqrt(p) + 1)):
            primes.append(p)
        p += 4
    M = 1
    for p in primes:
        M *= p * p
    L = 10**6 * (n + 1) ** 10 * M
    shift = [[0, 0] for _ in range(n)]
    for k, p in enumerate(primes):
        t = next(t for t in range(1, p) if (1 + t * t) % p == 0)
        if (1 + t * t) % (p * p) == 0:
            t += p
        f = M // (p * p)
        factor = f * pow(f, -1, p * p)
        for j in range(n):
            u = (j - k) % n
            a, b = (0, 0) if u == 0 else (1, t) if u == 1 else (2 + u % 2, 0)
            shift[j][0] = (shift[j][0] + a * factor) % M
            shift[j][1] = (shift[j][1] + b * factor) % M
    m = n - 1
    base = [
        [(2 * m * m - j * j) * L + a, 2 * m * j * L + b, 0]
        for j, (a, b) in enumerate(shift)
    ]
    rad = []
    for a, b in edges(base):
        x, y, _ = a
        u, v, _ = b
        rad.append((x - u) ** 2 + (y - v) ** 2 + (x * v - y * u) ** 2)
    for k, p in enumerate(primes):
        assert rad[k] % p == 0 and rad[k] % (p * p) != 0
        assert all(x % p for j, x in enumerate(rad) if j != k)
    # Indices 0,1 are the apex and B_0. Chain B_1,...,B_m is duplicated.
    vertices = [[0, 0, 1]] + base + base[1:]
    faces = [[0, 1 + j, 2 + j] for j in range(m)] + [
        [0, 2 * n - 1, 1],
        [1] + list(range(n + 1, 2 * n)),
    ]
    return dict(vertices=vertices, faces=faces, epsilon="1/10", cut_copies=True)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument(
        "mesh",
        type=argparse.FileType("r", encoding="utf-8"),
        nargs="?",
        help="JSON disk or - for stdin",
    )
    source.add_argument(
        "--pyramid", type=int, metavar="N", help="Generate an example JSON mesh"
    )
    parser.add_argument("--budget", help="Rational area bound, e.g. 6 or 601/100")
    args = parser.parse_args(argv)
    try:
        if args.pyramid is not None:
            if args.budget is not None:
                parser.error("Pass the generated mesh to the solver to check a budget.")
            result = pyramid(args.pyramid)
        else:
            with args.mesh as stream:
                params = json.load(stream)
            if args.budget is not None:
                params["budget"] = args.budget
            result = compute(**params)
    except (ValueError, TypeError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
