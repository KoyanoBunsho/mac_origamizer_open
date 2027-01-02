"""Exact subroutines motivated by Demaine & Tachi, SoCG 2017.

Standard Python 3.10+, no external packages. Inputs use ints, Fractions or
strings like "3/4". Coordinates are exact, including the acceptance tests.

convex_development: a global minimum-area certificate for the §2 problem
when the given disk has a convex isometric development. The returned net
is a static folded-state description using the supplied 3D targets.
It does not use the auxiliary walls of §§3-7.

minimum_brook: minimum number of gaps on a straight point-site stream
under a fixed, conservative Euclidean clearance test inspired by §6.
This is local optimization. It does not optimize paper area, bank sites,
rivers, circular arcs, or the final number of creases.
minimum_banks: exact coverage on a fixed convex polygon with a finite
set of admissible extra centers. Polynomial time at logarithmic slab width.
This addresses the Euclidean site-vertex coverage condition alone.
Paper: https://erikdemaine.org/papers/Origamizer_SoCG2017/paper.pdf
"""

from collections import defaultdict, deque
from fractions import Fraction as F
from itertools import combinations
from math import isqrt

from .mesh import paper_boundary, sides as edges


def q(x):
    if isinstance(x, float):
        raise TypeError("Use an integer, Fraction or decimal string.")
    return F(x)


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def norm2(v):
    return dot(v, v)


def rational_root(s):
    r = F(isqrt(s.numerator), isqrt(s.denominator))
    if r * r != s:
        raise NotImplementedError(
            "This exact rational implementation needs a rational square root."
        )
    return r


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def _cross3(a, b):
    x, y, z = a
    u, v, w = b
    return y * w - z * v, z * u - x * w, x * v - y * u


def trivalent_obstructions(vertices, triangles, cuts=()):
    """Return (center, neighbors, determinant) for uncut nonplanar 3-fans.

    Zero-based indices, rational coordinates. Each such fan fixes all six
    distances of four points. A nonzero determinant rules out a direct
    development with these seams, even when some lengths are irrational.
    """
    v = [tuple(map(q, p)) for p in vertices]
    opened = {i for edge in cuts for i in edge}
    links = defaultdict(list)
    for a, b, c in triangles:
        for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
            if i not in opened:
                links[i].append(tuple(sorted((j, k))))
    result = []
    for i, pairs in links.items():
        if len(pairs) != 3:
            continue
        ns = tuple(sorted({j for pair in pairs for j in pair}))
        if len(ns) != 3 or sorted(pairs) != list(combinations(ns, 2)):
            continue
        u, w, z = (sub(v[j], v[i]) for j in ns)
        det = dot(_cross3(u, w), z)
        if det:
            result.append((i, ns, det))
    return sorted(result)


def _check_facet(points):
    a, b, c = points[:3]
    normal = _cross3(sub(b, a), sub(c, a))
    if not any(normal):
        raise ValueError("Degenerate facet.")
    if len(points) == 3:
        return
    if any(dot(normal, sub(p, a)) for p in points[3:]):
        raise ValueError("Expected a planar facet.")
    for u, v in edges(points):
        inward = _cross3(normal, sub(v, u))
        if any(dot(inward, sub(p, u)) <= 0 for p in points if p != u and p != v):
            raise ValueError("Expected a strictly convex facet in boundary order.")


def hull(points):
    ps = sorted(set(points))

    def half(order):
        out = []
        for p in order:
            while len(out) >= 2 and cross(sub(out[-1], out[-2]), sub(p, out[-2])) <= 0:
                out.pop()
            out.append(p)
        return out[:-1]

    return half(ps) + half(reversed(ps))


def overlap(a, b):
    # Separating axes of two convex triangles. A common boundary is allowed.
    for triangle in (a, b):
        for x, y in edges(triangle):
            e = sub(y, x)
            va = [cross(e, p) for p in a]
            vb = [cross(e, p) for p in b]
            if max(va) <= min(vb) or max(vb) <= min(va):
                return False
    return True


def convex_development(vertices, faces):
    """Return an optimal net or None if the direct certificate fails.

    Precondition: an embedded polyhedral disk, strictly convex planar faces
    with consistent orientations, zero-based indices. Each input vertex is
    used. Requires a rational-length triangulation edge and rational triangle
    areas in the internal fan triangulation. Unsupported square roots raise
    NotImplementedError. A None result never rules out other foldings.
    Copies of a cut vertex must have distinct indices.

    'xy' gives the unfolded position of each original vertex, 'outline'
    the convex paper, and 'hinges' original internal edges with nonzero
    bending. Original 3D faces specify the final orientation of each panel.
    O(t^2) arithmetic operations for t triangles after fan triangulation.
    """
    v = [tuple(map(q, p)) for p in vertices]
    if not faces or any(len(p) != 3 for p in v):
        raise ValueError("Expected a nonempty 3D disk.")
    tris, original_edges = [], set()
    for face in faces:
        if (
            len(face) < 3
            or len(set(face)) != len(face)
            or not all(0 <= i < len(v) for i in face)
        ):
            raise ValueError("Invalid face.")
        _check_facet([v[i] for i in face])
        original_edges.update(edges(face))
        tris.extend((face[0], face[k], face[k + 1]) for k in range(1, len(face) - 1))
    third = {}
    for a, b, c in tris:
        for i, j, k in [(a, b, c), (b, c, a), (c, a, b)]:
            if (i, j) in third:
                raise ValueError("Inconsistent face orientations or nonmanifold edge.")
            third[i, j] = k
    rim = paper_boundary(tris)
    if 2 * len(v) - len(tris) - len(rim) != 2:
        raise ValueError("Expected a triangulated disk with Euler characteristic one.")
    if trivalent_obstructions(v, tris):
        return None
    for a, b in third:
        try:
            length = rational_root(norm2(sub(v[b], v[a])))
            break
        except NotImplementedError:
            continue
    else:
        raise NotImplementedError("No rational-length edge for the initial placement.")
    xy = {a: (F(0), F(0)), b: (length, F(0))}
    # The seed may be an interior edge. Enter both incident triangles,
    # even if removing that dual edge would disconnect the traversal.
    queue, used = deque([(a, b), (b, a)]), set()
    while queue:
        i, j = queue.popleft()
        if (i, j) in used or (i, j) not in third:
            continue
        k = third[i, j]
        used.update([(i, j), (j, k), (k, i)])
        e, f = sub(v[j], v[i]), sub(v[k], v[i])
        den, proj = norm2(e), dot(e, f)
        twice = rational_root(den * norm2(f) - proj * proj)
        if twice == 0 or den == 0:
            raise ValueError("Degenerate triangle.")
        x, y = sub(xy[j], xy[i])
        p = (
            xy[i][0] + (proj * x - twice * y) / den,
            xy[i][1] + (proj * y + twice * x) / den,
        )
        if k in xy and xy[k] != p:
            return None
        xy[k] = p
        queue.extend([(k, j), (i, k)])
    if len(used) != len(third) or len(xy) != len(v):
        raise ValueError("The input must be a connected disk without unused vertices.")
    if len(set(xy.values())) != len(v):
        return None
    flat = [[xy[i] for i in tri] for tri in tris]
    for j, tri in enumerate(flat):
        if any(overlap(flat[i], tri) for i in range(j)):
            return None
    outline = hull(xy.values())
    area = sum(cross(u, w) for u, w in edges(outline)) / 2
    painted = sum(cross(sub(y, x), sub(z, x)) for x, y, z in flat) / 2
    if area != painted:
        return None
    hinges = []
    for i, j in sorted(original_edges):
        if i >= j or (j, i) not in original_edges:
            continue
        k, other = third[i, j], third[j, i]
        if norm2(sub(v[k], v[other])) != norm2(sub(xy[k], xy[other])):
            hinges.append((i, j))
    return dict(
        area=area, xy=[xy[i] for i in range(len(v))], outline=outline, hinges=hinges
    )


def segment_distance2(p, a, b):
    d, f = sub(b, a), sub(p, a)
    if norm2(d) == 0:
        return norm2(f)
    t = min(F(1), max(F(0), dot(f, d) / norm2(d)))
    return norm2((f[0] - t * d[0], f[1] - t * d[1]))


def _point(p):
    x, y = p
    return q(x), q(y)


def brook_predicate(tan_half, epsilon_prime, obstacles=()):
    """Each obstacle is a closed line segment ((x1,y1),(x2,y2)).
    Encode point obstacles with equal endpoints. Tangency is permitted.
    """
    t, eps = q(tan_half), q(epsilon_prime)
    if t <= 0 or eps <= 0:
        raise ValueError("Need positive tan(angle/2) and epsilon prime.")
    obs = [(_point(a), _point(b)) for a, b in obstacles]

    def safe(a, b):
        a, b = q(a), q(b)
        if b <= a:
            return False
        h, m = (b - a) / 2, (a + b) / 2
        r2 = h * h * (1 + t * t)
        if 4 * r2 > eps * eps:
            return False
        return all(
            segment_distance2((m, s * h * t), u, v) >= r2
            for s in (-1, 1)
            for u, v in obs
        )

    return safe


def minimum_brook(candidates, tan_half, epsilon_prime, obstacles=()):
    """Choose a shortest subsequence retaining the endpoints, or return None.

    Candidates are sorted, admissible x coordinates along a straight brook
    with y=0. The angle alpha of the two symmetric triangles is fixed.
    tan_half = tan(alpha/2). The protected set is a union of two open
    Euclidean disks. No coupling to the choices on other streams.
    O(n*(m+1)) rational operations for n candidates and m obstacle segments.
    """
    x = list(map(q, candidates))
    if not x or any(a >= b for a, b in zip(x, x[1:])):
        raise ValueError("Supply increasing admissible coordinates.")
    safe = brook_predicate(tan_half, epsilon_prime, obstacles)
    out = [x[0]]
    i = 0
    while i < len(x) - 1:
        j = i
        while j + 1 < len(x) and safe(x[i], x[j + 1]):
            j += 1
        if j == i:
            return None
        out.append(x[j])
        i = j
    return out


def continuous_brook(start, end, tan_half, epsilon_prime, obstacles=()):
    """Generate an optimal sequence lazily, with NO candidate grid.

    All of [start,end] on the x-axis must be available. Closed obstacles
    (segments or points) must be disjoint from it. Tangency to an open
    protective disk is allowed. For exact rational output this routine
    needs sqrt(1+tan_half**2) and all segment lengths to be rational.

    Let d be the gap length. The two disks have centers (a+d/2,+/-td/2)
    and radius k*d/2. The first contact is at an endpoint or an interior
    tangent point. Thus each step takes O(m+1) rational operations for m
    obstacles. The total is output-sensitive, not polynomial solely in the
    bit length of the original input.
    """
    a, b, t, eps = map(q, (start, end, tan_half, epsilon_prime))
    if not (a < b and t > 0 and eps > 0):
        raise ValueError("Check the interval and positive angle/size parameters.")
    k = rational_root(1 + t * t)
    ends, lines = [], []
    for u, v in obstacles:
        u, v = _point(u), _point(v)
        dx, dy = sub(v, u)
        if min(u[1], v[1]) <= 0 <= max(u[1], v[1]):
            if dy == 0:
                hits = max(u[0], v[0]) >= a and min(u[0], v[0]) <= b
            else:
                hits = a <= u[0] - u[1] * dx / dy <= b
            if hits:
                raise ValueError("Obstacle hits the brook axis inside the interval.")
        ends.append(u)
        if u != v:
            ends.append(v)
            length = rational_root(dx * dx + dy * dy)
            lines.append((u, dx, dy, length, -dy / length, dx / length))
    yield a
    while a < b:
        d = min(b - a, eps / k)
        for x, y in ends:
            z = x - a
            den = z + abs(y) * t
            if den > 0:
                d = min(d, (z * z + y * y) / den)
        for u, dx, dy, length, nx, ny in lines:
            dist = nx * (u[0] - a) + ny * u[1]
            if dist == 0:
                # On a supporting line through the start, first contact
                # with a disjoint segment can only be at an endpoint.
                continue
            if dist < 0:
                nx, ny, dist = -nx, -ny, -dist
            for slope in (-t, t):
                den = k + nx + ny * slope
                if den <= 0:
                    continue
                h = dist / den
                # Foot of the perpendicular has the same tangent coordinate
                # as the center. Test if it is on the bounded segment.
                along = (a + h - u[0]) * dx + (slope * h - u[1]) * dy
                if 0 <= along <= length * length:
                    d = min(d, 2 * h)
        if d <= 0:
            raise ArithmeticError("No progress.")
        a += d
        yield a


def _witnesses(poly, sites):
    """Vertices of every possible nearest-site Voronoi diagram clipped to
    the fixed convex polygon are among these points. Extraneous points
    inside the polygon do not affect the decision.
    """
    yield from poly
    # Perpendicular bisector of points a,b meets a polygon edge.
    for a, b in combinations(sites, 2):
        normal = sub(b, a)
        for u, v in edges(poly):
            side_u = norm2(sub(u, a)) - norm2(sub(u, b))
            direction = sub(v, u)
            den = 2 * dot(direction, normal)
            if den:
                t = -side_u / den
                if 0 < t < 1:
                    yield (u[0] + t * direction[0], u[1] + t * direction[1])
    # Intersection of two nonparallel bisectors through a shared site.
    for a, b, c in combinations(sites, 3):
        u, v = sub(b, a), sub(c, a)
        d = 2 * cross(u, v)
        if d:
            bu, bv = norm2(b) - norm2(a), norm2(c) - norm2(a)
            p = ((bu * v[1] - bv * u[1]) / d, (u[0] * bv - v[0] * bu) / d)
            if all(cross(sub(y, x), sub(p, x)) >= 0 for x, y in edges(poly)):
                yield p


def _slab_width(ordered, axis, diameter):
    lo = 0
    width = 0
    for hi, (_, p) in enumerate(ordered):
        while p[axis] - ordered[lo][1][axis] > diameter:
            lo += 1
        width = max(width, hi - lo + 1)
    return width


def minimum_banks(polygon, fixed, candidates, radius):
    """Minimum additional point sites covering a FIXED convex polygon.

    Inputs: polygon vertices in boundary order, mandatory site vertices,
    admissible candidate centers (no pairwise exclusion), and radius > 0.
    Coverage means Euclidean distance <= radius to at least one vertex.
    Returns original 0-based candidate indices, or None if impossible.
    Only the point-coverage condition of §6 is imposed, NOT other Voronoi
    or folding constraints. The two sets of centers need not be disjoint.

    With N total sites and b sides, O((b+N)^4) rational precomputation
    suffices. Width w is the maximum number of candidate centers in any
    CLOSED slab of width 2r, using the better of the two coordinate axes.
    DP time is 2^w times a polynomial. Duplicate candidates use their
    first original index. Each candidate must already be admissible.
    """
    poly = list(map(_point, polygon))
    if len(poly) < 3 or len(set(poly)) != len(poly):
        raise ValueError("Expected a nondegenerate convex polygon.")
    if sum(cross(u, v) for u, v in edges(poly)) < 0:
        poly.reverse()
    if (
        not any(cross(a, b) for a, b in edges(poly))
        or sum(cross(u, v) for u, v in edges(poly)) <= 0
        or any(cross(sub(v, u), sub(p, u)) < 0 for u, v in edges(poly) for p in poly)
    ):
        raise ValueError("Expected a nondegenerate convex polygon in boundary order.")
    r = q(radius)
    if r <= 0:
        raise ValueError("The radius must be positive.")
    pre = set(map(_point, fixed))
    unique = {}
    for i, p in enumerate(map(_point, candidates)):
        if p not in pre:
            unique.setdefault(p, i)
    by_x = sorted(((i, p) for p, i in unique.items()), key=lambda item: item[1])
    by_y = sorted(by_x, key=lambda item: item[1][1])
    axis = int(_slab_width(by_y, 1, 2 * r) < _slab_width(by_x, 0, 2 * r))
    ordered = (by_x, by_y)[axis]
    cs = [p for _, p in ordered]
    rt = r * r
    buckets = [set() for _ in cs]
    for w in _witnesses(poly, sorted(pre.union(cs))):
        if any(norm2(sub(w, a)) <= rt for a in pre):
            continue
        mask = sum(1 << i for i, a in enumerate(cs) if norm2(sub(w, a)) <= rt)
        if not mask:
            return None
        buckets[mask.bit_length() - 1].add(mask)
    if not any(buckets):
        return []
    # Active bits encode choices in [x_i-2r,x_i]. Keep one cheapest
    # prefix, with its original choices for reconstruction, per state.
    dp = {0: (0, 0)}
    lo = 0
    for i, p in enumerate(cs):
        while p[axis] - cs[lo][axis] > 2 * r:
            lo += 1
        active = (1 << (i + 1)) - (1 << lo)
        nxt = {}
        for state, (cost, chosen) in dp.items():
            for extra in (0, 1 << i):
                s = (state | extra) & active
                if all(s & mask for mask in buckets[i]):
                    item = (cost + int(bool(extra)), chosen | extra)
                    if s not in nxt or item < nxt[s]:
                        nxt[s] = item
        if not nxt:
            return None
        dp = nxt
    _, chosen = min(dp.values())
    return sorted(idx for j, (idx, p) in enumerate(ordered) if chosen & (1 << j))
