from __future__ import annotations

from dataclasses import dataclass
from math import acos, atan2, cos, pi, sin, sqrt
from typing import Sequence

EPS = 1e-9


@dataclass(frozen=True)
class Vec2:
    x: float
    y: float

    def __add__(self, other: "Vec2") -> "Vec2":
        return Vec2(self.x + other.x, self.y + other.y)

    def __sub__(self, other: "Vec2") -> "Vec2":
        return Vec2(self.x - other.x, self.y - other.y)

    def __mul__(self, k: float) -> "Vec2":
        return Vec2(self.x * k, self.y * k)

    def dot(self, other: "Vec2") -> float:
        return self.x * other.x + self.y * other.y

    def cross(self, other: "Vec2") -> float:
        return self.x * other.y - self.y * other.x

    def norm(self) -> float:
        return sqrt(self.x * self.x + self.y * self.y)

    def normalized(self) -> "Vec2":
        n = self.norm()
        if n == 0:
            raise ValueError("Cannot normalize a zero-length 2D vector")
        return Vec2(self.x / n, self.y / n)

    def rotate(self, angle: float) -> "Vec2":
        c, s = cos(angle), sin(angle)
        return Vec2(c * self.x - s * self.y, s * self.x + c * self.y)


@dataclass(frozen=True)
class Vec3:
    x: float
    y: float
    z: float

    def __add__(self, other: "Vec3") -> "Vec3":
        return Vec3(self.x + other.x, self.y + other.y, self.z + other.z)

    def __sub__(self, other: "Vec3") -> "Vec3":
        return Vec3(self.x - other.x, self.y - other.y, self.z - other.z)

    def __mul__(self, k: float) -> "Vec3":
        return Vec3(self.x * k, self.y * k, self.z * k)

    def dot(self, other: "Vec3") -> float:
        return self.x * other.x + self.y * other.y + self.z * other.z

    def cross(self, other: "Vec3") -> "Vec3":
        return Vec3(
            self.y * other.z - self.z * other.y,
            self.z * other.x - self.x * other.z,
            self.x * other.y - self.y * other.x,
        )

    def norm(self) -> float:
        return sqrt(self.dot(self))

    def normalized(self) -> "Vec3":
        n = self.norm()
        if n == 0:
            raise ValueError("Cannot normalize a zero-length 3D vector")
        return self * (1.0 / n)


def dist3(a: Vec3, b: Vec3) -> float:
    return (a - b).norm()


def dist2(a: Vec2, b: Vec2) -> float:
    return (a - b).norm()


def clamp(x: float, lo: float, hi: float) -> float:
    return max(lo, min(hi, x))


def polygon_area_2d(points: Sequence[Vec2]) -> float:
    area = 0.0
    for i, p in enumerate(points):
        q = points[(i + 1) % len(points)]
        area += p.cross(q)
    return area * 0.5


def face_normal(vertices: Sequence[Vec3], face: Sequence[int]) -> Vec3:
    if len(face) < 3:
        raise ValueError("A face needs at least three vertices")
    a, b, c = (vertices[face[0]], vertices[face[1]], vertices[face[2]])
    n = (b - a).cross(c - a)
    return n.normalized()


def triangle_angles_by_lengths(
    ab: float, bc: float, ca: float
) -> tuple[float, float, float]:
    """Return angles at A, B, C for triangle side lengths AB, BC, CA."""
    if ab <= EPS or bc <= EPS or ca <= EPS:
        raise ValueError("Degenerate triangle edge length")
    a = acos(clamp((ab * ab + ca * ca - bc * bc) / (2 * ab * ca), -1, 1))
    b = acos(clamp((ab * ab + bc * bc - ca * ca) / (2 * ab * bc), -1, 1))
    c = pi - a - b
    return a, b, c


def place_third_point(a2: Vec2, b2: Vec2, ac: float, bc: float, side: float) -> Vec2:
    """Place C given A,B in 2D and distances AC,BC.

    side is +1 or -1 and chooses which side of directed AB the point lies on.
    """
    ab_vec = b2 - a2
    d = ab_vec.norm()
    if d == 0:
        raise ValueError("Cannot place a point from a zero-length base edge")
    x = (ac * ac - bc * bc + d * d) / (2 * d)
    h2 = ac * ac - x * x
    h = sqrt(max(0.0, h2))
    u = ab_vec * (1 / d)
    perp = Vec2(-u.y, u.x)
    return a2 + u * x + perp * (side * h)


def signed_dihedral(
    vertices: Sequence[Vec3],
    f1: Sequence[int],
    f2: Sequence[int],
    edge: tuple[int, int],
) -> float:
    """Exterior turn about the boundary direction of f1 (convex is positive)."""
    u, v = edge
    if f1[(f1.index(u) + 1) % 3] != v:
        u, v = v, u
    n1 = face_normal(vertices, f1)
    n2 = face_normal(vertices, f2)
    e = (vertices[v] - vertices[u]).normalized()
    angle = atan2(e.dot(n1.cross(n2)), clamp(n1.dot(n2), -1, 1))
    return angle


def almost_same(a: Vec2, b: Vec2, tol: float = 1e-6) -> bool:
    return dist2(a, b) <= tol


def triangles_overlap(a: Sequence[Vec2], b: Sequence[Vec2]) -> bool:
    """Separating-axis test for positive-area intersection, allowing contact."""
    for triangle in (a, b):
        for i, origin in enumerate(triangle):
            edge = triangle[i - 1] - origin
            pa = [edge.cross(p - origin) for p in a]
            pb = [edge.cross(p - origin) for p in b]
            # Compare to the thinner projected interval so small panels still count.
            tol = 1e-10 * min(max(pa) - min(pa), max(pb) - min(pb))
            if min(max(pa), max(pb)) - max(min(pa), min(pb)) <= tol:
                return False
    return True


def project_triangle(points: Sequence[Vec3], normal: Vec3) -> list[Vec2]:
    axis = max(range(3), key=lambda i: abs((normal.x, normal.y, normal.z)[i]))
    if axis == 0:
        return [Vec2(p.y, p.z) for p in points]
    if axis == 1:
        return [Vec2(p.z, p.x) for p in points]
    return [Vec2(p.x, p.y) for p in points]


def intersect_mesh_faces(
    a: Sequence[Vec3], b: Sequence[Vec3], shared: set[Vec3]
) -> bool:
    """Intersect plane slices; permit contact on the common mesh simplex."""
    na = (a[1] - a[0]).cross(a[2] - a[0]).normalized()
    nb = (b[1] - b[0]).cross(b[2] - b[0]).normalized()
    scale = min(max((p - t[i - 1]).norm() for i, p in enumerate(t)) for t in (a, b))
    tol = scale * 1e-10
    da = [nb.dot(p - b[0]) for p in a]
    db = [na.dot(p - a[0]) for p in b]
    if any(min(ds) > tol or max(ds) < -tol for ds in (da, db)):
        return False
    line = na.cross(nb)
    if line.norm() <= 1e-12:
        if max(map(abs, da)) > tol:
            return False
        return triangles_overlap(project_triangle(a, na), project_triangle(b, na))
    if len(shared) == 2:
        return False
    axis = line.normalized()

    def interval(triangle, ds):
        hits = [p for p, d in zip(triangle, ds) if abs(d) <= tol]
        for i, p in enumerate(triangle):
            j = i - 1
            if (ds[i] > tol and ds[j] < -tol) or (ds[i] < -tol and ds[j] > tol):
                hits.append(p + (triangle[j] - p) * (ds[i] / (ds[i] - ds[j])))
        coords = [axis.dot(p - a[0]) for p in hits]
        return min(coords), max(coords)

    low_a, high_a = interval(a, da)
    low_b, high_b = interval(b, db)
    lo, hi = max(low_a, low_b), min(high_a, high_b)
    if hi < lo - tol:
        return False
    return not any(
        max(abs(lo - axis.dot(p - a[0])), abs(hi - axis.dot(p - a[0]))) <= tol
        for p in shared
    )
