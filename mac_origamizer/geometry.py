from __future__ import annotations

from dataclasses import dataclass
from math import acos, atan2, cos, isclose, pi, sin, sqrt
from typing import Iterable, Sequence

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
        if n < EPS:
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
        if n < EPS:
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
    if d < EPS:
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
    """Signed-ish dihedral cue around a shared edge.

    This is not a physically complete mountain/valley classifier. It gives a stable
    convention useful for visualizing adjacent-face fold assignment.
    """
    n1 = face_normal(vertices, f1)
    n2 = face_normal(vertices, f2)
    e = (vertices[edge[1]] - vertices[edge[0]]).normalized()
    angle = atan2(e.dot(n1.cross(n2)), clamp(n1.dot(n2), -1, 1))
    return angle


def almost_same(a: Vec2, b: Vec2, tol: float = 1e-6) -> bool:
    return dist2(a, b) <= tol
