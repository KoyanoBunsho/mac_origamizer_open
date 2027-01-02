from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass, field
from fractions import Fraction
from math import isfinite
from pathlib import Path
from struct import iter_unpack, unpack_from

from .geometry import Vec3, intersect_mesh_faces, polygon_area_2d, project_triangle

Edge = tuple[int, int]
Triangle = tuple[int, int, int]


def sides(face):
    return zip(face, face[1:] + face[:1])


def paper_boundary(panels):
    """Follow the single oriented rim of consistently wound paper panels."""
    directed = {}
    for f in panels:
        for a, b in sides(f):
            if (b, a) in directed:
                del directed[b, a]
            else:
                directed[a, b] = True
    outgoing = dict(directed.keys())
    if not outgoing or len(outgoing) != len(directed):
        raise ValueError("paper boundary touches itself")
    first = next(iter(outgoing))
    loop = []
    i = first
    while i in outgoing:
        loop.append(i)
        i = outgoing.pop(i)
    if i != first or outgoing:
        raise ValueError("a single-sheet layout needs one connected boundary")
    return loop


@dataclass
class Mesh:
    vertices: list[Vec3]
    faces: list[Triangle]
    warnings: list[str] = field(default_factory=list)

    def validate(self) -> None:
        if not self.vertices or not self.faces:
            raise ValueError("mesh has no vertices or triangular faces")
        if any(not all(map(isfinite, (v.x, v.y, v.z))) for v in self.vertices):
            raise ValueError("mesh has non-finite coordinates")
        seen = set()
        for i, face in enumerate(self.faces):
            if len(face) != 3 or any(j < 0 or j >= len(self.vertices) for j in face):
                raise ValueError(f"invalid vertex index in face {i}: {face}")
            a, b, c = (self.vertices[j] for j in face)
            ab, ac = b - a, c - a
            if ab.cross(ac).norm() <= 1e-14 * ab.norm() * ac.norm():
                raise ValueError(f"zero-area or degenerate face {i}")
            key = tuple(sorted(face))
            if key in seen:
                raise ValueError(f"duplicate face {i}: {face}")
            seen.add(key)

    def edges(self) -> set[Edge]:
        return set(self.edge_to_faces())

    def edge_to_faces(self) -> dict[Edge, list[int]]:
        result = defaultdict(list)
        for i, f in enumerate(self.faces):
            for u, v in sides(f):
                result[min(u, v), max(u, v)].append(i)
        return dict(result)

    def check_intersections(self) -> None:
        triangles = [[self.vertices[i] for i in f] for f in self.faces]
        boxes = []
        for i, tri in enumerate(triangles):
            xs, ys, zs = zip(*[(p.x, p.y, p.z) for p in tri])
            boxes.append((min(xs), max(xs), min(ys), max(ys), min(zs), max(zs), i))
        active = []
        for box in sorted(boxes):
            x, _, y, yy, z, zz, i = box
            active = [q for q in active if q[1] >= x]
            for _, _, by, byy, bz, bzz, j in active:
                if yy < by or byy < y or zz < bz or bzz < z:
                    continue
                a, b = triangles[i], triangles[j]
                if intersect_mesh_faces(a, b, set(a).intersection(b)):
                    raise ValueError(f"self-intersection between faces {j} and {i}")
            active.append(box)

    def ensure_consistent_normals(self) -> "Mesh":
        self.validate()
        adj = defaultdict(list)
        boundary = set()
        boundary_neighbors = defaultdict(set)
        incident = defaultdict(set)
        for (u, v), fs in self.edge_to_faces().items():
            incident[u].update(fs)
            incident[v].update(fs)
            if len(fs) == 1:
                boundary.add(fs[0])
                boundary_neighbors[u].add(v)
                boundary_neighbors[v].add(u)
            elif len(fs) == 2:
                i, j = fs
                adj[i].append((j, (u, v)))
                adj[j].append((i, (u, v)))
            else:
                raise ValueError(f"non-manifold edge {(u, v)} has {len(fs)} faces")
        # The faces around each vertex must form one fan.
        for v, fs in incident.items():
            seen = set()
            stack = [next(iter(fs))]
            while stack:
                i = stack.pop()
                if i not in seen:
                    seen.add(i)
                    stack.extend(j for j, edge in adj[i] if v in edge)
            if seen != fs:
                raise ValueError(f"non-manifold vertex {v} has disconnected face fans")

        faces = list(self.faces)
        visited = set()
        warnings = self.warnings.copy()
        for seed in range(len(faces)):
            if seed in visited:
                continue
            visited.add(seed)
            stack = [seed]
            component = []
            while stack:
                i = stack.pop()
                component.append(i)
                for j, (u, v) in adj[i]:
                    flip = ((u, v) in sides(faces[i])) == ((u, v) in sides(faces[j]))
                    if j in visited:
                        if flip:
                            raise ValueError(
                                f"inconsistent orientation around edge {(u, v)}"
                            )
                        continue
                    if flip:
                        a, b, c = faces[j]
                        faces[j] = (a, c, b)
                    visited.add(j)
                    stack.append(j)
            if boundary.isdisjoint(component):
                origin = self.vertices[faces[seed][0]]
                volume6 = 0.0
                for i in component:
                    a, b, c = (self.vertices[v] - origin for v in faces[i])
                    volume6 += a.dot(b.cross(c))
                if volume6 < 0:
                    for i in component:
                        a, b, c = faces[i]
                        faces[i] = (a, c, b)
        unseen = set(boundary_neighbors)
        loops = 0
        while unseen:
            loops += 1
            stack = [unseen.pop()]
            while stack:
                new = boundary_neighbors[stack.pop()] & unseen
                unseen.difference_update(new)
                stack.extend(new)
        if loops:
            warnings.append(f"Open surface: {loops} boundary loop(s).")
        changes = sum(old != new for old, new in zip(self.faces, faces))
        if changes:
            warnings.append(f"Reoriented {changes} face(s).")
        return Mesh(self.vertices, faces, list(dict.fromkeys(warnings)))


def triangulate(face: list[int], vertices: list[Vec3] | None = None) -> list[Triangle]:
    if len(face) < 3:
        raise ValueError("face needs at least three vertices")
    fan = [(face[0], face[j], face[j + 1]) for j in range(1, len(face) - 1)]
    if len(face) == 3 or vertices is None:
        return fan
    pts = [vertices[i] for i in face]
    local = [p - pts[0] for p in pts]
    n = sum((p.cross(q) for p, q in sides(local)), Vec3(0, 0, 0)).normalized()
    if max(abs(n.dot(p)) for p in local) > 1e-8 * max(p.norm() for p in local):
        raise ValueError("nonplanar OBJ polygon; triangulate it before import")
    coords = project_triangle(local, n)
    sign = 1 if polygon_area_2d(coords) > 0 else -1

    def turn(i, j, k):
        return sign * (coords[j] - coords[i]).cross(coords[k] - coords[i])

    order = list(range(len(face)))
    if all(turn(i - 1, i, (i + 1) % len(face)) > 0 for i in order):
        return fan
    result = []
    while len(order) > 3:
        for pos, j in enumerate(order):
            i, k = order[pos - 1], order[(pos + 1) % len(order)]
            if turn(i, j, k) <= 0:
                continue
            if any(
                min(turn(i, j, m), turn(j, k, m), turn(k, i, m)) >= 0
                for m in order
                if m not in (i, j, k)
            ):
                continue
            result.append((face[i], face[j], face[k]))
            order.pop(pos)
            break
        else:
            raise ValueError(
                "cannot triangulate degenerate or self-intersecting OBJ polygon"
            )
    result.append(tuple(face[i] for i in order))
    return result


def _prepare(vertices, faces):
    unique = {}
    remap = []
    for p in vertices:
        remap.append(unique.setdefault(p, len(unique)))
    warnings = []
    if len(unique) < len(vertices):
        warnings.append(f"Merged {len(vertices) - len(unique)} duplicate vertices.")
    mesh = Mesh(list(unique), [tuple(remap[v] for v in f) for f in faces], warnings)
    mesh = mesh.ensure_consistent_normals()
    mesh.check_intersections()
    return mesh


def read_obj(path: str | Path, *, exact=False) -> Mesh:
    """Preserve the original decimal coordinates for rational certificates."""
    vertices, polygons = [], []
    coordinate = Fraction if exact else float
    for number, raw in enumerate(
        Path(path).read_text(encoding="utf-8-sig").splitlines(), 1
    ):
        parts = raw.partition("#")[0].split()
        if not parts:
            continue
        try:
            if parts[0] == "v":
                vertices.append(Vec3(*map(coordinate, parts[1:4])))
            elif parts[0] == "f":
                ids = [int(t.split("/")[0]) for t in parts[1:]]
                ids = [i - 1 if i >= 0 else len(vertices) + i for i in ids]
                polygons.append((number, ids))
        except (ValueError, TypeError, ZeroDivisionError) as exc:
            raise ValueError(f"OBJ line {number}: {exc}") from exc
    faces = []
    for number, ids in polygons:
        if any(not 0 <= i < len(vertices) for i in ids):
            raise ValueError(f"OBJ line {number}: vertex index out of range")
        try:
            faces.extend(triangulate(ids, vertices))
        except ValueError as exc:
            raise ValueError(f"OBJ line {number}: {exc}") from exc
    return _prepare(vertices, faces)


def read_stl(path: str | Path) -> Mesh:
    data = Path(path).read_bytes()
    vertices = []
    if len(data) >= 84 and len(data) == 84 + 50 * unpack_from("<I", data, 80)[0]:
        for record in iter_unpack("<12fH", data[84:]):
            vertices.extend(Vec3(*record[i : i + 3]) for i in (3, 6, 9))
    else:
        try:
            lines = data.decode("utf-8-sig").splitlines()
        except UnicodeDecodeError as exc:
            raise ValueError("invalid or truncated binary STL") from exc
        facet = None
        for line in lines:
            parts = line.lower().split()
            if not parts:
                continue
            if parts[0] == "facet":
                if facet is not None:
                    raise ValueError("unterminated STL facet")
                facet = []
            elif parts[0] == "vertex":
                if facet is None or len(parts) != 4:
                    raise ValueError("invalid STL vertex")
                facet.append(Vec3(*map(float, parts[1:])))
            elif parts[0] == "endfacet":
                if facet is None or len(facet) != 3:
                    raise ValueError("STL facet must contain three vertices")
                vertices.extend(facet)
                facet = None
        if facet is not None:
            raise ValueError("unterminated STL facet")
    faces = [(i, i + 1, i + 2) for i in range(0, len(vertices), 3)]
    return _prepare(vertices, faces)


def read_mesh(path: str | Path) -> Mesh:
    ext = Path(path).suffix.lower()
    if ext == ".obj":
        return read_obj(path)
    if ext == ".stl":
        return read_stl(path)
    raise ValueError(f"Unsupported mesh format: {ext}. Use .obj or .stl")
