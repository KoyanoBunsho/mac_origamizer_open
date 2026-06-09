from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from struct import unpack

from .geometry import Vec3


@dataclass
class Mesh:
    vertices: list[Vec3]
    faces: list[tuple[int, int, int]]

    def validate(self) -> None:
        if not self.vertices:
            raise ValueError("mesh has no vertices")
        if not self.faces:
            raise ValueError("mesh has no triangular faces")
        n = len(self.vertices)
        for f in self.faces:
            if len(f) != 3 or any(i < 0 or i >= n for i in f):
                raise ValueError(f"invalid face: {f}")

    def edges(self) -> set[tuple[int, int]]:
        out: set[tuple[int, int]] = set()
        for a, b, c in self.faces:
            for u, v in ((a, b), (b, c), (c, a)):
                out.add(tuple(sorted((u, v))))
        return out

    def edge_to_faces(self) -> dict[tuple[int, int], list[int]]:
        e2f: dict[tuple[int, int], list[int]] = {}
        for fi, (a, b, c) in enumerate(self.faces):
            for u, v in ((a, b), (b, c), (c, a)):
                e2f.setdefault(tuple(sorted((u, v))), []).append(fi)
        return e2f

    def ensure_consistent_normals(self) -> "Mesh":
        # Lightweight orientation pass for manifold-ish meshes.
        e2f = self.edge_to_faces()
        neighbors: dict[int, list[tuple[int, tuple[int, int]]]] = {
            i: [] for i in range(len(self.faces))
        }
        for e, fs in e2f.items():
            if len(fs) == 2:
                a, b = fs
                neighbors[a].append((b, e))
                neighbors[b].append((a, e))

        faces = [list(f) for f in self.faces]
        seen = {0}
        stack = [0]

        def edge_dir(face: list[int], e: tuple[int, int]) -> tuple[int, int] | None:
            for i in range(3):
                u, v = face[i], face[(i + 1) % 3]
                if {u, v} == set(e):
                    return (u, v)
            return None

        while stack:
            cur = stack.pop()
            for nb, e in neighbors[cur]:
                if nb in seen:
                    continue
                d1 = edge_dir(faces[cur], e)
                d2 = edge_dir(faces[nb], e)
                if d1 and d2 and d1 == d2:
                    faces[nb][1], faces[nb][2] = faces[nb][2], faces[nb][1]
                seen.add(nb)
                stack.append(nb)

        return Mesh(self.vertices, [tuple(f) for f in faces])


def triangulate(face: list[int]) -> list[tuple[int, int, int]]:
    if len(face) < 3:
        return []
    if len(face) == 3:
        return [tuple(face)]  # type: ignore[return-value]
    return [(face[0], face[i], face[i + 1]) for i in range(1, len(face) - 1)]


def read_obj(path: str | Path) -> Mesh:
    vertices: list[Vec3] = []
    faces: list[tuple[int, int, int]] = []
    p = Path(path)
    for raw in p.read_text(encoding="utf-8", errors="ignore").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if parts[0] == "v" and len(parts) >= 4:
            vertices.append(Vec3(float(parts[1]), float(parts[2]), float(parts[3])))
        elif parts[0] == "f" and len(parts) >= 4:
            idxs = []
            for token in parts[1:]:
                i = int(token.split("/")[0])
                if i < 0:
                    i = len(vertices) + i + 1
                idxs.append(i - 1)
            faces.extend(triangulate(idxs))
    mesh = Mesh(vertices, faces).ensure_consistent_normals()
    mesh.validate()
    return mesh


def read_stl(path: str | Path) -> Mesh:
    data = Path(path).read_bytes()
    # Binary STL has 80 byte header + uint32 count + 50 bytes per triangle.
    if len(data) >= 84:
        tri_count = unpack("<I", data[80:84])[0]
        if 84 + 50 * tri_count == len(data):
            vertices: list[Vec3] = []
            faces: list[tuple[int, int, int]] = []
            off = 84
            for _ in range(tri_count):
                off += 12  # normal
                face = []
                for _ in range(3):
                    x, y, z = unpack("<fff", data[off : off + 12])
                    off += 12
                    vertices.append(Vec3(float(x), float(y), float(z)))
                    face.append(len(vertices) - 1)
                faces.append(tuple(face))  # type: ignore[arg-type]
                off += 2
            mesh = Mesh(vertices, faces).ensure_consistent_normals()
            mesh.validate()
            return mesh

    text = data.decode("utf-8", errors="ignore")
    vertices: list[Vec3] = []
    faces: list[tuple[int, int, int]] = []
    current: list[int] = []
    for raw in text.splitlines():
        parts = raw.strip().split()
        if len(parts) == 4 and parts[0].lower() == "vertex":
            vertices.append(Vec3(float(parts[1]), float(parts[2]), float(parts[3])))
            current.append(len(vertices) - 1)
            if len(current) == 3:
                faces.append(tuple(current))  # type: ignore[arg-type]
                current = []
    mesh = Mesh(vertices, faces).ensure_consistent_normals()
    mesh.validate()
    return mesh


def read_mesh(path: str | Path) -> Mesh:
    p = Path(path)
    ext = p.suffix.lower()
    if ext == ".obj":
        return read_obj(p)
    if ext == ".stl":
        return read_stl(p)
    raise ValueError(f"Unsupported mesh format: {ext}. Use .obj or .stl")
