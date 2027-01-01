from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from heapq import heappop, heappush
from math import degrees, floor, sqrt
from random import Random
from statistics import median
from typing import Iterable

from .geometry import Vec2, Vec3, dist3, signed_dihedral, triangles_overlap
from .mesh import Edge, Mesh


@dataclass
class Face2D:
    face_index: int
    vertex_ids: tuple[int, int, int]
    points: tuple[Vec2, Vec2, Vec2]

    def point_for_vertex(self, vid: int) -> Vec2:
        for i, v in enumerate(self.vertex_ids):
            if v == vid:
                return self.points[i]
        raise KeyError(vid)

    def centroid(self) -> Vec2:
        return Vec2(
            sum(p.x for p in self.points) / 3, sum(p.y for p in self.points) / 3
        )


@dataclass
class CreaseSegment:
    a: Vec2
    b: Vec2
    kind: str  # boundary, cut, mountain, valley, flat
    edge: tuple[int, int]
    angle: float | None = None  # FOLD degrees, negative for mountain
    face_ids: tuple[int, ...] = ()


@dataclass
class UnfoldedPattern:
    faces: list[Face2D]
    creases: list[CreaseSegment]
    warnings: list[str]
    unit: str = "unit"
    folded_vertices: dict[int, Vec3] | None = None  # keyed by face vertex ID
    surface_sources: list[int | None] | None = None
    paper_shape: str | None = None
    molecule_folds: bool = False
    tachi: bool = False
    crimp_crossings: list[int] | None = None

    def bounds(self) -> tuple[float, float, float, float]:
        pts = [p for f in self.faces for p in f.points]
        pts.extend(p for c in self.creases for p in (c.a, c.b))
        return (
            min(p.x for p in pts),
            min(p.y for p in pts),
            max(p.x for p in pts),
            max(p.y for p in pts),
        )


def _place_face(mesh, fi, u, v, a, b):
    face = mesh.faces[fi]
    w = next(i for i in face if i not in (u, v))
    base = (mesh.vertices[v] - mesh.vertices[u]).normalized()
    arm = mesh.vertices[w] - mesh.vertices[u]
    along = (b - a).normalized()
    side = 1 if face[(face.index(u) + 1) % 3] == v else -1
    perp = Vec2(-along.y, along.x) * side
    points = {u: a, v: b, w: a + along * arm.dot(base) + perp * base.cross(arm).norm()}
    return Face2D(fi, face, tuple(points[i] for i in face))


class _FaceIndex:
    """Uniform grid with a separate bucket for unusually large triangles."""

    def __init__(self, cell):
        self.cell = cell
        self.grid = defaultdict(list)
        self.large = []
        self.all = []

    def cells(self, points):
        xs = [floor(p.x / self.cell) for p in points]
        ys = [floor(p.y / self.cell) for p in points]
        if (max(xs) - min(xs) + 1) * (max(ys) - min(ys) + 1) > 256:
            return []
        return [
            (x, y)
            for x in range(min(xs), max(xs) + 1)
            for y in range(min(ys), max(ys) + 1)
        ]

    def collides(self, points):
        cells = self.cells(points)
        ids = (
            set(i for k in cells for i in self.grid.get(k, ()))
            if cells
            else range(len(self.all))
        )
        return any(triangles_overlap(points, self.all[i]) for i in ids) or any(
            triangles_overlap(points, t) for t in self.large
        )

    def add(self, points):
        cells = self.cells(points)
        if not cells:
            self.large.append(points)
        for k in cells:
            self.grid[k].append(len(self.all))
        self.all.append(points)


def _pack_pieces(placed, islands, gap, root):
    """Pack bounding boxes in shelves, keeping the requested root at its origin."""
    sizes = []
    for faces in islands:
        points = [p for i in faces for p in placed[i].points]
        left, right = min(p.x for p in points), max(p.x for p in points)
        bottom, top = min(p.y for p in points), max(p.y for p in points)
        sizes.append((top - bottom, right - left, bottom, left, faces))
    if len(sizes) == 1:
        h, w, *_ = sizes[0]
        return w, h
    target = max(
        max(w for h, w, *_ in sizes),
        sqrt(sum((w + gap) * (h + gap) for h, w, *_ in sizes)),
    )
    offsets = {}
    x = y = row_height = width = 0.0
    for h, w, bottom, left, faces in sorted(
        sizes, key=lambda item: (-item[0], -item[1])
    ):
        if x and x + w > target:
            y += row_height + gap
            x = row_height = 0.0
        delta = Vec2(x - left, y - bottom)
        offsets.update((i, delta) for i in faces)
        width = max(width, x + w)
        row_height = max(row_height, h)
        x += w + gap
    for i, face in placed.items():
        offset = offsets[i] - offsets[root]
        placed[i] = Face2D(i, face.vertex_ids, tuple(p + offset for p in face.points))
    return width, y + row_height


def _layout(mesh, seeds, adj, costs, cell, attempt):
    placed = {}
    tree = set()
    islands = []
    rng = Random(attempt)
    for seed in seeds:
        if seed in placed:
            continue
        index = _FaceIndex(cell)
        piece = {}
        frontier = []

        def accept(face, depth):
            fi = face.face_index
            piece[fi] = face
            index.add(face.points)
            for nb, edge in adj[fi]:
                if nb not in piece and nb not in placed:
                    priority = costs[edge]
                    if attempt == 1:
                        priority = depth
                    elif attempt >= 2:
                        priority += 2 * rng.random()
                    heappush(frontier, (priority, depth, edge, fi, nb))

        u, v, _ = mesh.faces[seed]
        length = dist3(mesh.vertices[u], mesh.vertices[v])
        accept(_place_face(mesh, seed, u, v, Vec2(0, 0), Vec2(length, 0)), 0)
        while frontier:
            _, depth, edge, par, nb = heappop(frontier)
            if nb in piece or nb in placed:
                continue
            u, v = edge
            parent = piece[par]
            face = _place_face(
                mesh, nb, u, v, parent.point_for_vertex(u), parent.point_for_vertex(v)
            )
            if not index.collides(face.points):
                tree.add(edge)
                accept(face, depth + 1)
        islands.append(list(piece))
        placed.update(piece)
    width, height = _pack_pieces(placed, islands, cell, seeds[0])
    return placed, tree, len(islands), width, height


def unfold_mesh(
    mesh: Mesh,
    root_face: int = 0,
    *,
    candidates: int = 4,
    fixed_cuts: Iterable[Edge] = (),
    candidate: int | None = None,
    flip_side: bool = False,
) -> UnfoldedPattern:
    """Grow collision-free nets and pack any remaining pieces alongside them."""
    mesh = mesh.ensure_consistent_normals()
    if not 0 <= root_face < len(mesh.faces):
        raise ValueError("root_face out of range")
    if candidates < 1 or candidate is not None and candidate < 0:
        raise ValueError(
            "candidates must be positive and candidate index must be nonnegative"
        )
    e2f = mesh.edge_to_faces()
    cuts = {tuple(sorted(edge)) for edge in fixed_cuts}
    unknown = cuts - {e for e, fs in e2f.items() if len(fs) == 2}
    if unknown:
        raise ValueError(f"fixed cut is not a shared edge: {min(unknown)}")
    adj = defaultdict(list)
    lengths = {e: dist3(mesh.vertices[e[0]], mesh.vertices[e[1]]) for e in e2f}
    cell = median(lengths.values())
    angles, costs = {}, {}
    for e, fs in e2f.items():
        if len(fs) == 2:
            a, b = fs
            angle = -degrees(
                signed_dihedral(mesh.vertices, mesh.faces[a], mesh.faces[b], e)
            )
            angles[e] = 0.0 if abs(angle) < 1e-7 else angle
            if e not in cuts:
                adj[a].append((b, e))
                adj[b].append((a, e))
                costs[e] = abs(angle) / 180 - lengths[e] / cell
    seeds = [root_face] + [i for i in range(len(mesh.faces)) if i != root_face]
    best = None
    for attempt in [candidate] if candidate is not None else range(candidates):
        placed, tree, pieces, width, height = _layout(
            mesh, seeds, adj, costs, cell, attempt
        )
        cut_length = sum(lengths[e] for e in angles if e not in tree)
        score = (
            pieces,
            sum(angles[e] == 0 for e in angles if e not in tree),
            cut_length / cell + width * height / cell**2 + max(width, height) / cell,
        )
        if best is None or score < best:
            best = score
            result = placed, tree, pieces
    placed, tree, pieces = result
    warnings = mesh.warnings.copy()
    if pieces > 1:
        warnings.append(
            f"Packed all {len(placed)} faces into {pieces} separate pieces."
        )
    if flip_side:
        placed = {
            i: Face2D(
                i,
                f.vertex_ids[::-1],
                tuple(Vec2(-p.x, p.y) for p in reversed(f.points)),
            )
            for i, f in placed.items()
        }
    creases = []
    for edge, fs in sorted(e2f.items()):
        angle = angles.get(edge, 0) * (-1 if flip_side else 1)
        if edge in tree:
            kind = "mountain" if angle < 0 else "valley" if angle > 0 else "flat"
            groups = [tuple(fs)]
        else:
            kind = "boundary" if len(fs) == 1 else "cut"
            angle = 0
            groups = [(i,) for i in fs]
        for group in groups:
            face = placed[group[0]]
            a, b = (face.point_for_vertex(v) for v in edge)
            creases.append(CreaseSegment(a, b, kind, edge, angle, group))
    return UnfoldedPattern([placed[i] for i in sorted(placed)], creases, warnings)
