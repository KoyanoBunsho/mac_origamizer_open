from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from math import atan2
from typing import Optional

from .geometry import (Vec2, Vec3, dist3, place_third_point, polygon_area_2d,
                       signed_dihedral)
from .mesh import Mesh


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


@dataclass
class UnfoldedPattern:
    faces: list[Face2D]
    creases: list[CreaseSegment]
    warnings: list[str]

    def bounds(self) -> tuple[float, float, float, float]:
        pts = [p for f in self.faces for p in f.points]
        return (
            min(p.x for p in pts),
            min(p.y for p in pts),
            max(p.x for p in pts),
            max(p.y for p in pts),
        )


def _ordered_edge_in_face(
    face: tuple[int, int, int], edge: tuple[int, int]
) -> tuple[int, int]:
    e = set(edge)
    for i in range(3):
        a, b = face[i], face[(i + 1) % 3]
        if {a, b} == e:
            return a, b
    raise ValueError("edge not in face")


def _third_vertex(face: tuple[int, int, int], edge: tuple[int, int]) -> int:
    e = set(edge)
    for v in face:
        if v not in e:
            return v
    raise ValueError("no third vertex")


def _root_face_2d(mesh: Mesh, fi: int) -> Face2D:
    a, b, c = mesh.faces[fi]
    va, vb, vc = mesh.vertices[a], mesh.vertices[b], mesh.vertices[c]
    ab = dist3(va, vb)
    ac = dist3(va, vc)
    bc = dist3(vb, vc)
    p0 = Vec2(0.0, 0.0)
    p1 = Vec2(ab, 0.0)
    p2 = place_third_point(p0, p1, ac, bc, +1.0)
    return Face2D(fi, (a, b, c), (p0, p1, p2))


def _place_neighbor(
    mesh: Mesh, placed: Face2D, neighbor_fi: int, edge: tuple[int, int]
) -> Face2D:
    nf = mesh.faces[neighbor_fi]
    e0, e1 = edge
    a2 = placed.point_for_vertex(e0)
    b2 = placed.point_for_vertex(e1)
    third = _third_vertex(nf, edge)
    ac = dist3(mesh.vertices[e0], mesh.vertices[third])
    bc = dist3(mesh.vertices[e1], mesh.vertices[third])

    c_plus = place_third_point(a2, b2, ac, bc, +1.0)
    c_minus = place_third_point(a2, b2, ac, bc, -1.0)

    # Put the new triangle on the opposite side of the shared edge from the
    # already placed triangle. This creates a conventional paper net.
    base = b2 - a2
    old_side = base.cross(placed.centroid() - a2)
    plus_side = base.cross(c_plus - a2)
    c2 = c_plus if old_side * plus_side < 0 else c_minus

    point_map = {e0: a2, e1: b2, third: c2}
    return Face2D(neighbor_fi, nf, tuple(point_map[v] for v in nf))


def _spanning_tree(
    mesh: Mesh, root: int = 0
) -> tuple[dict[int, tuple[int, tuple[int, int]]], set[tuple[int, int]]]:
    e2f = mesh.edge_to_faces()
    adj: dict[int, list[tuple[int, tuple[int, int]]]] = {
        i: [] for i in range(len(mesh.faces))
    }
    for e, fs in e2f.items():
        if len(fs) == 2:
            a, b = fs
            adj[a].append((b, e))
            adj[b].append((a, e))

    parent: dict[int, tuple[int, tuple[int, int]]] = {}
    tree_edges: set[tuple[int, int]] = set()
    seen = {root}
    q = deque([root])
    while q:
        cur = q.popleft()
        # Prefer short-ish edges by original vertex id order; deterministic.
        for nb, e in sorted(adj[cur], key=lambda item: item[1]):
            if nb in seen:
                continue
            seen.add(nb)
            parent[nb] = (cur, e)
            tree_edges.add(e)
            q.append(nb)
    return parent, tree_edges


def unfold_mesh(mesh: Mesh, root_face: int = 0) -> UnfoldedPattern:
    """Unfold a triangular mesh into a single paper net.

    This is a practical starter net algorithm, not the full Origamizer tuck-molecule
    algorithm. It cuts non-tree mesh edges and keeps tree edges as folds.
    """
    mesh.validate()
    if root_face < 0 or root_face >= len(mesh.faces):
        raise ValueError("root_face out of range")

    parent, tree_edges = _spanning_tree(mesh, root_face)
    placed: dict[int, Face2D] = {root_face: _root_face_2d(mesh, root_face)}
    q = deque([root_face])
    children: dict[int, list[tuple[int, tuple[int, int]]]] = {}
    for child, (par, edge) in parent.items():
        children.setdefault(par, []).append((child, edge))

    while q:
        cur = q.popleft()
        for child, edge in children.get(cur, []):
            placed[child] = _place_neighbor(mesh, placed[cur], child, edge)
            q.append(child)

    warnings: list[str] = []
    if len(placed) != len(mesh.faces):
        warnings.append(
            f"Only unfolded {len(placed)} of {len(mesh.faces)} faces; mesh may be disconnected."
        )

    e2f = mesh.edge_to_faces()
    creases: list[CreaseSegment] = []
    added: set[tuple[str, tuple[int, int]]] = set()

    for e, fs in sorted(e2f.items()):
        visible_fs = [fi for fi in fs if fi in placed]
        if not visible_fs:
            continue
        f0 = placed[visible_fs[0]]
        a2, b2 = f0.point_for_vertex(e[0]), f0.point_for_vertex(e[1])
        if len(fs) == 1:
            kind = "boundary"
        elif e in tree_edges and len(fs) == 2:
            angle = signed_dihedral(
                mesh.vertices, mesh.faces[fs[0]], mesh.faces[fs[1]], e
            )
            if abs(angle) < 1e-5:
                kind = "flat"
            else:
                kind = "mountain" if angle > 0 else "valley"
        else:
            kind = "cut"

        # For cut edges, each cut copy on the net is useful, so add all visible copies.
        if kind == "cut" and len(visible_fs) > 1:
            for fi in visible_fs:
                ff = placed[fi]
                creases.append(
                    CreaseSegment(
                        ff.point_for_vertex(e[0]), ff.point_for_vertex(e[1]), kind, e
                    )
                )
        else:
            key = (kind, e)
            if key not in added:
                creases.append(CreaseSegment(a2, b2, kind, e))
                added.add(key)

    return UnfoldedPattern([placed[i] for i in sorted(placed)], creases, warnings)
