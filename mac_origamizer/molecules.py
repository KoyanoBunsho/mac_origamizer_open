"""Correspondences between surface panels and copies along the cut graph."""

from collections import defaultdict
from dataclasses import dataclass, field
from math import atan2

from .geometry import Vec2
from .unfold import CreaseSegment, Face2D, UnfoldedPattern


@dataclass
class EdgeTuckingMolecule2D:
    edge: tuple[int, int]
    copies: tuple[CreaseSegment, CreaseSegment]


@dataclass
class VertexTuckingMolecule2D:
    vertex: int
    points: tuple[Vec2, ...]


@dataclass
class MoleculeMesh2D:
    surface_polygons: list[Face2D]
    edge_molecules: list[EdgeTuckingMolecule2D]
    vertex_molecules: list[VertexTuckingMolecule2D]
    warnings: list[str] = field(default_factory=list)

    def summary(self):
        return (
            f"{len(self.surface_polygons)} surface polygons, "
            f"{len(self.edge_molecules)} edge molecules, "
            f"{len(self.vertex_molecules)} vertex molecules"
        )


def build_molecule_mesh(pattern: UnfoldedPattern) -> MoleculeMesh2D:
    edges = defaultdict(list)
    vertices = defaultdict(dict)
    for crease in pattern.creases:
        if crease.kind == "cut":
            edges[crease.edge].append(crease)
    for face in pattern.faces:
        for v, p in zip(face.vertex_ids, face.points):
            vertices[v][p] = None
    vertex_molecules = []
    for v, copies in vertices.items():
        if len(copies) > 1:
            center = Vec2(
                sum(p.x for p in copies) / len(copies),
                sum(p.y for p in copies) / len(copies),
            )
            ordered = sorted(
                copies, key=lambda p: atan2(p.y - center.y, p.x - center.x)
            )
            vertex_molecules.append(VertexTuckingMolecule2D(v, tuple(ordered)))
    return MoleculeMesh2D(
        pattern.faces,
        [
            EdgeTuckingMolecule2D(e, tuple(cs))
            for e, cs in edges.items()
            if len(cs) == 2
        ],
        vertex_molecules,
    )
