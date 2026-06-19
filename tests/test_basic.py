from pathlib import Path

from mac_origamizer.exporters import write_fold, write_svg
from mac_origamizer.mesh import read_mesh
from mac_origamizer.molecules import build_molecule_mesh
from mac_origamizer.tucking import (
    add_edge_tucking_bridges,
    add_experimental_tucking_molecules,
    add_vertex_tucking_molecules,
)
from mac_origamizer.unfold import unfold_mesh


def test_tetrahedron_unfold(tmp_path):
    mesh = read_mesh(Path(__file__).parents[1] / "samples" / "tetrahedron.obj")
    pattern = unfold_mesh(mesh)
    assert len(pattern.faces) == 4
    assert pattern.creases
    svg = tmp_path / "tetra.svg"
    fold = tmp_path / "tetra.fold"
    write_svg(pattern, svg)
    write_fold(pattern, fold)
    assert svg.read_text().startswith("<svg")
    assert '"vertices_coords"' in fold.read_text()


def test_experimental_edge_tucking_bridges_replace_paired_cuts():
    mesh = read_mesh(Path(__file__).parents[1] / "samples" / "tetrahedron.obj")
    pattern = unfold_mesh(mesh)
    tucked = add_edge_tucking_bridges(pattern)

    assert any(c.kind == "tuck_valley" for c in tucked.creases)
    assert any(c.kind == "molecule" for c in tucked.creases)
    assert not any(c.kind == "cut" for c in tucked.creases)


def test_experimental_vertex_tucking_molecules_add_vertex_guides():
    mesh = read_mesh(Path(__file__).parents[1] / "samples" / "tetrahedron.obj")
    pattern = unfold_mesh(mesh)
    tucked = add_vertex_tucking_molecules(pattern)

    assert any(c.kind == "vertex_molecule" for c in tucked.creases)
    assert any(c.kind == "tuck_mountain" for c in tucked.creases)


def test_combined_experimental_tucking_molecules():
    mesh = read_mesh(Path(__file__).parents[1] / "samples" / "cube.obj")
    pattern = unfold_mesh(mesh)
    tucked = add_experimental_tucking_molecules(pattern)
    kinds = {c.kind for c in tucked.creases}

    assert "molecule" in kinds
    assert "tuck_valley" in kinds
    assert "vertex_molecule" in kinds
    assert "tuck_mountain" in kinds


def test_build_molecule_mesh_splits_surface_edge_and_vertex_parts():
    mesh = read_mesh(Path(__file__).parents[1] / "samples" / "cube.obj")
    pattern = unfold_mesh(mesh)
    molecule_mesh = build_molecule_mesh(pattern)

    assert len(molecule_mesh.surface_polygons) == len(pattern.faces)
    assert molecule_mesh.edge_molecules
    assert molecule_mesh.vertex_molecules
    assert "surface polygons" in molecule_mesh.summary()
