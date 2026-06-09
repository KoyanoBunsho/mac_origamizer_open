from pathlib import Path

from mac_origamizer.exporters import write_fold, write_svg
from mac_origamizer.mesh import read_mesh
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
