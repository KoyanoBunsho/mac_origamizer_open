import json
from pathlib import Path
from xml.etree import ElementTree

import pytest

np = pytest.importorskip("numpy")
pytest.importorskip("scipy")

from mac_origamizer.cli import run  # noqa: E402
from mac_origamizer.exporters import read_fold  # noqa: E402
from mac_origamizer.geometry import Vec2, Vec3, polygon_area_2d  # noqa: E402
from mac_origamizer.mesh import sides  # noqa: E402
from mac_origamizer.molecule_folds import MoleculePaper  # noqa: E402
from mac_origamizer.single_sheet import _check_crease_pose  # noqa: E402
from mac_origamizer.tachi_clearance import Surface, sink  # noqa: E402
from scripts.verify_bunny import check_disk, check_pose, sample  # noqa: E402


def test_transverse_contact_counts_each_panel_once():
    surface = Surface(
        np.array(
            [[[0, 0, 0], [1, 0, 0], [0, 1, 0]], [[1, 0, 0], [1, 1, 0], [0, 1, 0]]],
            float,
        ),
        1e-10,
    )
    triangles = np.array(
        [
            [[0, 0.5, -1], [0, 0.5, 1], [1, 0.5, 0]],
            [[0, 0, 0], [1, 0, 0], [0, 0.5, 1]],  # common hinge
            [[0.1, 0.1, 0], [0.5, 0.1, 0], [0.1, 0.5, 0]],  # coplanar
            [[2, 0, -1], [2, 0, 1], [2, 1, 0]],
            [[0.85, 0.9, 1], [0.85, 0.9, -1], [0.9, 0.85, 0]],
        ]
    )
    assert surface.crossings(triangles) == {0, 4}


def test_shared_sink_line_splits_both_panels_continuously():
    cell = MoleculePaper(1e-10)
    for ids in ((0, 1, 2), (0, 2, 3)):
        pts = [(0, 0), (1, 0), (1, 1), (0, 1)]
        cell.polygon([Vec2(*pts[i]) for i in ids], [Vec3(*pts[i], 0) for i in ids])
    folded = sink(cell, Vec3(0, 0, 0), Vec3(1, 0, 0), 0.6)
    assert len(folded.flat) == 7
    assert max(p.x for p in folded.folded) == pytest.approx(0.6)
    assert sum(
        polygon_area_2d([folded.flat[i] for i in t]) for t in folded.panels
    ) == pytest.approx(1)
    for t in folded.panels:
        for a, b in sides(t):
            assert (folded.flat[b] - folded.flat[a]).norm() == pytest.approx(
                (folded.folded[b] - folded.folded[a]).norm()
            )


def test_crimp_bunny_export_has_isometric_pose_and_discloses_contacts(tmp_path):
    svg, fold = tmp_path / "pose.svg", tmp_path / "pose.fold"
    mesh = Path(__file__).parents[1] / "mac_origamizer/static/bunny.obj"
    run(str(mesh), svg, fold, 1200, sheet_method="tachi-crimp", candidate=51)
    root = ElementTree.parse(svg).getroot()
    assert root.get("data-tuck-method") == "tachi-crimp"
    assert "geometry only" in root.findtext("{*}title")
    del root
    pattern = read_fold(fold)
    assert (
        pattern.tachi and pattern.molecule_folds and pattern.crimp_crossings is not None
    )
    assert any("crossing the surface" in msg for msg in pattern.warnings)
    _check_crease_pose(pattern)
    del pattern
    _, target = sample()
    del _
    doc = json.loads(fold.read_text())
    assert doc["mo:tuckMethod"] == "tachi-crimp"
    assert check_disk(doc)["panels"] > 58027
    result = check_pose(doc, target, 1e-10)
    assert result["checked_edges"] == len(doc["edges_vertices"])
    assert result["crossing_panels"] == len(doc["mo:surfaceCrossings"])
    assert all(doc["faces_mo:surface"][i] is None for i in doc["mo:surfaceCrossings"])
