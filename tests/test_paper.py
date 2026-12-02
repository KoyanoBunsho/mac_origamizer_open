import json
from collections import defaultdict
from itertools import combinations
from math import degrees
from pathlib import Path
from xml.etree import ElementTree

import pytest

from mac_origamizer.cli import main, run
from mac_origamizer.exporters import read_fold, write_fold
from mac_origamizer.geometry import (
    Vec3,
    polygon_area_2d,
    signed_dihedral,
    triangles_overlap,
)
from mac_origamizer.mesh import Mesh, read_mesh, sides
from mac_origamizer.single_sheet import single_sheet


SAMPLES = Path(__file__).parents[1] / "samples"


@pytest.mark.parametrize(
    "name,shape",
    [
        ("cube", "square"),
        ("tetrahedron", "square"),
        ("cube", "rectangle"),
    ],
)
def test_uncut_material_tiles_the_blank_and_fits_the_target(name, shape):
    mesh = read_mesh(SAMPLES / f"{name}.obj")
    pattern = single_sheet(mesh, paper_shape=shape)
    left, bottom, right, top = pattern.bounds()
    width, height = right - left, top - bottom
    if shape == "square":
        assert width == pytest.approx(height)
    else:
        assert width != pytest.approx(height)

    boundary = [e for e in pattern.creases if e.kind == "boundary"]
    assert sum((e.b - e.a).norm() for e in boundary) == pytest.approx(
        2 * (width + height)
    )
    for e in boundary:
        assert (e.a.x == e.b.x and e.a.x in (left, right)) or (
            e.a.y == e.b.y and e.a.y in (bottom, top)
        )
    assert not any(e.kind in ("cut", "slit") for e in pattern.creases)
    assert all(
        len(e.face_ids) == (1 if e.kind == "boundary" else 2) for e in pattern.creases
    )
    assert sum(polygon_area_2d(f.points) for f in pattern.faces) == pytest.approx(
        width * height
    )
    assert all(
        not triangles_overlap(f.points, g.points)
        for f, g in combinations(pattern.faces, 2)
    )

    target = pattern.folded_vertices
    areas = defaultdict(float)
    for f, src in zip(pattern.faces, pattern.surface_sources):
        for (a, b), (i, j) in zip(sides(f.points), sides(f.vertex_ids)):
            assert (a - b).norm() == pytest.approx(
                (target[i] - target[j]).norm(), abs=1e-9
            )
        if src is not None:
            areas[src] += polygon_area_2d(f.points)
    for i, face in enumerate(mesh.faces):
        a, b, c = (mesh.vertices[v] for v in face)
        assert areas[i] == pytest.approx((b - a).cross(c - a).norm() / 2)
    assert any(abs(e.angle) == 180 for e in pattern.creases)
    for e in pattern.creases:
        if len(e.face_ids) == 2:
            a, b = (pattern.faces[i].vertex_ids for i in e.face_ids)
            angle = -degrees(signed_dihedral(target, a, b, e.edge))
            if abs(abs(angle) - 180) < 1e-6:
                assert abs(e.angle) == pytest.approx(180)
            else:
                assert e.angle == pytest.approx(angle, abs=1e-6)


def test_rectangle_already_fits_and_square_folds_the_excess_several_times():
    vertices = [Vec3(x, y, 0) for x, y in [(0, 0), (6, 0), (6, 1), (0, 1)]]
    mesh = Mesh(vertices, [(0, 1, 2), (0, 2, 3)])
    rectangle = single_sheet(mesh, paper_shape="rectangle")
    assert len(rectangle.faces) == 2
    assert rectangle.bounds() == pytest.approx((0, 0, 6, 1))
    square = single_sheet(mesh, paper_shape="square")
    assert (
        len(square.faces) > 2
        and sum(polygon_area_2d(f.points) for f in square.faces) > 6
    )
    for p in square.folded_vertices.values():
        assert -1e-8 <= p.x <= 6 + 1e-8 and -1e-8 <= p.y <= 1 + 1e-8 and p.z == 0
    assert any(e.angle == 180 for e in square.creases)
    assert any(e.angle == -180 for e in square.creases)
    reverse = single_sheet(mesh, paper_shape="square", flip_side=True)
    assert [e.angle for e in reverse.creases] == [-e.angle for e in square.creases]


@pytest.mark.parametrize("shape", ["square", "rectangle"])
def test_svg_page_and_fold_roundtrip(tmp_path, shape):
    svg, fold = tmp_path / "stock.svg", tmp_path / "stock.fold"
    assert (
        main(
            [
                str(SAMPLES / "cube.obj"),
                "--paper",
                shape,
                "--unit",
                "mm",
                "-o",
                str(svg),
                "--fold",
                str(fold),
            ]
        )
        == 0
    )
    root = ElementTree.parse(svg).getroot()
    doc = json.loads(fold.read_text())
    assert doc["mo:paperShape"] == root.get("data-paper-shape") == shape
    assert "C" not in doc["edges_assignment"]
    assert doc["file_frames"][0]["frame_classes"] == ["foldedForm"]
    assert not list(root.iter("{http://www.w3.org/2000/svg}text"))
    assert float(root.get("width")[:-2]) == pytest.approx(
        float(root.get("data-paper-width"))
    )
    assert root.get("width").endswith("mm") and root.get("height").endswith("mm")
    _, _, w, h = map(float, root.get("viewBox").split())
    assert w / h == pytest.approx(
        float(root.get("data-paper-width")) / float(root.get("data-paper-height"))
    )
    if shape == "square":
        assert w == h
    imported = read_fold(fold)
    assert imported.paper_shape == shape
    exported = tmp_path / "again.fold"
    write_fold(imported, exported)
    assert json.loads(exported.read_text()) == doc


def test_square_mode_does_not_fall_back_to_a_cut_net(tmp_path):
    mesh = tmp_path / "two.obj"
    mesh.write_text(
        "v 0 0 0\nv 1 0 0\nv 0 1 0\nv 5 0 0\nv 6 0 0\nv 5 1 0\nf 1 2 3\nf 4 5 6\n"
    )
    svg = tmp_path / "two.svg"
    with pytest.raises(ValueError, match="No single-sheet solution"):
        run(str(mesh), str(svg), None, 0, paper_shape="square")
    assert not svg.exists()
