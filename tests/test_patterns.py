import json
from itertools import combinations
from math import cos, pi, sin
from pathlib import Path
from xml.etree import ElementTree

import pytest

from mac_origamizer.cli import run
from mac_origamizer.exporters import paper_topology, read_fold, write_fold
from mac_origamizer.geometry import Vec2, Vec3, triangles_overlap, polygon_area_2d
from mac_origamizer.mesh import Mesh, read_mesh, sides
from mac_origamizer.single_sheet import single_sheet
from mac_origamizer.unfold import unfold_mesh

SAMPLES = Path(__file__).resolve().parents[1] / "samples"


def assert_disjoint(pattern):
    assert all(
        not triangles_overlap(a.points, b.points)
        for a, b in combinations(pattern.faces, 2)
    )


def test_overlap_predicate_excludes_touching():
    tri = [Vec2(0, 0), Vec2(2, 0), Vec2(0, 2)]
    assert triangles_overlap(tri, tri[::-1])
    assert triangles_overlap(tri, [Vec2(0.2, 0.2), Vec2(0.4, 0.2), Vec2(0.2, 0.4)])
    assert not triangles_overlap(tri, [tri[0], tri[1], Vec2(0, -1)])
    assert not triangles_overlap(tri, [tri[0], Vec2(-1, 0), Vec2(0, -1)])


def test_collision_forces_another_piece_without_losing_faces():
    vertices = [Vec3(0, 0, 0)] + [
        Vec3(cos(i * pi / 4), sin(i * pi / 4), (-1) ** i) for i in range(7)
    ]
    mesh = Mesh(vertices, [(0, i, i + 1) for i in range(1, 7)])
    net = unfold_mesh(mesh)
    assert_disjoint(net)
    assert len(net.faces) == 6
    assert any("separate pieces" in w for w in net.warnings)


def test_component_packing_and_fixed_cut():
    m = Mesh(
        [
            Vec3(x, y, 0)
            for x, y in [(0, 0), (1, 0), (1, 1), (0, 1), (5, 0), (6, 0), (6, 1)]
        ],
        [(0, 1, 2), (0, 2, 3), (4, 5, 6)],
    )
    net = unfold_mesh(m, root_face=2, fixed_cuts=[(2, 0)])
    assert len(net.faces) == 3
    assert len([c for c in net.creases if c.kind == "cut" and c.edge == (0, 2)]) == 2
    assert any("3 separate pieces" in w for w in net.warnings)
    assert_disjoint(net)
    with pytest.raises(ValueError, match="shared edge"):
        unfold_mesh(m, fixed_cuts=[(1, 6)])


def test_convex_mountains_independent_of_numbering_root_and_front():
    mesh = read_mesh(SAMPLES / "cube.obj")
    for m in [
        mesh,
        Mesh(
            list(reversed(mesh.vertices)),
            [tuple(7 - i for i in f[::-1]) for f in mesh.faces[::-1]],
        ),
    ]:
        for flip in (False, True):
            net = unfold_mesh(m, 3, flip_side=flip)
            creases = [c for c in net.creases if c.angle]
            assert creases
            assert all(c.angle == pytest.approx(90 if flip else -90) for c in creases)
            assert all(c.kind == ("valley" if flip else "mountain") for c in creases)
            assert all(polygon_area_2d(f.points) > 0 for f in net.faces)


def test_candidates_are_repeatable_and_can_be_selected():
    m = read_mesh(SAMPLES / "cube.obj")
    assert unfold_mesh(m, candidate=3) == unfold_mesh(m, candidate=3)
    assert unfold_mesh(m, candidate=1) != unfold_mesh(m, candidate=3)
    assert unfold_mesh(m, candidates=1) == unfold_mesh(m, candidate=0)


@pytest.mark.parametrize("mode", ["net", "guides", "single"])
def test_exports_roundtrip(tmp_path, mode):
    svg, fold, warnings = run(
        str(SAMPLES / "cube.obj"),
        tmp_path / "cube.svg",
        tmp_path / "cube.fold",
        0,
        single_sheet=mode == "single",
        experimental_tucks=mode == "guides",
        unit="mm",
    )
    assert ElementTree.parse(svg).getroot().tag.endswith("svg")
    imported = read_fold(fold)
    assert imported.warnings == warnings
    assert imported.unit == "mm"
    second = tmp_path / "roundtrip.fold"
    write_fold(imported, second)
    assert json.loads(fold.read_text()) == json.loads(second.read_text())


def test_single_sheet_tiles_convex_blank_and_realizes_target():
    m = read_mesh(SAMPLES / "cube.obj")
    net = single_sheet(m)
    assert net.surface_sources.count(None) > 0
    assert sorted(i for i in net.surface_sources if i is not None) == list(
        range(len(m.faces))
    )
    assert any(c.kind == "tuck_valley" for c in net.creases)
    assert not any(c.kind == "cut" for c in net.creases)
    assert_disjoint(net)
    flat, faces, edges = paper_topology(net)
    assert len(flat) - len(edges) + len(faces) == 1
    for f, source in zip(net.faces, net.surface_sources):
        targets = [net.folded_vertices[i] for i in f.vertex_ids]
        if source is not None:
            assert set(targets) == {m.vertices[i] for i in m.faces[source]}
        for p in targets:
            assert all(-1.000001 <= x <= 1.000001 for x in (p.x, p.y, p.z))
        for (a, b), (c, d) in zip(sides(f.points), sides(targets)):
            assert (a - b).norm() == pytest.approx((c - d).norm())


def test_edge_pleat_has_requested_width_and_fold_angle():
    m = Mesh(
        [Vec3(0, 0, 0), Vec3(2, 0, 0), Vec3(0, 1, 0), Vec3(2, -1, 0)],
        [(0, 1, 2), (1, 0, 3)],
    )
    net = single_sheet(m, pleat=((0, 1), 0.25))
    assert net.surface_sources.count(None) == 4
    assert sum(polygon_area_2d(f.points) for f in net.faces) == pytest.approx(
        2 + 0.25 * 2
    )
    assert [c.angle for c in net.creases if c.kind == "tuck_valley"] == [180]
    assert_disjoint(net)


def test_unsolved_sheet_leaves_no_output(tmp_path):
    m = tmp_path / "two.obj"
    m.write_text(
        "v 0 0 0\nv 1 0 0\nv 0 1 0\nv 3 0 0\nv 4 0 0\nv 3 1 0\nf 1 2 3\nf 4 5 6"
    )
    svg = tmp_path / "out.svg"
    svg.write_text("previous")
    with pytest.raises(ValueError, match="single-sheet solution"):
        run(str(m), svg, tmp_path / "out.fold", 0, single_sheet=True)
    assert svg.read_text() == "previous" and not (tmp_path / "out.fold").exists()


def test_old_fold_and_invalid_index(tmp_path):
    path = SAMPLES.parent / "tetrahedron.fold"
    assert len(read_fold(path).faces) == 4
    doc = json.loads(path.read_text())
    doc["edges_vertices"][0][0] = -1
    path = tmp_path / "invalid.fold"
    path.write_text(json.dumps(doc))
    with pytest.raises(ValueError, match="index"):
        read_fold(path)


def test_square_vertex_molecule_has_voronoi_valleys_and_mountain_spokes():
    from mac_origamizer.tucking import _voronoi_creases

    sites = (Vec2(-1, -1), Vec2(1, -1), Vec2(1, 1), Vec2(-1, 1))
    guides = _voronoi_creases(sites, (0, 0))
    valleys = [c for c in guides if c.kind == "tuck_valley"]
    mountains = [c for c in guides if c.kind == "tuck_mountain"]
    assert len(valleys) == len(mountains) == 4
    assert all(Vec2(0, 0) in (c.a, c.b) for c in guides)
    assert {c.b for c in mountains} == set(sites)


def test_coincident_slit_keeps_distinct_fold_boundary_edges(tmp_path):
    mesh = Mesh(
        [Vec3(x, y, 0) for x, y in [(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1)]],
        [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 1)],
    )
    net = unfold_mesh(mesh, fixed_cuts=[(0, 1)])
    fold = tmp_path / "slit.fold"
    write_fold(net, fold)
    doc = json.loads(fold.read_text())
    cut = [i for i, k in enumerate(doc["edges_mo:kind"]) if k == "cut"]
    assert len(cut) == 2
    a, b = (doc["edges_vertices"][i] for i in cut)
    assert a[0] == b[0] and a[1] != b[1]
    assert doc["vertices_coords"][a[1]] == pytest.approx(doc["vertices_coords"][b[1]])
    assert all(doc["edges_assignment"][i] == "B" for i in cut)


def test_open_surface_winding_sets_valley_direction():
    m = Mesh(
        [Vec3(0, 0, 0), Vec3(1, 0, 0), Vec3(0, 1, 0), Vec3(0, 0, 1)],
        [(0, 1, 2), (1, 0, 3)],
    )
    (hinge,) = (c for c in unfold_mesh(m).creases if len(c.face_ids) == 2)
    assert hinge.kind == "valley" and hinge.angle == pytest.approx(90)


def test_many_components_are_packed_in_rows():
    points = [
        Vec3(x + i * 3, y, 0) for i in range(16) for x, y in [(0, 0), (1, 0), (0, 1)]
    ]
    mesh = Mesh(points, [(i, i + 1, i + 2) for i in range(0, len(points), 3)])
    net = unfold_mesh(mesh, root_face=15)
    assert_disjoint(net)
    x, y, xx, yy = net.bounds()
    assert 0.5 < (xx - x) / (yy - y) < 2
    assert net.faces[15].points[0] == Vec2(0, 0)
