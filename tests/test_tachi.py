from collections import Counter
import json
from math import pi, sin
from pathlib import Path
from xml.etree import ElementTree

import pytest

from mac_origamizer.cli import run
from mac_origamizer.exporters import read_fold
from mac_origamizer.geometry import Vec2, Vec3, polygon_area_2d
from mac_origamizer.mesh import Mesh, read_mesh, sides
from mac_origamizer.single_sheet import _boundary, _check_crease_pose, single_sheet

np = pytest.importorskip("numpy")
pytest.importorskip("scipy")
from mac_origamizer.tachi import Mapping, _arc_penalty, _cuts, _schema  # noqa: E402
from mac_origamizer.tachi_diagram import _divide, _split  # noqa: E402


ROOT = Path(__file__).parents[1]
TETRA = ROOT / "samples/tetrahedron.obj"
CUBE = ROOT / "samples/cube.obj"
BUNNY = ROOT / "mac_origamizer/static/bunny.obj"


def check_paper(pattern, mesh):
    nodes = {}
    for f in pattern.faces:
        for i, p in zip(f.vertex_ids, f.points):
            assert p == nodes.setdefault(i, p)
        assert polygon_area_2d(f.points) > 0
    assert len(nodes) - len(pattern.creases) + len(pattern.faces) == 1
    loop = _boundary([f.vertex_ids for f in pattern.faces])
    assert len(loop) == sum(c.kind == "boundary" for c in pattern.creases)
    assert all(
        len(c.face_ids) == (1 if c.kind == "boundary" else 2) for c in pattern.creases
    )
    assert sum(polygon_area_2d(f.points) for f in pattern.faces) == pytest.approx(
        polygon_area_2d([nodes[i] for i in loop]), rel=1e-9
    )
    count = Counter()
    maximum = 0.0
    for f, source in zip(pattern.faces, pattern.surface_sources, strict=True):
        if source is None:
            continue
        count[source] += 1
        actual = sorted((b - a).norm() for a, b in sides(f.points))
        expected = sorted(
            (mesh.vertices[i] - mesh.vertices[j]).norm()
            for i, j in sides(mesh.faces[source])
        )
        maximum = max(maximum, *(abs(p - q) for p, q in zip(actual, expected)))
    assert count == Counter(range(len(mesh.faces)))
    assert maximum < 1e-9
    assert pattern.tachi
    return maximum


def test_angular_and_translational_closure_and_projected_gradient():
    mesh = read_mesh(CUBE)
    m = Mapping(*_schema(mesh, _cuts(mesh, 0, set(), 0)))
    m.rotate()
    m.translate()
    assert np.max(np.abs(m.C @ m.theta + np.bincount(m.row, m.alpha) - 2 * pi)) < 1e-10
    assert m.turn.min() >= 0 and m.turn.max() < pi
    assert m.theta[m.n :].min() >= pi - 1e-9
    assert m.w.min() > 0
    assert np.max(np.abs(m.A @ m.w - m.b)) < 1e-10
    # Finite difference on the translation constraint subspace.
    a = m.A.toarray()
    d = np.random.default_rng(7).normal(size=len(m.w))
    d -= a.T @ np.linalg.solve(a @ a.T, a @ d)
    w = m.w + 0.01 * d
    energy = _arc_penalty(m)
    h = 1e-6
    derivative = (energy(w + h * d)[0] - energy(w - h * d)[0]) / (2 * h)
    assert energy(w)[1] @ d == pytest.approx(derivative, abs=1e-6)
    m.place(mesh, 0)
    lines, _, before = _split(m)
    assert before > 0 and any(len(line) > 2 for line in lines)
    for k, pairs in enumerate(lines):
        for a, b in pairs:
            assert (a - b).norm() == pytest.approx(m.edges[k].length)
        for (a, b), (c, d) in zip(pairs, pairs[1:]):
            axis = (b + d - a - c).normalized()
            assert abs((a - c).dot(axis)) < 1e-9 and abs((b - d).dot(axis)) < 1e-9


def test_arc_splitting_parallel_limit():
    cell = (Vec2(0, 1), Vec2(0, 0), Vec2(2, 0), Vec2(2, 1))
    assert _divide(cell, 0, 4)[1] == (Vec2(0, 0.75), Vec2(2, 0.75))
    angle = pi / 3
    cell = (Vec2(0, 0.5), Vec2(0, -0.5), Vec2(3**0.5 / 2, -1), Vec2(3**0.5 / 2, 1))
    pairs = _divide(cell, angle, 3)
    assert (pairs[1][0] - pairs[0][0]).norm() == pytest.approx(
        sin(angle / 6) / sin(angle / 2)
    )


def test_seam_constraints_and_no_substitution(tmp_path):
    mesh = read_mesh(TETRA)
    assert (0, 1) in _cuts(mesh, 0, {(0, 1)}, 100)
    with pytest.raises(ValueError, match="connected"):
        single_sheet(mesh, method="tachi-map", fixed_cuts=list(sides(mesh.faces[0])))
    with pytest.raises(ValueError, match="convex paper"):
        single_sheet(mesh, method="tachi-map", paper_shape="square")
    with pytest.raises(ValueError, match="cut edge"):
        single_sheet(mesh, method="tachi-map", fixed_cuts=[(0, 99)])
    svg = tmp_path / "keep.svg"
    svg.write_text("before")
    triangle = tmp_path / "triangle.obj"
    triangle.write_text("v 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 3\n")
    with pytest.raises(ValueError, match="closed convex"):
        run(str(triangle), svg, None, 0, sheet_method="tachi")
    assert svg.read_text() == "before"


def test_tachi_folded_pose_and_export(tmp_path):
    mesh = read_mesh(TETRA)
    svg, fold = tmp_path / "tetra.svg", tmp_path / "tetra.fold"
    run(str(TETRA), svg, fold, 0, sheet_method="tachi")
    assert ElementTree.parse(svg).getroot().get("data-tuck-method") == "tachi"
    pattern = read_fold(fold)
    assert pattern.molecule_folds
    check_paper(pattern, mesh)
    _check_crease_pose(pattern)
    for f in mesh.faces:
        a, b, c = (mesh.vertices[i] for i in f)
        n = (b - a).cross(c - a).normalized()
        assert all((p - a).dot(n) <= 1e-8 for p in pattern.folded_vertices.values())


def test_octahedron_needs_narrower_walls():
    mesh = Mesh(
        [
            Vec3(1, 0, 0),
            Vec3(-1, 0, 0),
            Vec3(0, 1, 0),
            Vec3(0, -1, 0),
            Vec3(0, 0, 1),
            Vec3(0, 0, -1),
        ],
        [
            (0, 2, 4),
            (2, 1, 4),
            (1, 3, 4),
            (3, 0, 4),
            (2, 0, 5),
            (1, 2, 5),
            (3, 1, 5),
            (0, 3, 5),
        ],
    )
    pattern = single_sheet(mesh, method="tachi", candidate=0)
    check_paper(pattern, mesh)
    _check_crease_pose(pattern)


def test_bunny_map_is_one_complete_2d_disk(tmp_path):
    svg, fold = tmp_path / "bunny.svg", tmp_path / "bunny.fold"
    run(str(BUNNY), svg, fold, 1200, sheet_method="tachi-map", candidate=51)
    root = ElementTree.parse(svg).getroot()
    assert root.get("data-tuck-method") == "tachi-map"
    assert "2D study" in root.findtext("{*}title")
    doc = json.loads(fold.read_text())
    assert "file_frames" not in doc and doc["mo:tuckMethod"] == "tachi-map"
    assert {"B", "J", "V", "M"} == set(doc["edges_assignment"])
    del doc
    mesh = read_mesh(BUNNY)
    pattern = read_fold(fold)
    assert len(mesh.faces) == 4968 and pattern.folded_vertices is None
    assert not pattern.molecule_folds
    check_paper(pattern, mesh)
