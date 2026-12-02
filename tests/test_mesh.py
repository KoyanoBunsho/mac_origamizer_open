from struct import pack

import pytest

from mac_origamizer.geometry import Vec3, polygon_area_2d
from mac_origamizer.mesh import Mesh, read_mesh
from mac_origamizer.unfold import unfold_mesh


@pytest.mark.parametrize("binary", [False, True])
def test_stl_facets_are_welded_before_orientation(tmp_path, binary):
    triangles = [[(0, 0, 0), (1, 0, 0), (0, 1, 0)], [(1, 0, 0), (0, 1, 0), (1, 1, 0)]]
    path = tmp_path / "square.stl"
    if binary:
        path.write_bytes(
            b"solid".ljust(80, b" ")
            + pack("<I", 2)
            + b"".join(
                pack("<12fH", 0, 0, 0, *(x for p in t for x in p), 0) for t in triangles
            )
        )
    else:
        blocks = [
            "facet normal 0 0 1\nouter loop\n"
            + "\n".join("vertex %s %s %s" % p for p in t)
            + "\nendloop\nendfacet"
            for t in triangles
        ]
        path.write_text("solid example\n" + "\n".join(blocks) + "\nendsolid\n")
    mesh = read_mesh(path)
    pattern = unfold_mesh(mesh)
    assert len(mesh.vertices) == 4
    assert [c.kind for c in pattern.creases].count("flat") == 1
    assert any("Reoriented" in w for w in mesh.warnings)
    assert all(polygon_area_2d(f.points) > 0 for f in pattern.faces)


def test_concave_obj_with_relative_indices_and_inline_comments(tmp_path):
    path = tmp_path / "L.obj"
    path.write_text(
        "v 0 0 0\nv 3 0 0\nv 3 1 0\nv 1 1 0\nv 1 3 0\nv 0 3 0\n"
        "f -5/1 -4/2 -3/3 -2/4 -1/5 -6/6 # concave\n"
    )
    net = unfold_mesh(read_mesh(path))
    assert len(net.faces) == 4
    assert sum(polygon_area_2d(f.points) for f in net.faces) == pytest.approx(5)


@pytest.mark.parametrize(
    ("body", "error"),
    [
        ("", "no vertices"),
        ("v nan 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 3", "non-finite"),
        ("v 0 0 0\nv 1 0 0\nv 2 0 0\nf 1 2 3", "zero-area"),
        ("v 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 4", "OBJ line 4"),
        ("v 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 3\nf 3 2 1", "duplicate face"),
        (
            "v 0 0 0\nv 1 0 0\nv 0 1 0\nv 0 0 1\nv 0 -1 0\nf 1 2 3\nf 1 2 4\nf 1 2 5",
            "non-manifold edge",
        ),
        (
            "v 0 0 0\nv 1 0 0\nv 0 1 0\nv 0 0 1\nv 0 -1 0\nf 1 2 3\nf 1 4 5",
            "non-manifold vertex",
        ),
        (
            "v 0 0 0\nv 1 0 0\nv 0 1 0\nv .2 .2 -1\nv .2 .2 1\nv .3 .3 0\nf 1 2 3\nf 4 5 6",
            "self-intersection",
        ),
        (
            "v 0 0 0\nv 1 0 0\nv 0 1 0\nv .1 .1 0\nv .3 .1 0\nv .1 .3 0\nf 1 2 3\nf 4 5 6",
            "self-intersection",
        ),
    ],
)
def test_invalid_obj_diagnostics(tmp_path, body, error):
    path = tmp_path / "bad.obj"
    path.write_text(body)
    with pytest.raises(ValueError, match=error):
        read_mesh(path)


def test_partial_ascii_stl_facet(tmp_path):
    path = tmp_path / "bad.stl"
    path.write_text("solid mesh\nfacet normal 0 0 1\nvertex 0 0 0\nendfacet")
    with pytest.raises(ValueError, match="three vertices"):
        read_mesh(path)


def test_hole_boundary_loops_and_small_coordinates():
    points = [(0, 0), (3, 0), (3, 3), (0, 3), (1, 1), (2, 1), (2, 2), (1, 2)]
    faces = []
    for i in range(4):
        j = (i + 1) % 4
        faces.extend([(i, j, 4 + i), (j, 4 + j, 4 + i)])
    m = Mesh([Vec3(x * 1e-8, y * 1e-8, 0) for x, y in points], faces)
    result = unfold_mesh(m)
    assert any("2 boundary loop" in w for w in result.warnings)
    assert len(result.faces) == 8
