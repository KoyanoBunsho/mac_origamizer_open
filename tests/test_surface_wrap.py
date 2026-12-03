import json
from collections import Counter
from math import dist
from pathlib import Path
from xml.etree import ElementTree

import pytest

from mac_origamizer.cli import run
from mac_origamizer.geometry import Vec3
from mac_origamizer.mesh import Mesh, read_mesh, sides
from mac_origamizer.surface_wrap import SurfaceWrap
from mac_origamizer.tuck_volume import _overlap, tuck_depths
from mac_origamizer.wrap_preview import wrap_preview


def folded_seam(frame, positions, x, y):
    flat = frame["vertices_coords"]
    for (a, b), kind in zip(frame["edges_vertices"], frame["edges_assignment"]):
        if kind != "B":
            continue
        (xa, ya), (xb, yb) = flat[a], flat[b]
        if abs(xa - x) > 1e-9 or abs(xb - x) > 1e-9 or abs(yb - ya) < 1e-11:
            continue
        t = (y - ya) / (yb - ya)
        if -1e-9 <= t <= 1 + 1e-9:
            return [s + (d - s) * t for s, d in zip(positions[a], positions[b])]
    raise AssertionError("no folded seam at this height")


@pytest.mark.parametrize("shape", ["square", "rectangle"])
def test_material_covers_each_target_and_stitches_repeated_tiles(tmp_path, shape):
    mesh_file = tmp_path / "bent.obj"
    mesh_file.write_text("v 0 0 0\nv 3 0 0\nv 0 1 0\nv 0 0 2\nf 1 2 3\nf 2 1 4\n")
    svg, fold = tmp_path / "bent.svg", tmp_path / "bent.fold"
    run(
        str(mesh_file),
        str(svg),
        str(fold),
        0,
        paper_shape=shape,
        sheet_method="strip",
        unit="mm",
    )
    mesh = read_mesh(mesh_file)
    doc = json.loads(fold.read_text())
    layout = doc["mo:surfaceWrap"]
    frames = doc["file_frames"]
    w, h = layout["size"]
    assert (w == h) == (shape == "square")
    columns = layout["columns"]
    assert {c["targetFace"] for c in columns} == set(range(len(mesh.faces)))
    root = ElementTree.parse(svg).getroot()
    assert root.get("data-layout") == "surface-wrap" and root.get("width").endswith(
        "mm"
    )
    assert len(root.findall(".//{http://www.w3.org/2000/svg}pattern")) == len(columns)
    x = 0
    seams = []
    for column, preview in zip(columns, wrap_preview(svg)["tiles"], strict=True):
        cp = frames[column["creaseFrame"] - 1]
        pose = frames[column["foldedFrame"] - 1]
        assert pose["frame_parent"] == column["creaseFrame"]
        flat, xyz, faces = (
            cp["vertices_coords"],
            pose["vertices_coords"],
            cp["faces_vertices"],
        )
        assert column["x"] == pytest.approx(x)
        x += column["width"]
        incidence = Counter(tuple(sorted(e)) for face in faces for e in sides(face))
        assert len(flat) - len(incidence) + len(faces) == 1
        area = 0
        for face in faces:
            for i, v in enumerate(face):
                for u in face[:i]:
                    assert dist(xyz[v], xyz[u]) == pytest.approx(
                        dist(flat[v], flat[u]), abs=1e-8
                    )
            area += (
                sum(
                    flat[a][0] * flat[b][1] - flat[b][0] * flat[a][1]
                    for a, b in sides(face)
                )
                / 2
            )
        assert area == pytest.approx(column["width"] * column["tileHeight"])
        assert all(
            incidence[tuple(sorted(e))] == (1 if k == "B" else 2)
            for e, k in zip(cp["edges_vertices"], cp["edges_assignment"])
        )
        verts = [mesh.vertices[i] for i in mesh.faces[column["targetFace"]]]
        diameter = max((a - b).norm() for a, b in sides(verts))
        assert preview["viewWidth"] * diameter == pytest.approx(column["width"])
        surface = faces[column["surfacePanel"]]
        for p in verts:
            assert min(dist((p.x, p.y, p.z), xyz[v]) for v in surface) < 1e-8
        a, b, c = verts
        normal = (b - a).cross(c - a).normalized()
        depths = [(Vec3(*p) - a).dot(normal) for p in xyz]
        assert max(depths) < 1e-8 and min(depths) < -1e-6
        assert any(cp["faces_mo:tuck"]) and not all(cp["faces_mo:tuck"])
        assert {"M", "V"} & set(cp["edges_assignment"])
        assert "C" not in cp["edges_assignment"]
        seams.append((cp, xyz))
    assert x == pytest.approx(w)
    for y in (0, h / 19, h / 3, h - 1e-6, h):
        positions = []
        for i, (column, (cp, xyz)) in enumerate(zip(columns, seams)):
            pitch = column["tileHeight"]
            local = pitch - abs(y % (2 * pitch) - pitch)
            positions.append(folded_seam(cp, xyz, 0 if i else column["width"], local))
        assert positions[0] == pytest.approx(positions[1], abs=1e-8)


def test_full_edge_connects_different_repeat_heights(tmp_path):
    path = tmp_path / "unequal.obj"
    path.write_text("v 0 0 0\nv 1 0 0\nv 0.5 0.4 0\nv 0 0 4\nf 1 2 3\nf 2 1 4\n")
    cp_path = tmp_path / "unequal.fold"
    run(str(path), str(tmp_path / "unequal.svg"), str(cp_path), 0, sheet_method="strip")
    doc = json.loads(cp_path.read_text())
    first, second = doc["mo:surfaceWrap"]["columns"]
    short, tall = first["tileHeight"], second["tileHeight"]
    assert tall > short
    # The shared edge (length 1) is the longest edge of the smaller face.
    # In each of its repeated rows the central unit-length run covers it all.
    slack = (short - 1) / 2
    for k in range(round(tall / short)):
        ends = []
        for offset in (slack, slack + 0.5, slack + 1):
            y = k * short + offset
            points = []
            for column, x in ((first, first["width"]), (second, 0)):
                h = column["tileHeight"]
                cp = doc["file_frames"][column["creaseFrame"] - 1]
                pose = doc["file_frames"][column["foldedFrame"] - 1]
                local = h - abs(y % (2 * h) - h)
                points.append(folded_seam(cp, pose["vertices_coords"], x, local))
            assert points[0] == pytest.approx(points[1], abs=1e-8)
            ends.append(points[0])
        assert sorted(ends, key=lambda p: p[0]) == [
            pytest.approx((x, 0, 0), abs=1e-8) for x in (0, 0.5, 1)
        ]


def test_transit_strips_and_scale_invariant_stock():
    points = [
        Vec3(x, y, 0) for x, y in ((0, 0), (1, 0), (0, 1), (0, -1), (1, 1), (-1, 0))
    ]
    faces = [(0, 1, 2), (1, 0, 3), (2, 1, 4), (0, 2, 5)]
    wrap = SurfaceWrap(Mesh(points, faces), 0, "square")
    assert len(wrap.walk) > len(faces)
    sites = [i for _, i, _, layout, _ in wrap.tiles() if layout.site]
    assert sorted(sites) == list(range(len(faces)))
    old_width = sum(3.5 * wrap.charts[i].length for i, _, _ in wrap.walk)
    assert wrap.width < old_width / 2
    scaled = SurfaceWrap(Mesh([v * 3.7 for v in points], faces), 0, "square")
    assert scaled.width == pytest.approx(3.7 * wrap.width)


def test_single_triangle_is_whole_after_square_clipping():
    mesh = Mesh([Vec3(0, 0, 0), Vec3(4, 0, 0), Vec3(1, 1, 0)], [(0, 1, 2)])
    wrap = SurfaceWrap(mesh, 0, "square")
    [(x, _, chart, layout, tile)] = list(wrap.tiles())
    assert x == 0 and wrap.width == wrap.height
    assert layout.width * chart.length == pytest.approx(wrap.width)
    for v in tile.faces[0]:
        p = tile.flat[v] * chart.length
        assert -1e-9 <= p.real <= wrap.width + 1e-9
        assert -1e-9 <= p.imag <= wrap.height + 1e-9


def test_nearby_faces_shorten_tuck_depths():
    # Two facing triangles leave only a narrow space on their reverse sides.
    points = [Vec3(x, y, z) for z in (0, -0.012) for x, y in ((0, 0), (2, 0), (0, 1))]
    mesh = Mesh(points, [(0, 1, 2), (3, 5, 4)])
    depths = tuck_depths(mesh)
    assert sum(depths) <= 0.012
    a, b, c = points[:3]
    e, f, g = points[3:]
    assert not _overlap(
        (a, b, c, (a + b + c) * (1 / 3) - Vec3(0, 0, depths[0])),
        (e, f, g, (e + f + g) * (1 / 3) + Vec3(0, 0, depths[1])),
        1e-12,
    )
    with pytest.raises(ValueError, match="disconnected"):
        SurfaceWrap(mesh, 0, "square")


def test_bunny_paper_size_and_coverage():
    p = Path(__file__).parents[1] / "mac_origamizer" / "static" / "bunny.obj"
    mesh = read_mesh(p)
    wrap = SurfaceWrap(mesh, 0, "square")
    walk = wrap.walk
    assert len(mesh.faces) == 4968
    sites = [i for (i, _, _), p in zip(walk, wrap.placements) if p.site]
    assert sorted(sites) == list(range(len(mesh.faces)))
    # Same input units and root as the 136.793-unit fixed-width layout.
    assert wrap.width == wrap.height < 40
    for (a, _, exit_edge), (b, entry_edge, _) in zip(walk, walk[1:]):
        assert (
            set(mesh.faces[a]).intersection(mesh.faces[b])
            == set(exit_edge)
            == set(entry_edge)
        )
