import json
from collections import Counter
from math import dist, fsum
from pathlib import Path
from xml.etree import ElementTree

import pytest

from mac_origamizer.band import Band
from mac_origamizer.cli import run
from mac_origamizer.exporters import read_fold
from mac_origamizer.mesh import read_mesh, sides
from mac_origamizer.single_sheet import _check_crease_pose
from mac_origamizer.wrap_preview import wrap_preview, wrap_preview_url


ROOT = Path(__file__).parents[1]
BUNNY = ROOT / "mac_origamizer/static/bunny.obj"


@pytest.mark.parametrize("shape", ["square", "rectangle"])
def test_one_welded_graph_even_across_revisited_faces(tmp_path, shape):
    path = tmp_path / "star.obj"
    # The central face must be visited twice, across non-coplanar hinges.
    path.write_text(
        "v 0 0 0\nv 1 0 0\nv 0 1 0\nv 0 -1 1\nv 1 1 -1\nv -1 0 1\n"
        "f 1 2 3\nf 2 1 4\nf 3 2 5\nf 1 3 6\n"
    )
    svg, fold, notes = run(
        str(path),
        tmp_path / "star.svg",
        tmp_path / "star.fold",
        0,
        sheet_method="band",
        paper_shape=shape,
        unit="mm",
    )
    assert any("180度" in note for note in notes)
    pattern = read_fold(fold)
    _check_crease_pose(pattern)
    doc = json.loads(fold.read_text())
    assert doc["file_classes"] == ["singleModel"] and len(doc["file_frames"]) == 1
    assert doc["frame_unit"] == "mm"
    meta = doc["mo:band"]
    assert meta["columns"] > len(read_mesh(path).faces)
    assert meta["foldability"] == "unverified"
    assert ("repeat" in meta) == (shape == "square")
    assert doc["mo:paperShape"] == "rectangle"
    assert set(doc["faces_mo:surface"]) == {None, 0, 1, 2, 3}
    flat = doc["vertices_coords"]
    folded = doc["file_frames"][0]["vertices_coords"]
    width, height = meta["size"][0], meta["bandHeight"]
    assert pattern.bounds() == pytest.approx((0, 0, width, height))
    inc = Counter(
        tuple(sorted(edge)) for tri in doc["faces_vertices"] for edge in sides(tri)
    )
    assert len(flat) - len(inc) + len(doc["faces_vertices"]) == 1
    assert {"M", "V", "U"} <= set(doc["edges_assignment"]) <= {"M", "V", "U", "J", "B"}
    perimeter = []
    for edge, kind, angle in zip(
        doc["edges_vertices"],
        doc["edges_assignment"],
        doc["edges_foldAngle"],
        strict=True,
    ):
        a, b = edge
        assert inc.pop(tuple(sorted(edge))) == (1 if kind == "B" else 2)
        length = dist(flat[a], flat[b])
        assert length == pytest.approx(dist(folded[a], folded[b]), abs=1e-9)
        if kind == "B":
            perimeter.append(length)
            assert any(
                flat[a][i] == flat[b][i] in (0, limit)
                for i, limit in enumerate((width, height))
            )
        if kind == "U":
            assert angle == 180
    assert not inc
    assert fsum(perimeter) == pytest.approx(2 * (width + height))
    assert wrap_preview_url(svg) == "/api/wrap/star"
    preview = wrap_preview(svg)
    assert preview["band"] and len(preview["tiles"]) == meta["columns"]
    assert preview["paperSize"] == pytest.approx(meta["size"])
    paths = wrap_preview(svg, 1)
    assert any("dx" in p for p in paths) and any("dx" not in p for p in paths)
    assert ElementTree.parse(svg).getroot().get("data-layout") == "continuous-band"


def test_band_preserves_existing_output_on_failure(tmp_path):
    source = tmp_path / "two.obj"
    source.write_text(
        "v 0 0 0\nv 1 0 0\nv 0 1 0\nv 2 0 0\nv 3 0 0\nv 2 1 0\nf 1 2 3\nf 4 5 6\n"
    )
    svg = tmp_path / "two.svg"
    svg.write_text("previous")
    with pytest.raises(ValueError, match="disconnected"):
        run(str(source), svg, None, 0, sheet_method="band")
    assert svg.read_text() == "previous"
    with pytest.raises(ValueError, match="帯状"):
        run(str(source), svg, None, 0, sheet_method="band", fixed_cuts=[(0, 1)])


def test_bunny_band_includes_every_original_face():
    mesh = read_mesh(BUNNY)
    band = Band(mesh)
    sources = set()
    nvertices = nfaces = nedges = 0
    x = 0.0
    for part in band.parts():
        assert part.x == x
        x += part.width
        nvertices += len(part.flat)
        nfaces += len(part.faces)
        nedges += len(part.edges)
        assert all(0 <= v < nvertices for face in part.faces for v in face)
        sources.update(i for i in part.sources if i is not None)
    assert sources == set(range(4968))
    assert nvertices - nedges + nfaces == 1
    assert x < 39 and band.height < 0.011
