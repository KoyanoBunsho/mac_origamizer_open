"""Build a self-contained comparison of the crimp pose and the original Bunny."""

import argparse
import base64
import gzip
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from mac_origamizer.exporters import read_fold, write_svg, _normalized_transform
from mac_origamizer.geometry import Vec2
from mac_origamizer.mesh import read_mesh
from scripts.verify_bunny import ROOT, margins, minimum_square


def square_overlay(xy, transform):
    hull, side, angle = minimum_square(xy)
    _, cells = margins(hull)
    c, s = np.cos(angle), np.sin(angle)
    rotation = np.array([[c, -s], [s, c]])
    points = xy @ rotation
    center = ((points.min(axis=0) + points.max(axis=0)) / 2) @ rotation.T
    p = transform(Vec2(*center))
    length = (transform(Vec2(side, 0)) - transform(Vec2(0, 0))).norm()
    lines = []
    for cell in cells[1:]:
        path = "L".join(
            f"{(pt.paper.x - 0.5) * length:.5f},{(0.5 - pt.paper.y) * length:.5f}"
            for pt in cell
        )
        lines.append("M" + path + "Z")
    return dict(center=[p.x, p.y], side=length, angle=angle, lines="".join(lines))


def build(fold):
    pattern = read_fold(fold)
    mesh = read_mesh(ROOT / "mac_origamizer/static/bunny.obj")
    if pattern.crimp_crossings is None or [
        s for s in pattern.surface_sources if s is not None
    ] != list(range(len(mesh.faces))):
        raise ValueError("Expected a Bunny tachi-crimp export")
    transform, _, _ = _normalized_transform(pattern)

    def xy(p):
        v = transform(p)
        return [v.x, v.y]

    def xyz(p):
        return [p.x, p.y, p.z]

    for f, src in zip(pattern.faces, pattern.surface_sources, strict=True):
        if src is not None and any(
            (pattern.folded_vertices[v] - mesh.vertices[u]).norm() > 1e-10
            for u, v in zip(mesh.faces[src], f.vertex_ids, strict=True)
        ):
            raise ValueError("Crimp frame does not match Bunny")
    hits = [pattern.faces[i] for i in pattern.crimp_crossings]
    faults = dict(
        xyz=[[xyz(pattern.folded_vertices[v]) for v in f.vertex_ids] for f in hits],
        xy=[[xy(p) for p in f.points] for f in hits],
    )
    # Preserve the stored order of boundary supports for deterministic fold selection.
    coords = np.array(
        list(dict.fromkeys((p.x, p.y) for f in pattern.faces for p in f.points))
    )
    square = square_overlay(coords, transform)

    def dump(data):
        return json.dumps(data, separators=(",", ":"), allow_nan=False)

    with TemporaryDirectory() as temp:
        svg = Path(temp) / "diagram.svg"
        write_svg(pattern, svg)
        drawing = svg.read_text()
    html = Path(__file__).with_suffix(".html").read_text(encoding="utf-8")
    return (
        html.replace("__CROSSINGS__", f"{len(hits):,}")
        .replace("__EDGES__", f"{len(pattern.creases):,}")
        .replace("__MESH__", dump(dict(v=list(map(xyz, mesh.vertices)), f=mesh.faces)))
        .replace("__FAULTS__", dump(faults))
        .replace("__SQUARE__", dump(square))
        .replace("__SVG__", drawing)
        .replace(
            "__FOLD__",
            base64.b64encode(
                gzip.compress(fold.read_bytes(), compresslevel=6, mtime=0)
            ).decode(),
        )
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fold", type=Path)
    path = parser.parse_args().fold
    if path.suffix != ".fold":
        parser.error("expected a .fold file")
    path.with_suffix(".html").write_text(build(path), encoding="utf-8")
