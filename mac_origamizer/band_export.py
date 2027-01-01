"""Stream one connected FOLD graph and a zoomable SVG for a long band."""

import json
from contextlib import ExitStack
from shutil import copyfileobj
from tempfile import TemporaryFile
from xml.sax.saxutils import escape

from .wrap_export import _dimensions, _num, _pattern_paths


def _append(stream, rows):
    if rows:
        if stream.tell():
            stream.write(",")
        stream.write(json.dumps(rows, separators=(",", ":"), allow_nan=False)[1:-1])


def _write_fold(path, arrays, meta, notes, unit):
    header = {
        "file_spec": 1.2,
        "file_creator": "mac-origamizer-open",
        "file_classes": ["singleModel"],
        "frame_classes": ["creasePattern"],
        "frame_attributes": ["2D"],
        "frame_unit": unit,
        "mo:paperShape": "rectangle",
        "mo:band": meta,
        "mo:warnings": notes,
    }
    with open(path, "w", encoding="utf-8") as out:
        out.write(json.dumps(header, ensure_ascii=False, allow_nan=False)[:-1])
        for key, stream in arrays.items():
            if key == "folded":
                out.write(
                    ',"file_frames":[{"frame_parent":0,"frame_inherit":true,'
                    '"frame_classes":["foldedForm"],"frame_attributes":["3D"],'
                    '"vertices_coords":['
                )
            else:
                out.write(f',"{key}":[')
            stream.seek(0)
            copyfileobj(stream, out)
            out.write("]")
        out.write("}]}")


def write_band(band, shape, svg_path, fold_path, unit="unit"):
    # FOLD groups the rows by field. Spooling them separately avoids building
    # hundreds of thousands of triangle and crease objects for a large mesh.
    with ExitStack() as files:

        def spool():
            return files.enter_context(TemporaryFile(mode="w+", encoding="utf-8"))

        patterns = spool()
        arrays = {}
        if fold_path:
            for key in (
                "vertices_coords",
                "faces_vertices",
                "faces_mo:surface",
                "edges_vertices",
                "edges_assignment",
                "edges_foldAngle",
                "folded",
            ):
                arrays[key] = spool()
        h = band.height
        columns = []
        left = {}
        offset = 0
        for i, part in enumerate(band.parts()):
            width = part.x + part.width
            columns.append((part.x, part.width))
            if fold_path:
                _append(arrays["vertices_coords"], part.flat)
                _append(arrays["folded"], part.folded)
                _append(arrays["faces_vertices"], part.faces)
                _append(arrays["faces_mo:surface"], part.sources)
                _append(arrays["edges_vertices"], [edge[:2] for edge in part.edges])
                _append(arrays["edges_assignment"], [edge[2] for edge in part.edges])
                _append(arrays["edges_foldAngle"], [edge[3] for edge in part.edges])

            # A column's left border uses IDs issued by the preceding column.
            points = {k: complex(0, y / h) for k, y in left.items()}
            left = {}
            for k, (x, y) in enumerate(part.flat, offset):
                points[k] = complex((x - part.x) / h, y / h)
                if x == width:
                    left[k] = y
            offset += len(part.flat)
            segments = ((kind, points[a], points[b]) for a, b, kind, _ in part.edges)
            paths = _pattern_paths(segments, i, 2.0)
            span = _num(part.width / h)
            patterns.write(
                f'<pattern id="c{i}" x="{_num(part.x)}" y="0" width="{_num(part.width)}" '
                f'height="{_num(2 * h)}" patternUnits="userSpaceOnUse" viewBox="0 0 {span} 2" '
                f'preserveAspectRatio="none" data-face="{part.face}">'
                f'<g fill="none" stroke="#425264" stroke-width=".002">{paths}'
                f'<path d="M0 0H{span}M0 1H{span}"/></g></pattern>\n'
            )

        height = width if shape == "square" else h
        if height < h:
            raise ValueError("正方形の一辺が帯の高さに足りません。")
        notes = [
            *band.mesh.warnings,
            f"全{len(band.mesh.faces):,}面を{len(columns):,}区間でつないだ一枚の帯です。余白は各面に重なります。",
            "180度折りの山谷、層の順序、紙厚と折り手順は未検証です。",
        ]
        meta = {
            "shape": shape,
            "size": [width, height],
            "bandHeight": h,
            "columns": len(columns),
            "sourceFaces": len(band.mesh.faces),
            "foldability": "unverified",
            "flatFolds": "U with 180 degrees denotes a half-turn of undetermined sign.",
        }
        if shape == "square":
            notes.append(
                f"正方形は帯を蛇腹に反復します。完全な帯だけで{int(width / h):,}層になります。FOLDの標準フレームは帯1本分です。"
            )
            meta["repeat"] = (
                "Reflect alternate rows in y, reversing signed fold angles. Join row "
                "boundaries by unassigned 180 degree folds. Trim the last row to size."
            )
        if fold_path:
            _write_fold(fold_path, arrays, meta, notes, unit)
        with open(svg_path, "w", encoding="utf-8") as out:
            w, page = _num(width), _num(height)
            dims = _dimensions(width, height, unit)
            out.write(
                f'<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" '
                f'{dims} viewBox="0 0 {w} {page}" data-layout="continuous-band" '
                f'data-foldability="unverified" data-paper-shape="{shape}" '
                f'data-paper-width="{w}" data-paper-height="{page}" data-paper-unit="{unit}">'
                f"<title>Continuous band</title><desc>{escape(' '.join(notes))}</desc><defs>\n"
            )
            patterns.seek(0)
            copyfileobj(patterns, out)
            out.write(
                f'</defs><rect width="100%" height="100%" fill="white"/><g transform="translate(0 {page}) scale(1 -1)">'
            )
            for i, (x, span) in enumerate(columns):
                out.write(
                    f'<rect x="{_num(x)}" y="0" width="{_num(span)}" height="{page}" fill="url(#c{i})"/>\n'
                )
            out.write(
                f'</g><rect width="{w}" height="{page}" fill="none" stroke="#111" stroke-width="{_num(h * 0.005)}"/></svg>'
            )
        return notes
