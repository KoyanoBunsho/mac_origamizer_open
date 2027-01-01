"""Streaming SVG and FOLD exports for the periodically repeated surface wrap."""

import json
from contextlib import ExitStack
from xml.sax.saxutils import escape


def _num(v):
    return format(v, ".13g")


def _pattern_paths(segments, n, pitch):
    lines = {k: [] for k in ("U", "M", "V")}
    for kind, u, v in segments:
        if kind in ("U", "M", "V"):
            lines[kind].append(f"M{u.real:.9g},{u.imag:.9g}L{v.real:.9g},{v.imag:.9g}")
    colors = {"U": "#425264", "M": "#b94735", "V": "#3270ad"}
    reverse = {"U": "U", "M": "V", "V": "M"}
    paths, uses = [], []
    for kind, parts in lines.items():
        if not parts:
            continue
        ident = f"p{n}{kind}"
        paths.append(f'<path id="{ident}" data-kind="{kind}" d="{"".join(parts)}"/>')
        uses.append(f'<use xlink:href="#{ident}" stroke="{colors[kind]}"/>')
        uses.append(
            f'<use xlink:href="#{ident}" stroke="{colors[reverse[kind]]}" transform="translate(0 {_num(pitch)}) scale(1 -1)"/>'
        )
    return "<defs>" + "".join(paths) + "</defs>" + "".join(uses)


def _coords(p):
    return [float(_num(a)) for a in p]


def _write_frames(out, index, fi, chart, tile, unit):
    flat = [_coords((z.real * chart.length, z.imag * chart.length)) for z in tile.flat]
    folded = []
    for z in tile.landing:
        p = chart.lift(z)
        folded.append(_coords((p.x, p.y, p.z)))
    frame = {
        "frame_title": f"Strip {index + 1}, mesh face {fi}",
        "frame_classes": ["creasePattern"],
        "frame_attributes": ["2D"],
        "frame_unit": unit,
        "vertices_coords": flat,
        "faces_vertices": tile.faces,
        "edges_vertices": tile.edges,
        "edges_assignment": tile.folds,
        "edges_foldAngle": tile.angles,
        "faces_mo:tuck": tile.flap_faces,
    }
    pose = {
        "frame_parent": 1 + 2 * index,
        "frame_inherit": True,
        "frame_title": "Surface wrap tile, folded",
        "frame_classes": ["foldedForm"],
        "frame_attributes": ["3D"],
        "vertices_coords": folded,
    }
    if index:
        out.write(",")
    out.write(json.dumps(frame, separators=(",", ":"), allow_nan=False))
    out.write(",")
    out.write(json.dumps(pose, separators=(",", ":"), allow_nan=False))


def _dimensions(w, h, unit):
    dims = f'width="1000" height="{_num(1000 * h / w)}"'
    if unit != "unit":
        factor = {"m": 1000, "um": 0.001, "nm": 1e-6}.get(unit, 1)
        suffix = "mm" if unit in ("m", "um", "nm") else unit
        dims = f'width="{_num(w * factor)}{suffix}" height="{_num(h * factor)}{suffix}"'
    return dims


def write_wrap(wrap, svg_path, fold_path, unit="unit"):
    w, h = wrap.width, wrap.height
    dims = _dimensions(w, h, unit)
    columns, rects = [], []
    with ExitStack() as files:
        svg = files.enter_context(open(svg_path, "w", encoding="utf-8"))
        out = (
            files.enter_context(open(fold_path, "w", encoding="utf-8"))
            if fold_path
            else None
        )
        svg.write(
            f'<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" {dims} viewBox="0 0 {_num(w)} {_num(h)}" data-layout="surface-wrap" data-paper-shape="{wrap.shape}" data-paper-width="{_num(w)}" data-paper-height="{_num(h)}" data-paper-unit="{unit}"><title>Surface wrap</title><desc>{escape(" ".join(wrap.warnings))}</desc><defs>\n'
        )
        if out:
            out.write(
                '{"file_spec":1.2,"file_creator":"mac-origamizer-open","file_classes":["multiModel"],"file_title":"Surface wrap — repeating tiles","file_frames":['
            )
        for n, (x, fi, c, layout, tile) in enumerate(wrap.tiles()):
            width, height = layout.width * c.length, c.height
            view_width = _num(layout.width)
            pitch = 2 * height / c.length
            segments = (
                (kind, tile.flat[a], tile.flat[b])
                for (a, b), kind in zip(tile.edges, tile.folds)
            )
            svg.write(
                f'<pattern id="c{n}" x="{_num(x)}" y="0" width="{_num(width)}" height="{_num(2 * height)}" patternUnits="userSpaceOnUse" viewBox="0 0 {view_width} {_num(pitch)}" preserveAspectRatio="none" data-face="{fi}"><g fill="none" stroke="#425264" stroke-width=".006">{_pattern_paths(segments, n, pitch)}<path d="M0 0H{view_width}M0 {_num(pitch / 2)}H{view_width}"/></g></pattern>\n'
            )
            rects.append(
                f'<rect x="{_num(x)}" y="0" width="{_num(width)}" height="{_num(h)}" fill="url(#c{n})"/>'
            )
            if out:
                columns.append(
                    {
                        "x": float(_num(x)),
                        "width": float(_num(width)),
                        "tileHeight": float(_num(height)),
                        "targetFace": fi,
                        "surfacePanel": 0 if layout.site else None,
                        "creaseFrame": 1 + 2 * n,
                        "foldedFrame": 2 + 2 * n,
                    }
                )
                _write_frames(out, n, fi, c, tile, unit)
        svg.write(
            f'</defs><rect width="100%" height="100%" fill="white"/><g transform="translate(0 {_num(h)}) scale(1 -1)">'
        )
        svg.write("\n".join(rects))
        # The junctions bend on actual shared mesh edges; sign depends on layer orientation.
        x = 0.0
        paths = []
        for (fi, _, _), layout in zip(wrap.walk[:-1], wrap.placements):
            x += layout.width * wrap.charts[fi].length
            paths.append(f"M{_num(x)},0V{_num(h)}")
        svg.write(
            f'<path d="{"".join(paths)}" fill="none" stroke="#818690" stroke-width="{_num(min(c.length for c in wrap.charts) * 0.008)}"/></g><rect x="0" y="0" width="{_num(w)}" height="{_num(h)}" fill="none" stroke="#111" stroke-width="{_num(w * 0.0009)}"/></svg>'
        )
        if out:
            meta = {
                "version": 1,
                "shape": wrap.shape,
                "size": _coords((w, h)),
                "unit": unit,
                "placement": "Place each tile at column x. At row k add k*tileHeight to local y for even k, or (k+1)*tileHeight minus local y for odd k. Clip the last row to sheet height. Adjacent tile borders are joined, and only the outer sheet perimeter is free. Folded coordinates repeat without transformation. Mountain and valley assignments reverse in odd rows.",
                "columns": columns,
            }
            out.write('],"mo:surfaceWrap":')
            json.dump(meta, out, separators=(",", ":"), allow_nan=False)
            out.write(',"mo:warnings":')
            json.dump(wrap.warnings, out, ensure_ascii=False)
            out.write("}")
