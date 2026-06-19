from __future__ import annotations

import json
from pathlib import Path
from typing import Iterable

from .geometry import Vec2
from .unfold import CreaseSegment, UnfoldedPattern

SVG_STYLE = {
    "boundary": ("#000000", "2.0", "none"),
    "cut": ("#000000", "1.2", "4 4"),
    "molecule": ("#2f8f6b", "1.0", "2 4"),
    "vertex_molecule": ("#7a8f2f", "1.0", "2 4"),
    "mountain": ("#d22", "1.4", "8 4 2 4"),
    "tuck_mountain": ("#d66a00", "1.2", "8 4 2 4"),
    "valley": ("#2276d2", "1.4", "3 5"),
    "tuck_valley": ("#00a2c7", "1.4", "3 5"),
    "flat": ("#888888", "1.0", "2 3"),
}

FOLD_ASSIGNMENT = {
    "boundary": "B",
    "cut": "B",
    "molecule": "F",
    "vertex_molecule": "F",
    "mountain": "M",
    "tuck_mountain": "M",
    "valley": "V",
    "tuck_valley": "V",
    "flat": "F",
}


def _normalized_transform(
    pattern: UnfoldedPattern, page_size: float = 1000.0, margin: float = 30.0
):
    minx, miny, maxx, maxy = pattern.bounds()
    w, h = maxx - minx, maxy - miny
    scale = (page_size - 2 * margin) / max(w, h, 1e-9)

    def tx(p: Vec2) -> Vec2:
        return Vec2(margin + (p.x - minx) * scale, margin + (maxy - p.y) * scale)

    return tx, page_size, page_size


def write_svg(
    pattern: UnfoldedPattern, path: str | Path, show_faces: bool = True
) -> None:
    tx, width, height = _normalized_transform(pattern)
    out = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width:.0f}" height="{height:.0f}" viewBox="0 0 {width:.0f} {height:.0f}">',
        '<rect width="100%" height="100%" fill="white"/>',
        "<title>mac-origamizer-open crease pattern</title>",
    ]

    if show_faces:
        out.append('<g fill="rgba(0,0,0,0.025)" stroke="none">')
        for f in pattern.faces:
            pts = " ".join(f"{tx(p).x:.3f},{tx(p).y:.3f}" for p in f.points)
            out.append(f'<polygon points="{pts}"/>')
        out.append("</g>")

    out.append('<g fill="none" stroke-linecap="round">')
    for c in pattern.creases:
        a, b = tx(c.a), tx(c.b)
        color, sw, dash = SVG_STYLE.get(c.kind, SVG_STYLE["flat"])
        dash_attr = "" if dash == "none" else f' stroke-dasharray="{dash}"'
        out.append(
            f'<line x1="{a.x:.3f}" y1="{a.y:.3f}" x2="{b.x:.3f}" y2="{b.y:.3f}" '
            f'stroke="{color}" stroke-width="{sw}"{dash_attr}><title>{c.kind} edge {c.edge}</title></line>'
        )
    out.append("</g>")

    out.append(
        '<g font-family="-apple-system,BlinkMacSystemFont,Helvetica,Arial,sans-serif" font-size="18">'
    )
    out.append(
        '<text x="30" y="970">black solid: boundary · black dashed: cut · red: mountain · blue: valley · teal: experimental tuck molecule · gray: flat</text>'
    )
    if pattern.warnings:
        out.append(
            f'<text x="30" y="940">Warnings: {"; ".join(pattern.warnings)}</text>'
        )
    out.append("</g>")
    out.append("</svg>")
    Path(path).write_text("\n".join(out), encoding="utf-8")


def _dedupe_vertices(
    points: Iterable[Vec2], ndigits: int = 8
) -> tuple[list[Vec2], dict[tuple[float, float], int]]:
    verts: list[Vec2] = []
    index: dict[tuple[float, float], int] = {}
    for p in points:
        key = (round(p.x, ndigits), round(p.y, ndigits))
        if key not in index:
            index[key] = len(verts)
            verts.append(p)
    return verts, index


def write_fold(pattern: UnfoldedPattern, path: str | Path) -> None:
    all_points = [p for f in pattern.faces for p in f.points]
    vertices, idx = _dedupe_vertices(all_points)

    faces_vertices = []
    for f in pattern.faces:
        faces_vertices.append([idx[(round(p.x, 8), round(p.y, 8))] for p in f.points])

    edges_vertices = []
    edges_assignment = []
    seen = set()
    for c in pattern.creases:
        a = idx.setdefault((round(c.a.x, 8), round(c.a.y, 8)), len(vertices))
        if a == len(vertices):
            vertices.append(c.a)
        b = idx.setdefault((round(c.b.x, 8), round(c.b.y, 8)), len(vertices))
        if b == len(vertices):
            vertices.append(c.b)
        key = tuple(sorted((a, b))) + (FOLD_ASSIGNMENT.get(c.kind, "U"),)
        if key in seen:
            continue
        seen.add(key)
        edges_vertices.append([a, b])
        edges_assignment.append(FOLD_ASSIGNMENT.get(c.kind, "U"))

    doc = {
        "file_spec": 1.1,
        "file_creator": "mac-origamizer-open 0.1.0",
        "file_title": "Origamizer-inspired unfolded pattern",
        "file_classes": ["singleModel"],
        "frame_classes": ["creasePattern"],
        "vertices_coords": [[p.x, p.y] for p in vertices],
        "edges_vertices": edges_vertices,
        "edges_assignment": edges_assignment,
        "faces_vertices": faces_vertices,
    }
    Path(path).write_text(
        json.dumps(doc, ensure_ascii=False, indent=2), encoding="utf-8"
    )
