from __future__ import annotations

import json
from pathlib import Path
from math import isfinite
from xml.sax.saxutils import escape, quoteattr

from .geometry import Vec2, Vec3
from .mesh import paper_boundary
from .unfold import CreaseSegment, Face2D, UnfoldedPattern

SVG_STYLE = {
    "slit": ("#000000", "1.2", "4 4"),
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
    "unassigned": "U",
    "slit": "C",
    "join": "J",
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
    scale = (page_size - 2 * margin) / max(w, h)

    def tx(p: Vec2) -> Vec2:
        return Vec2(margin + (p.x - minx) * scale, margin + (maxy - p.y) * scale)

    return tx, page_size, page_size


def write_svg(
    pattern: UnfoldedPattern, path: str | Path, show_faces: bool = True
) -> None:
    if pattern.tachi:
        _write_tachi_svg(pattern, path, show_faces)
        return
    rectangular = pattern.paper_shape in ("square", "rectangle")
    if rectangular:
        left, bottom, right, top = pattern.bounds()
        w, h = right - left, top - bottom
        scale = 1000 / max(w, h)
        width, height = w * scale, h * scale

        def tx(p):
            return Vec2((p.x - left) * scale, (top - p.y) * scale)

        paper_attrs = (
            f' data-paper-shape="{pattern.paper_shape}" data-paper-width="{w:.12g}"'
            f' data-paper-height="{h:.12g}" data-paper-unit={quoteattr(pattern.unit)}'
        )
        if pattern.unit in ("mm", "cm", "in", "pt"):
            size = f'width="{w:.12g}{pattern.unit}" height="{h:.12g}{pattern.unit}"'
        elif pattern.unit in ("m", "um", "nm"):
            mm = {"m": 1000.0, "um": 0.001, "nm": 0.000001}[pattern.unit]
            size = f'width="{w * mm:.12g}mm" height="{h * mm:.12g}mm"'
        else:
            size = f'width="{width:.12g}" height="{height:.12g}"'
    else:
        tx, width, height = _normalized_transform(pattern)
        height += 60 + 23 * len(pattern.warnings)
        paper_attrs = ""
        size = f'width="{width:.0f}" height="{height:.0f}"'
    out = [
        f'<svg xmlns="http://www.w3.org/2000/svg" {size} viewBox="0 0 {width:.12g} {height:.12g}"{paper_attrs}>',
        '<rect width="100%" height="100%" fill="white"/>',
        "<title>mac-origamizer-open crease pattern</title>",
    ]
    if rectangular:
        description = (
            "The outer four sides are the edges of the uncut paper. "
            + " ".join(pattern.warnings)
        )
        out.append(f"<desc>{escape(description)}</desc>")

    if show_faces:
        out.append('<g fill="rgba(0,0,0,0.025)" stroke="none">')
        for f in pattern.faces:
            pts = " ".join(f"{tx(p).x:.3f},{tx(p).y:.3f}" for p in f.points)
            out.append(f'<polygon points="{pts}"/>')
        out.append("</g>")

    out.append('<g fill="none" stroke-linecap="round">')
    for c in pattern.creases:
        if c.kind == "join":
            continue
        a, b = tx(c.a), tx(c.b)
        color, sw, dash = SVG_STYLE.get(c.kind, SVG_STYLE["flat"])
        dash_attr = "" if dash == "none" else f' stroke-dasharray="{dash}"'
        out.append(
            f'<line x1="{a.x:.3f}" y1="{a.y:.3f}" x2="{b.x:.3f}" y2="{b.y:.3f}" '
            f'stroke="{color}" stroke-width="{sw}"{dash_attr}><title>{escape(c.kind)} edge {c.edge}</title></line>'
        )
    out.append("</g>")

    if not rectangular:
        out.append(
            '<g font-family="-apple-system,BlinkMacSystemFont,Helvetica,Arial,sans-serif" font-size="18">'
        )
        out.append(
            '<text x="30" y="1020">Boundary · dashed black: cut · red: mountain · blue: valley · orange/teal: tuck · gray: flat</text>'
        )
        for i, warning in enumerate(pattern.warnings):
            out.append(f'<text x="30" y="{1050 + 23 * i}">{escape(warning)}</text>')
        out.append("</g>")
    out.append("</svg>")
    Path(path).write_text("\n".join(out), encoding="utf-8")


def _tachi_method(pattern):
    if pattern.crimp_crossings is not None:
        return "tachi-crimp"
    return "tachi" if pattern.folded_vertices is not None else "tachi-map"


def _write_tachi_svg(pattern, path, show_faces):
    """Batch the dense Voronoi network into one path per crease class."""
    tx, width, height = _normalized_transform(pattern)
    folded = pattern.folded_vertices is not None
    method = _tachi_method(pattern)
    title = "Tachi 2010 · " + ("3D pose verified" if folded else "2D study")
    if pattern.crimp_crossings is not None:
        title = "Experimental crimp pose · geometry only"
    notes = pattern.warnings
    page = height + 70 + 21 * len(notes)
    out = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{page}" '
        f'viewBox="0 0 {width} {page}" data-tuck-method="{method}" data-layout="tachi">',
        f"<title>{title}</title>",
        f"<desc>{escape(' '.join(notes))}</desc>",
        '<rect width="100%" height="100%" fill="white"/>',
    ]

    def coord(p):
        q = tx(p)
        return f"{q.x:.8f},{q.y:.8f}"

    rim = paper_boundary([f.points for f in pattern.faces])
    out.append(
        f'<path data-rim="true" fill="white" d="M{"L".join(map(coord, rim))}Z"/>'
    )
    if show_faces:
        paths = [
            "M" + "L".join(map(coord, f.points)) + "Z"
            for f, src in zip(pattern.faces, pattern.surface_sources, strict=True)
            if src is not None
        ]
        out.append(f'<path data-facets="true" fill="#cdddea" d="{"".join(paths)}"/>')
    groups = {}
    for c in pattern.creases:
        if c.kind != "join":
            groups.setdefault(c.kind, []).append(f"M{coord(c.a)}L{coord(c.b)}")
    weight = min(1.1, 48 / len(pattern.creases) ** 0.5)
    for kind in sorted(groups, key=lambda k: k == "boundary"):
        color = SVG_STYLE.get(kind, SVG_STYLE["flat"])[0]
        stroke = 1.6 if kind == "boundary" else weight
        out.append(
            f'<path fill="none" stroke="{color}" stroke-width="{stroke:.4f}" '
            f'data-kind="{kind}" d="{"".join(groups[kind])}"/>'
        )
    out.append(
        '<g font-family="Helvetica,Arial,sans-serif" font-size="15" fill="#223247">'
    )
    out.append(f'<text x="30" y="1010" font-size="19">{title}</text>')
    legend = "Black · boundary     Red / orange · mountain     Blue / teal · valley"
    if show_faces:
        legend += "     Shading · source faces"
    for i, text in enumerate([legend, *notes]):
        out.append(f'<text x="30" y="{1040 + 21 * i}">{escape(text)}</text>')
    out.append("</g></svg>")
    Path(path).write_text("\n".join(out), encoding="utf-8")


def paper_topology(pattern):
    """Join corners only across hinges. Coincident cut boundaries stay separate."""
    corners = {
        (f.face_index, v): (f.face_index, v)
        for f in pattern.faces
        for v in f.vertex_ids
    }

    def root(k):
        while k != corners[k]:
            corners[k] = corners[corners[k]]
            k = corners[k]
        return k

    for c in pattern.creases:
        if len(c.face_ids) == 2:
            a, b = c.face_ids
            for v in c.edge:
                corners[root((a, v))] = root((b, v))
    vertices, face_nodes, roots, by_position = [], [], {}, {}
    lookup = {}
    for f in pattern.faces:
        nodes = []
        for v, p in zip(f.vertex_ids, f.points):
            k = root((f.face_index, v))
            if k not in roots:
                roots[k] = len(vertices)
                vertices.append(p)
            node = roots[k]
            nodes.append(node)
            lookup[f.face_index, p] = node
            by_position.setdefault(p, node)
        face_nodes.append(nodes)

    def node(p, owners):
        if owners and (owners[0], p) in lookup:
            return lookup[owners[0], p]
        if p not in by_position:
            by_position[p] = len(vertices)
            vertices.append(p)
        return by_position[p]

    edges = [[node(c.a, c.face_ids), node(c.b, c.face_ids)] for c in pattern.creases]
    return vertices, face_nodes, edges


def write_fold(pattern: UnfoldedPattern, path: str | Path) -> None:
    vertices, faces, edges = paper_topology(pattern)
    doc = {
        "file_spec": 1.2,
        "file_creator": "mac-origamizer-open",
        "file_classes": ["singleModel"],
        "frame_title": "Crease pattern",
        "frame_classes": ["creasePattern"],
        "frame_attributes": ["2D"],
        "frame_unit": pattern.unit,
        "vertices_coords": [[p.x, p.y] for p in vertices],
        "faces_vertices": faces,
        "edges_vertices": edges,
        "edges_assignment": [FOLD_ASSIGNMENT[c.kind] for c in pattern.creases],
        "edges_foldAngle": [c.angle for c in pattern.creases],
        "edges_mo:kind": [c.kind for c in pattern.creases],
        "edges_mo:source": [c.edge for c in pattern.creases],
        "edges_mo:faceIds": [c.face_ids for c in pattern.creases],
        "faces_mo:id": [f.face_index for f in pattern.faces],
        "faces_mo:vertices": [f.vertex_ids for f in pattern.faces],
        "mo:warnings": pattern.warnings,
    }
    if pattern.tachi:
        doc["mo:tuckMethod"] = _tachi_method(pattern)
        if pattern.crimp_crossings is not None:
            doc["frame_title"] = "Experimental crimp pose · geometry only"
            doc["mo:surfaceCrossings"] = pattern.crimp_crossings
        if pattern.folded_vertices is None:
            doc["frame_title"] = "Tachi 2010 · 2D study before crimp folds"
    if pattern.paper_shape:
        doc["mo:paperShape"] = pattern.paper_shape
    if pattern.surface_sources is not None:
        doc["faces_mo:surface"] = pattern.surface_sources
    if pattern.folded_vertices is not None:
        folded = [None] * len(vertices)
        for f, indices in zip(pattern.faces, faces):
            for node, vid in zip(indices, f.vertex_ids):
                p = pattern.folded_vertices[vid]
                folded[node] = [p.x, p.y, p.z]
        doc["file_frames"] = [
            {
                "frame_parent": 0,
                "frame_inherit": True,
                "frame_title": "Folded geometry",
                "frame_classes": ["foldedForm"],
                "frame_attributes": ["3D"],
                "vertices_coords": folded,
            }
        ]
    indent = None if pattern.crimp_crossings is not None else 2
    Path(path).write_text(
        json.dumps(doc, indent=indent, allow_nan=False), encoding="utf-8"
    )


def read_fold(path: str | Path) -> UnfoldedPattern:
    """Read a 2D triangulated key frame (including older net exports)."""
    doc = json.loads(Path(path).read_text(encoding="utf-8"))

    def rows(key, count, default=None):
        data = doc.get(key, default)
        if not isinstance(data, list) or len(data) != count:
            raise ValueError(f"invalid {key} length")
        return data

    def indices(row, size, limit=None):
        if (
            not isinstance(row, list)
            or len(row) != size
            or any(
                type(i) is not int or i < 0 or limit is not None and i >= limit
                for i in row
            )
        ):
            raise ValueError("invalid FOLD index array")
        return tuple(row)

    def coords(row, size):
        if (
            not isinstance(row, list)
            or len(row) != size
            or not all(type(v) in (float, int) and isfinite(v) for v in row)
        ):
            raise ValueError("invalid FOLD coordinates")
        return row

    if not isinstance(doc, dict) or not all(
        isinstance(doc.get(k), list) and doc[k]
        for k in ("vertices_coords", "faces_vertices", "edges_vertices")
    ):
        raise ValueError("expected a triangulated FOLD key frame")
    pts = [Vec2(*coords(p, 2)) for p in doc["vertices_coords"]]
    face_rows, edge_rows = doc["faces_vertices"], doc["edges_vertices"]
    nf, ne = len(face_rows), len(edge_rows)
    face_ids = rows("faces_mo:id", nf, list(range(nf)))
    indices(face_ids, nf)
    if len(set(face_ids)) != nf:
        raise ValueError("duplicate FOLD face id")
    source = rows("faces_mo:vertices", nf, face_rows)
    faces, adjacency = [], {}
    for fi, row, ids in zip(face_ids, face_rows, source):
        vs = indices(row, 3, len(pts))
        ids = indices(ids, 3)
        a, b, c = (pts[v] for v in vs)
        if (
            len(set(vs)) != 3
            or len(set(ids)) != 3
            or abs((b - a).cross(c - a)) <= 1e-14 * (b - a).norm() * (c - a).norm()
        ):
            raise ValueError("degenerate FOLD face")
        faces.append(Face2D(fi, ids, tuple(pts[i] for i in vs)))
        for j, u in enumerate(vs):
            v = vs[j - 1]
            adjacency.setdefault(tuple(sorted((u, v))), []).append(fi)
    assignments = rows("edges_assignment", ne, ["U"] * ne)
    kinds = {
        "B": "boundary",
        "C": "slit",
        "J": "join",
        "M": "mountain",
        "V": "valley",
        "F": "flat",
        "U": "unassigned",
    }
    if any(not isinstance(k, str) or k not in kinds for k in assignments):
        raise ValueError("unsupported FOLD edge assignment")
    names = rows("edges_mo:kind", ne, [kinds.get(k) for k in assignments])
    owners = rows("edges_mo:faceIds", ne, [None] * ne)
    edges = rows("edges_mo:source", ne, edge_rows)
    angles = rows("edges_foldAngle", ne, [None] * ne)
    unit = doc.get("frame_unit", "unit")
    if not isinstance(unit, str):
        raise ValueError("invalid FOLD frame unit")
    by_id = {f.face_index: f for f in faces}
    creases = []
    for row, name, src, group, angle in zip(edge_rows, names, edges, owners, angles):
        a, b = indices(row, 2, len(pts))
        edge = indices(src, 2)
        if not isinstance(name, str) or name not in FOLD_ASSIGNMENT or a == b:
            raise ValueError("invalid FOLD crease")
        if angle is not None and (
            type(angle) not in (float, int) or not isfinite(angle) or abs(angle) > 180
        ):
            raise ValueError("invalid fold angle")
        if group is None:
            group = adjacency.get(tuple(sorted((a, b))), [])
        if (
            not isinstance(group, list)
            or len(group) > 2
            or any(type(i) is not int or i not in by_id for i in group)
        ):
            raise ValueError("invalid crease incident faces")
        for i in group:
            face = by_id[i]
            if any(v not in face.vertex_ids for v in edge) or {
                face.point_for_vertex(v) for v in edge
            } != {pts[a], pts[b]}:
                raise ValueError("crease source does not match incident face")
        creases.append(CreaseSegment(pts[a], pts[b], name, edge, angle, tuple(group)))
    warnings = doc.get("mo:warnings", [])
    if not isinstance(warnings, list) or not all(isinstance(w, str) for w in warnings):
        raise ValueError("invalid FOLD warnings")
    pattern = UnfoldedPattern(faces, creases, warnings, unit)
    if "mo:paperShape" in doc:
        if doc["mo:paperShape"] not in ("square", "rectangle", "convex"):
            raise ValueError("unknown FOLD paper shape")
        pattern.paper_shape = doc["mo:paperShape"]
    if "faces_mo:surface" in doc:
        sources = rows("faces_mo:surface", nf)
        if any(i is not None and (type(i) is not int or i < 0) for i in sources):
            raise ValueError("invalid FOLD source face")
        pattern.surface_sources = sources
    pattern.molecule_folds = doc.get("mo:tuckMethod") in (
        "tachi",
        "tachi-crimp",
    )
    pattern.tachi = doc.get("mo:tuckMethod") in ("tachi-map", "tachi", "tachi-crimp")
    if doc.get("mo:tuckMethod") == "tachi-crimp":
        crossings = doc.get("mo:surfaceCrossings")
        if not isinstance(crossings, list) or any(
            type(i) is not int or i < 0 or i >= nf for i in crossings
        ):
            raise ValueError("invalid crossing panel indices")
        pattern.crimp_crossings = crossings
    if pattern.tachi and pattern.surface_sources is None:
        raise ValueError("missing Tachi surface indices")
    frames = doc.get("file_frames", [])
    if not isinstance(frames, list) or any(
        not isinstance(frame, dict) for frame in frames
    ):
        raise ValueError("invalid FOLD frames")
    for frame in frames:
        if (
            "foldedForm" in frame.get("frame_classes", [])
            and frame.get("frame_parent") == 0
        ):
            positions = frame.get("vertices_coords", [])
            if len(positions) != len(pts):
                raise ValueError("invalid folded frame vertex count")
            pattern.folded_vertices = {
                vid: Vec3(*coords(positions[node], 3))
                for f, nodes in zip(faces, face_rows)
                for vid, node in zip(f.vertex_ids, nodes)
            }
            break
    if pattern.crimp_crossings is not None and pattern.folded_vertices is None:
        raise ValueError("missing crimp pose")
    return pattern
