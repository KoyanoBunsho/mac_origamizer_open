"""Complete pockets of a net with isometric, inward-folded triangular gussets."""

from __future__ import annotations

from collections import defaultdict, deque
from math import cos, degrees, isfinite, radians, sin, sqrt

from .exporters import paper_topology
from .geometry import (
    Vec2,
    Vec3,
    polygon_area_2d,
    face_normal,
    intersect_mesh_faces,
    signed_dihedral,
    triangles_overlap,
)
from .mesh import sides, paper_boundary as _boundary
from .paper import rectangular_paper
from .unfold import CreaseSegment, Face2D, UnfoldedPattern, unfold_mesh


def _folded_bisectors(o, p, q, cosine, inward):
    """Unit directions making the same angle with both folded boundary rays."""
    u, v = (p - o).normalized(), (q - o).normalized()
    mean = (u + v) * 0.5
    length = mean.norm()
    if length < cosine - 1e-10 or length < 1e-12:
        return []
    along = mean.normalized()
    axis = u.cross(v)
    if axis.norm() < 1e-9:
        axis = inward - along * along.dot(inward)
        if axis.norm() < 1e-12:
            other = Vec3(1, 0, 0) if abs(u.x) < 0.8 else Vec3(0, 1, 0)
            axis = along.cross(other)
    axis = axis.normalized()
    if axis.dot(inward) < 0:
        axis = axis * -1
    x = min(1.0, cosine / length)
    y = sqrt(max(0.0, 1 - x * x))
    return [along * x + axis * y, along * x - axis * y]


def _transverse(a, b, tol):
    def straddles(tri, other):
        n = (tri[1] - tri[0]).cross(tri[2] - tri[0]).normalized()
        heights = [n.dot(p - tri[0]) for p in other]
        return min(heights) < -tol and max(heights) > tol

    return (
        straddles(a, b)
        and straddles(b, a)
        and intersect_mesh_faces(a, b, set(a).intersection(b))
    )


def _check_tuck_crossings(folded, panels, sources, tol):
    # Mirror pairs often occupy exactly the same triangle. Sweep the distinct
    # folded triangles along x before applying the transverse-intersection test.
    unique = {}
    for nodes, source in zip(panels, sources, strict=True):
        tri = tuple(folded[i] for i in nodes)
        key = frozenset(tri)
        if key not in unique or source is None:
            unique[key] = (tri, source is None)
    boxes = []
    for tri, tuck in unique.values():
        xs, ys, zs = zip(*[(p.x, p.y, p.z) for p in tri])
        boxes.append((min(xs), max(xs), min(ys), max(ys), min(zs), max(zs), tri, tuck))
    active = []
    for box in sorted(boxes, key=lambda box: box[0]):
        x, _, y, yy, z, zz, tri, tuck = box
        active = [b for b in active if b[1] >= x - tol]
        for _, _, by, byy, bz, bzz, other, other_tuck in active:
            if (
                not (tuck or other_tuck)
                or yy < by - tol
                or byy < y - tol
                or zz < bz - tol
                or bzz < z - tol
            ):
                continue
            if _transverse(tri, other, tol):
                raise ValueError("folded edge pleat crosses another panel")
        active.append(box)


def _insert_edge_pleat(mesh, net, flat, panels, folded, sources, edge, width):
    """Separate two subtrees and insert a rectangular, reflection-symmetric tuck."""
    hinges = [c for c in net.creases if len(c.face_ids) == 2]
    cut = next((c for c in hinges if c.edge == edge), None)
    if cut is None:
        raise ValueError(f"edge {edge} must be a hinge in the candidate")
    adj = defaultdict(list)
    for c in hinges:
        if c is not cut:
            i, j = c.face_ids
            adj[i].append(j)
            adj[j].append(i)
    parent, child = cut.face_ids
    moving = set()
    stack = [child]
    while stack:
        i = stack.pop()
        if i not in moving:
            moving.add(i)
            stack.extend(adj[i])
    affected = {node for i in moving for node in panels[i]}
    # Orient the strip boundary opposite to the parent triangle.
    face = net.faces[parent]
    u, v = edge
    if (u, v) in sides(face.vertex_ids):
        u, v = v, u
    a, b = (panels[parent][face.vertex_ids.index(i)] for i in (u, v))
    along = (flat[b] - flat[a]).normalized()
    shift = Vec2(-along.y, along.x) * width
    target_shift = (
        face_normal(mesh.vertices, mesh.faces[parent])
        + face_normal(mesh.vertices, mesh.faces[child])
    ).normalized() * (-width / 2)
    duplicate = {}
    for old in (a, b):
        duplicate[old] = len(flat)
        flat.append(flat[old] + shift)
        folded.append(folded[old])
    for i in affected - {a, b}:
        flat[i] = flat[i] + shift
    for i in moving:
        panels[i] = [duplicate.get(node, node) for node in panels[i]]
    mid = []
    for old in (a, b):
        mid.append(len(flat))
        flat.append(flat[old] + shift * 0.5)
        folded.append(folded[old] + target_shift)
    x, y = mid
    aa, bb = duplicate[a], duplicate[b]
    panels.extend(([a, b, y], [a, y, x], [x, y, bb], [x, bb, aa]))
    sources.extend([None] * 4)
    for i, face in enumerate(panels):
        tri = [flat[v] for v in face]
        if any(
            triangles_overlap(tri, [flat[v] for v in other]) for other in panels[:i]
        ):
            raise ValueError("edge pleat overlaps another panel")


def _complete(mesh, pattern, pleat=None):
    flat, panels, _ = paper_topology(pattern)
    folded = [None] * len(flat)
    for f, nodes in zip(pattern.faces, panels):
        for i, v in zip(nodes, f.vertex_ids):
            folded[i] = mesh.vertices[v]
    sources = [f.face_index for f in pattern.faces]
    if pleat:
        _insert_edge_pleat(mesh, pattern, flat, panels, folded, sources, *pleat)
    return _finish_sheet(
        mesh, flat, panels, folded, sources, pattern.warnings, check_tucks=bool(pleat)
    )


def _finish_sheet(
    mesh, flat, panels, folded, sources, warnings, *, check_tucks, flat_angles=None
):
    loop = _boundary(panels)
    target_vertices = [
        mesh.vertices[v] for v in sorted({v for face in mesh.faces for v in face})
    ]
    center = sum(target_vertices, Vec3(0, 0, 0)) * (1 / len(target_vertices))
    span = max(
        max(p.x for p in flat) - min(p.x for p in flat),
        max(p.y for p in flat) - min(p.y for p in flat),
    )
    tol = span * 1e-10
    # A folded convex sheet is distance non-increasing between any two points.
    for j, b in enumerate(loop):
        for a in loop[:j]:
            if (folded[a] - folded[b]).norm() > (flat[a] - flat[b]).norm() + tol:
                raise ValueError("boundary vertices would have to stretch the sheet")
    normals = [face_normal(mesh.vertices, f) for f in mesh.faces]
    planes = [(mesh.vertices[f[0]], n) for f, n in zip(mesh.faces, normals)]
    closed = all(len(fs) == 2 for fs in mesh.edge_to_faces().values())
    convex = closed and all(
        all(n.dot(p - origin) <= tol for p in target_vertices) for origin, n in planes
    )

    if check_tucks:
        if convex and any(
            n.dot(p - origin) > tol for p in folded for origin, n in planes
        ):
            raise ValueError("folded edge pleat leaves the target")
        _check_tuck_crossings(folded, panels, sources, tol)

    # Preserve each sewn face as one triangle. Each added ear consists of two
    # congruent-in-3D panels with a common angle bisector on the flat sheet.
    for _ in range(4 * len(loop) + 1):
        reflex = []
        for j, o in enumerate(loop):
            a, b = loop[j - 1], loop[(j + 1) % len(loop)]
            u, v = flat[a] - flat[o], flat[b] - flat[o]
            if u.norm() < tol or v.norm() < tol:
                raise ValueError("coincident corners on paper boundary")
            cross = u.cross(v)
            if cross > tol * min(u.norm(), v.norm()):
                reflex.append((cross, j, o, a, b))
            elif u.dot(v) > 0 and abs(cross) <= tol * min(u.norm(), v.norm()):
                raise ValueError("slit with coincident sides on paper boundary")
        if not reflex:
            break
        for _, j, o, a, b in sorted(reflex):
            u, v = flat[a] - flat[o], flat[b] - flat[o]
            la, lb = u.norm(), v.norm()
            mid = flat[a] + (flat[b] - flat[a]) * (la / (la + lb))
            d = (mid - flat[o]).norm()
            if d < tol:
                continue
            ear = [flat[o], flat[a], flat[b]]
            if any(triangles_overlap(ear, [flat[i] for i in f]) for f in panels):
                continue
            # Reject ears whose chord would touch a third boundary vertex.
            chord = flat[b] - flat[a]
            if any(
                abs(chord.cross(flat[i] - flat[a])) <= tol * chord.norm()
                and (flat[i] - flat[a]).dot(flat[i] - flat[b]) <= 0
                for i in loop
                if i not in (o, a, b)
            ):
                continue
            cosine = (mid - flat[o]).dot(u) / (d * la)
            inward = center - folded[o]
            directions = _folded_bisectors(
                folded[o], folded[a], folded[b], cosine, inward
            )
            for direction in directions:
                target = folded[o] + direction * d
                if convex and any(n.dot(target - origin) > tol for origin, n in planes):
                    continue
                new = [[folded[o], folded[a], target], [folded[o], target, folded[b]]]
                if any(
                    _transverse(tri, [folded[i] for i in f], tol)
                    for tri in new
                    for f in panels
                ):
                    continue
                break
            else:
                continue
            k = len(flat)
            flat.append(mid)
            folded.append(target)
            panels.extend(([o, a, k], [o, k, b]))
            sources.extend((None, None))
            loop[j] = k
            break
        else:
            raise ValueError("no inward, isometric tuck fits the remaining pocket")
    else:
        raise ValueError("convex paper boundary could not be closed")
    boundary = [flat[i] for i in _boundary(panels)]
    # A simple convex sheet lies to the left of every directed boundary edge.
    # Comparing areas also excludes repeated circuits and gaps in the tiling.
    for a, b in sides(boundary):
        if any((b - a).cross(p - a) < -tol * (b - a).norm() for p in flat):
            raise ValueError("paper boundary is not convex")
    paper_area = polygon_area_2d(boundary)
    panel_area = sum(polygon_area_2d([flat[i] for i in f]) for f in panels)
    if paper_area <= 0 or abs(paper_area - panel_area) > tol * span:
        raise ValueError("panels do not tile the paper")
    warnings = warnings.copy()
    if not convex:
        warnings.append("Tuck containment is verified only for closed convex targets.")
    return _assemble_sheet(flat, panels, folded, sources, warnings, tol, flat_angles)


def _assemble_sheet(flat, panels, folded, sources, warnings, tol, flat_angles):
    """Check panel isometry and topology, then compute signed fold angles."""
    incidence = defaultdict(list)
    faces = []
    for fi, nodes in enumerate(panels):
        pts = tuple(flat[i] for i in nodes)
        faces.append(Face2D(fi, tuple(nodes), pts))
        for a, b in sides(nodes):
            if (
                abs((flat[a] - flat[b]).norm() - (folded[a] - folded[b]).norm())
                > tol * 10
            ):
                raise ValueError("tuck panel fails folded length check")
            incidence[min(a, b), max(a, b)].append(fi)
    used = {v for panel in panels for v in panel}
    if len(used) - len(incidence) + len(panels) != 1 or any(
        len(fs) > 2 for fs in incidence.values()
    ):
        raise ValueError("paper panels do not form a disk")
    creases = []
    for edge, fs in incidence.items():
        angle = 0.0
        kind = "boundary"
        if len(fs) == 2:
            i, j = fs
            angle = -degrees(signed_dihedral(folded, panels[i], panels[j], edge))
            tuck = sources[i] is None or sources[j] is None
            if abs(angle) < 1e-7:
                angle, kind = (
                    0.0,
                    "join" if flat_angles is not None and tuck else "flat",
                )
            else:
                if abs(abs(angle) - 180) < 1e-7:
                    angle = (flat_angles or {}).get(edge) or (
                        180.0 if sources[i] is None and sources[j] is None else -180.0
                    )
                kind = ("tuck_" if tuck else "") + (
                    "mountain" if angle < 0 else "valley"
                )
        a, b = edge
        creases.append(CreaseSegment(flat[a], flat[b], kind, edge, angle, tuple(fs)))
    return UnfoldedPattern(
        faces,
        creases,
        warnings,
        folded_vertices=dict(enumerate(folded)),
        surface_sources=sources,
    )


def _check_crease_pose(pattern):
    """Reconstruct every triangle from paper coordinates and signed hinge angles.

    Only the root triangle uses target coordinates to align the rigid frame.
    Each other hinge must give the same pose, even around cycles.
    """
    faces, target = pattern.faces, pattern.folded_vertices
    root = max(faces, key=lambda f: polygon_area_2d(f.points))
    a, b, c = root.vertex_ids
    normal = (target[b] - target[a]).cross(target[c] - target[a]).normalized()
    direction = (root.points[1] - root.points[0]).normalized()
    axis = (target[b] - target[a]).normalized()
    horizontal = axis * direction.x - normal.cross(axis) * direction.y
    frames = {root.face_index: (normal, horizontal)}
    positions = {v: target[v] for v in root.vertex_ids}
    xmin, ymin, xmax, ymax = pattern.bounds()
    tol = 1e-7 * max(xmax - xmin, ymax - ymin)
    for a, b in sides(root.vertex_ids):
        length = (root.point_for_vertex(b) - root.point_for_vertex(a)).norm()
        if abs((positions[b] - positions[a]).norm() - length) > tol:
            raise ValueError("root panel changes length")
    neighbors = defaultdict(list)
    for crease in pattern.creases:
        if len(crease.face_ids) == 2:
            i, j = crease.face_ids
            if crease.angle is None or not isfinite(crease.angle):
                raise ValueError("missing fold angle at an interior hinge")
            neighbors[i].append((j, crease))
            neighbors[j].append((i, crease))
    queue = deque([root.face_index])
    while queue:
        i = queue.popleft()
        n, x = frames[i]
        y = n.cross(x)
        for j, crease in neighbors[i]:
            u, v = crease.edge
            if (u, v) not in sides(faces[i].vertex_ids):
                u, v = v, u
            # Subtracting two reconstructed positions can magnify accumulated
            # errors on short hinges. Rotate the paper direction in the local
            # orthonormal frame instead, transporting both axes around loops.
            start = faces[i].point_for_vertex(u)
            along = (faces[i].point_for_vertex(v) - start).normalized()
            axis = x * along.x + y * along.y
            angle = radians(-crease.angle)
            normal = (n * cos(angle) + axis.cross(n) * sin(angle)).normalized()
            across = normal.cross(axis)
            horizontal = (axis * along.x - across * along.y).normalized()
            if j in frames:
                other_n, other_x = frames[j]
                if (normal - other_n).norm() > 1e-6 or (
                    horizontal - other_x
                ).norm() > 1e-6:
                    raise ValueError("hinge angles disagree around a loop of paper")
                continue
            face = faces[j]
            w = next(k for k in face.vertex_ids if k not in (u, v))
            offset = face.point_for_vertex(w) - start
            p = positions[u] + axis * along.dot(offset) + across * along.cross(offset)
            if w in positions and (positions[w] - p).norm() > tol:
                raise ValueError("hinge angles split a shared paper vertex")
            positions.setdefault(w, p)
            frames[j] = (normal, horizontal)
            queue.append(j)
    if len(frames) != len(faces):
        raise ValueError("paper panels are disconnected")
    if any((p - target[v]).norm() > tol for v, p in positions.items()):
        raise ValueError("crease angles do not reproduce the target pose")


class NoSingleSheetSolution(ValueError):
    def __init__(self, attempts, reason):
        super().__init__(
            f"No single-sheet solution in {attempts} candidate(s): {reason}"
        )
        self.attempts = attempts


def _final_pose(pattern, paper_shape, flip_side):
    if paper_shape != "convex":
        pattern = rectangular_paper(pattern, paper_shape)
    if flip_side:
        for f in pattern.faces:
            f.points = tuple(Vec2(-p.x, p.y) for p in reversed(f.points))
            f.vertex_ids = f.vertex_ids[::-1]
        for c in pattern.creases:
            c.a, c.b = Vec2(-c.a.x, c.a.y), Vec2(-c.b.x, c.b.y)
            if c.angle:
                c.angle *= -1
                c.kind = (
                    c.kind.replace("mountain", "valley")
                    if "mountain" in c.kind
                    else c.kind.replace("valley", "mountain")
                )
    _check_crease_pose(pattern)
    return pattern


def _exact_sheet(mesh, paper_shape, flip_side):
    """Certify the input triangulation before converting to a numeric pose."""
    from fractions import Fraction

    from .origamizer_exact import convex_development, cross, dot, norm2, sub

    vertices = [tuple(map(Fraction, (p.x, p.y, p.z))) for p in mesh.vertices]
    try:
        net = convex_development(vertices, mesh.faces)
    except NotImplementedError as exc:
        raise ValueError(f"Unsupported rational development. {exc}") from exc
    if net is None:
        raise ValueError("No convex direct development for this disk.")
    if paper_shape != "convex":
        vectors = [sub(b, a) for a, b in sides(net["outline"])]
        if (
            len(vectors) != 4
            or any(dot(a, b) for a, b in sides(vectors))
            or paper_shape == "square"
            and len(set(map(norm2, vectors))) != 1
        ):
            raise ValueError(f"The direct development does not form a {paper_shape}.")
        # Rectangular SVG paper dimensions come from the axis-aligned bounds.
        axis = vectors[0]
        length = sqrt(norm2(axis))
        flat = []
        for p in net["xy"]:
            d = sub(p, net["outline"][0])
            flat.append(Vec2(dot(axis, d) / length, cross(axis, d) / length))
    else:
        flat = [Vec2(float(x), float(y)) for x, y in net["xy"]]
    folded = [Vec3(*map(float, p)) for p in vertices]
    scale = max((p - flat[0]).norm() for p in flat)
    pattern = _assemble_sheet(
        flat,
        mesh.faces,
        folded,
        list(range(len(mesh.faces))),
        mesh.warnings
        + [
            f"Exact direct development, minimum paper area {net['area']}. SVG and FOLD coordinates are rounded."
        ],
        scale * 1e-9,
        None,
    )
    pattern.paper_shape = paper_shape
    return _final_pose(pattern, "convex", flip_side)


def single_sheet(
    mesh,
    root_face=0,
    *,
    candidates=16,
    fixed_cuts=(),
    candidate=None,
    flip_side=False,
    pleat=None,
    paper_shape="convex",
    method="auto",
):
    if paper_shape not in ("convex", "square", "rectangle"):
        raise ValueError("unknown paper shape")
    if candidates < 1:
        raise ValueError("candidates must be positive")
    if pleat and (not isfinite(pleat[1]) or pleat[1] <= 0):
        raise ValueError("pleat width must be positive and finite")
    if method not in (
        "auto",
        "exact",
        "tucks",
        "tachi",
        "tachi-map",
        "tachi-crimp",
    ):
        raise ValueError("unknown single-sheet solver")
    mesh = mesh.ensure_consistent_normals()
    fixed_cuts = tuple(fixed_cuts)
    if not 0 <= root_face < len(mesh.faces) or candidate is not None and candidate < 0:
        raise ValueError("invalid root face or candidate")
    if method == "exact":
        if fixed_cuts or pleat or candidate is not None:
            raise ValueError(
                "Exact development uses the supplied disk without extra cuts or pleats."
            )
        return _exact_sheet(mesh, paper_shape, flip_side)
    if method in ("tachi", "tachi-map", "tachi-crimp"):
        if paper_shape != "convex" or pleat or flip_side:
            raise ValueError(
                "Tachi methods use convex paper without manual pleats or flip-side"
            )
        try:
            from .tachi import construct
        except ModuleNotFoundError as exc:
            if exc.name not in ("numpy", "scipy"):
                raise
            raise ValueError(
                "舘方式には NumPy と SciPy が必要です。python3 -m pip install -e '.[tachi]'"
            ) from exc
        return construct(
            mesh,
            root_face,
            cuts=fixed_cuts,
            candidate=candidate,
            candidates=candidates,
            folded=method == "tachi",
            crimp=method == "tachi-crimp",
        )
    last_error = ""
    for attempt in [candidate] if candidate is not None else range(candidates):
        net = unfold_mesh(
            mesh,
            root_face,
            candidates=candidates,
            candidate=attempt,
            fixed_cuts=fixed_cuts,
        )
        try:
            pattern = _complete(mesh, net, pleat)
            if paper_shape != "convex":
                pattern = rectangular_paper(pattern, paper_shape)
        except ValueError as exc:
            last_error = str(exc)
            continue
        if flip_side:
            for f in pattern.faces:
                f.points = tuple(Vec2(-p.x, p.y) for p in reversed(f.points))
                f.vertex_ids = f.vertex_ids[::-1]
            for c in pattern.creases:
                c.a, c.b = Vec2(-c.a.x, c.a.y), Vec2(-c.b.x, c.b.y)
                if c.angle:
                    c.angle *= -1
                    c.kind = (
                        c.kind.replace("mountain", "valley")
                        if "mountain" in c.kind
                        else c.kind.replace("valley", "mountain")
                    )
        return pattern
    raise ValueError(f"No single-sheet solution for these candidates: {last_error}")
