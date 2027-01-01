"""Crimp the mapped cells onto triangular walls for a convex target."""

from .geometry import Vec3
from .molecule_folds import MoleculePaper, _fold_pair, fold_edge, clip_folded_cell
from .single_sheet import _check_crease_pose, _finish_sheet
from .tachi_diagram import subdivide


def _transfer(paper, cell, clips):
    for j, (a, b) in enumerate(clips):
        target = paper if j == len(clips) - 1 else MoleculePaper(paper.tol)
        clip_folded_cell(target, cell, a, b)
        cell = target


def _ridge(cell, site, p, q, origin, joint, page):
    axis = (q - p).normalized()

    def reflect(z):
        return p + axis * (2 * (z - p).dot(axis)) - (z - p)

    _fold_pair(cell, [site, p, q], p, axis, reflect, origin, joint, joint, page)


def fold_map(mesh, mapping):
    # Thin out the walls if opposite crimps cannot share an edge.
    for minimum in (1, 2, 3, 4):
        try:
            return _fold(mesh, mapping, minimum)
        except ValueError as exc:
            reason = str(exc)
    raise ValueError(reason)


def _fold(mesh, mapping, minimum):
    vertices, walls, _ = subdivide(mapping, minimum)
    paper = MoleculePaper(mapping.scale * 1e-9)
    verts = {v for f in mesh.faces for v in f}
    center = sum((mesh.vertices[i] for i in verts), Vec3(0, 0, 0)) * (1 / len(verts))
    for f in mapping.faces:
        paper.polygon(f.points, [mesh.vertices[i] for i in f.vertex_ids], f.face_index)
    for (k, _, sign), ridges, clips in vertices:
        edge = mapping.edges[k]
        u, v = (edge.u, edge.v) if sign > 0 else (edge.v, edge.u)
        origin = mesh.vertices[u]
        joint = (center - origin).normalized()
        page = (mesh.vertices[v] - origin).normalized()
        cell = MoleculePaper(paper.tol) if clips else paper
        for a, _, p, q in ridges:
            _ridge(cell, a, p, q, origin, joint, page)
        _transfer(paper, cell, clips)
    for k, a, b, c, h, p, q, clips in walls:
        edge = mapping.edges[k]
        origin, tip = (mesh.vertices[v] for v in (edge.u, edge.v))
        axis = (tip - origin).normalized()
        ray = (center - origin).normalized()
        far = (center - tip).normalized()
        inward = (ray - axis * axis.dot(ray)).normalized()
        cell = MoleculePaper(paper.tol) if clips else paper
        fold_edge(cell, a, b, c, h, origin, tip, ray, far, inward, caps=(p, q))
        _transfer(paper, cell, clips)
    pattern = _finish_sheet(
        mesh,
        paper.flat,
        paper.panels,
        paper.folded,
        paper.sources,
        ["Radial tuck walls. Layer order and folding sequence are unverified."],
        check_tucks=True,
        flat_angles=paper.flat_angles,
    )
    pattern.molecule_folds = True
    _check_crease_pose(pattern)
    return pattern
