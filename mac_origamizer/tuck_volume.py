"""Disjoint tetrahedra on the reverse side of oriented surface triangles."""

from .geometry import face_normal

_TRIPLES = ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))
_PAIRS = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))


def _overlap(a, b, tol):
    """Separating axes of two tetrahedra. Shared seams may touch."""

    def separate(axis):
        norm = axis.norm()
        if not norm:
            return False
        origin = a[0]
        aa = [axis.dot(p - origin) for p in a]
        bb = [axis.dot(p - origin) for p in b]
        return min(max(aa), max(bb)) - max(min(aa), min(bb)) <= tol * norm

    for tet in (a, b):
        for i, j, k in _TRIPLES:
            if separate((tet[j] - tet[i]).cross(tet[k] - tet[i])):
                return False
    ea = [a[j] - a[i] for i, j in _PAIRS]
    eb = [b[j] - b[i] for i, j in _PAIRS]
    return not any(separate(u.cross(v)) for u in ea for v in eb)


def tuck_depths(mesh):
    triangles = [tuple(mesh.vertices[v] for v in f) for f in mesh.faces]
    centers = [a + ((b - a) + (c - a)) * (1 / 3) for a, b, c in triangles]
    normals = [face_normal(mesh.vertices, f) for f in mesh.faces]
    depths = []
    for a, b, c in triangles:
        longest = max((b - a).norm(), (c - b).norm(), (a - c).norm())
        depths.append(0.15 * (b - a).cross(c - a).norm() / longest)

    def tet(i):
        return (*triangles[i], centers[i] - normals[i] * depths[i])

    volumes = [tet(i) for i in range(len(triangles))]
    boxes = []
    for i, points in enumerate(volumes):
        xs, ys, zs = zip(*((p.x, p.y, p.z) for p in points))
        boxes.append((min(xs), max(xs), min(ys), max(ys), min(zs), max(zs), i))
    active = []
    pairs = []
    for box in sorted(boxes):
        x, _, y, yy, z, zz, i = box
        active = [q for q in active if q[1] >= x]
        for _, _, by, byy, bz, bzz, j in active:
            if by <= yy and y <= byy and bz <= zz and z <= bzz:
                pairs.append((i, j))
        active.append(box)
    # Reducing depth nests a tetrahedron inside its previous volume; only
    # pairs that previously overlapped can still overlap on the next pass.
    for _ in range(40):
        pairs = [
            (i, j)
            for i, j in pairs
            if _overlap(volumes[i], volumes[j], min(depths[i], depths[j]) * 1e-10)
        ]
        if not pairs:
            return depths
        for i in {i for pair in pairs for i in pair}:
            depths[i] *= 0.5
            volumes[i] = tet(i)
    raise ValueError("裏側で互いに交差しないひだの深さを確保できませんでした。")
