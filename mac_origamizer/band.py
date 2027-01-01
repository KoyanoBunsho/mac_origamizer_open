"""An uncut band with a single, conforming crease graph across all facets.

The ends of two consecutive columns trace the same mesh edge at unit speed.
The two Brehm extensions can subdivide it differently. Take the union of
their breakpoints before triangulation and carry the actual paper vertex IDs
across the seam. Only two columns need to be in memory.
"""

from dataclasses import dataclass
from itertools import pairwise
from math import atan2, ceil, cos, degrees, radians, sin

from .mesh import sides
from .surface_layout import EdgeProfile, place_site
from .surface_wrap import Chart, Tile, _assemble, _chart, _cross, _grid, _tile, _walk


@dataclass(frozen=True)
class _Run(EdgeProfile):
    """A crease can stop partway through the final traversal of an edge."""

    def turns(self, height):
        for i in range(ceil(height / self.pitch)):
            yield i * self.pitch, self.end if i % 2 else self.start
        yield height, self.at(height)


def _layout(chart, entrance, exit_edge, cover, gap=0.0):
    uv = dict(zip(chart.vertex_ids, (0j, 1 + 0j, chart.tip)))
    h = chart.height / chart.length
    profiles = []
    for edge in (entrance, exit_edge):
        if not edge:
            profiles.append(None)
            continue
        a, b = (uv[i] for i in edge)
        pitch = abs(a - b)
        if h / pitch > 1024:
            raise ValueError("共有辺が短すぎて帯の折り返し回数が上限を超えました。")
        profiles.append(_Run(a, b, pitch))
    return place_site(uv, profiles, h, cover, clearance=gap)


def _route(walk, charts):
    """Find the shortest band over both possible directions of every junction.

    A column depends only on the two incident edge directions. Store the
    cheapest predecessor for each exit, then backtrack from the free end.
    """
    costs = {None: 0.0}
    path = []
    seen = set()
    for fi, _, edge in walk:
        chart = charts[fi]
        choices = {}
        for end in (edge, edge[::-1]) if edge else (None,):
            for start, cost in costs.items():
                layout = _layout(chart, start, end, fi not in seen)
                total = cost + chart.length * layout.width
                if end not in choices or total < choices[end][0]:
                    choices[end] = (total, start, layout)
        path.append(choices)
        costs = {end: row[0] for end, row in choices.items()}
        seen.add(fi)
    route = []
    end = None
    for choice in reversed(path):
        _, start, layout = choice[end]
        route.append((start, end, layout))
        end = start
    return reversed(route)


def _column(chart, entrance, exit_edge, layout):
    h = chart.height / chart.length
    # Allow the panel to touch a seam. Retain a small positive clearance
    # as a fallback for numerically ambiguous tangencies.
    error = "column too narrow"
    best = None
    for gap in (0.0, min(0.003, (h - chart.tip.imag) / 4)):
        if gap:
            layout = _layout(chart, entrance, exit_edge, bool(layout.site), gap)
        if layout.width < 1e-7:
            continue
        for phase in (0j, 0.173 + 0.317j, 0.419 + 0.113j):
            polys = _tile(chart, layout, phase)
            try:
                tile = _assemble(chart, polys, layout)
                # Tiny creases lose direction precision when local x is added
                # to the accumulated band length. Prefer a better conditioned
                # grid before moving the site and increasing the width.
                shortest = min(abs(tile.flat[a] - tile.flat[b]) for a, b in tile.edges)
                if shortest >= 5e-6:
                    return layout.width * chart.length, tile
                if best is None or shortest > best[0]:
                    best = shortest, layout.width * chart.length, tile
            except ValueError as exc:
                error = exc
    if best and best[0] >= 5e-8:
        return best[1:]
    raise ValueError(f"cannot construct a continuous band column: {error}")


@dataclass
class _Column:
    face: int
    cover: bool
    x: float
    width: float
    chart: Chart
    tile: Tile

    def seam(self, right):
        limit = self.width if right else 0.0
        scale = self.chart.length
        return sorted(
            (z.imag * scale, i)
            for i, z in enumerate(self.tile.flat)
            if abs(z.real * scale - limit) < scale * 1e-9
        )


def _stitch(left, right, height):
    """Split both copies of a vertical seam at identical paper coordinates."""
    tol = min(left.chart.length, right.chart.length) * 1e-9
    breaks = []
    for column, end in ((left, True), (right, False)):
        for y, i in column.seam(end):
            p = column.chart.lift(column.tile.landing[i])
            breaks.append((y, p))
    seam = []
    for y, p in sorted(breaks, key=lambda pair: pair[0]):
        if seam and y - seam[-1][0] <= tol:
            if (p - seam[-1][1]).norm() > 10 * tol:
                raise ValueError("different landing positions on a band seam")
            continue
        seam.append((y, p))
    if len(seam) < 2 or abs(seam[0][0]) > tol or abs(seam[-1][0] - height) > tol:
        raise ValueError("incomplete band seam")
    seam[0] = (0.0, seam[0][1])
    seam[-1] = (height, seam[-1][1])
    return seam


def _triangulate(ring, points):
    """Split a convex polygon, retaining collinear vertices on its edges."""
    pending = [ring]
    while pending:
        poly = pending.pop()
        if len(poly) == 3:
            yield tuple(poly)
            continue
        # Start with a long edge and take the vertex farthest from its line.
        k = max(
            range(len(poly)), key=lambda i: abs(points[poly[i]] - points[poly[i - 1]])
        )
        poly = poly[k:] + poly[:k]
        a = points[poly[0]]
        direction = points[poly[-1]] - a
        j = max(
            range(1, len(poly) - 1),
            key=lambda i: _cross(points[poly[i]] - a, direction),
        )
        yield poly[0], poly[j], poly[-1]
        if j > 1:
            pending.append(poly[: j + 1])
        if j < len(poly) - 2:
            pending.append(poly[j:])


@dataclass
class BandPart:
    face: int
    x: float
    width: float
    flat: list
    folded: list
    faces: list
    sources: list
    edges: list


def _hinge(start, end, n, m):
    axis = (end - start).normalized()
    angle = atan2(axis.dot(n.cross(m)), n.dot(m))
    if abs(angle) < 1e-10:
        kind, value = "J", 0.0
    elif abs(abs(degrees(angle)) - 180) < 1e-8:
        # Either sign gives the same rigid rotation. No layer order is implied.
        kind, value = "U", 180.0
    else:
        kind, value = ("M" if angle > 0 else "V"), -degrees(angle)
    turn = radians(-value)
    if (n * cos(turn) + axis.cross(n) * sin(turn) - m).norm() > 1e-7:
        raise ValueError("band hinge does not reproduce the neighboring panel")
    return kind, value


def _part(col, height, offset, prev, following):
    """Emit each vertex and edge once. The previous right side owns its IDs."""
    tile = col.tile
    scale = col.chart.length
    tol = scale * 1e-9
    result = BandPart(col.face, col.x, col.width, [], [], [], [], [])
    points, targets = {}, {}
    ids = {}
    splits = {}
    incoming = {}
    outgoing = {}
    next_seam = []

    def add(z, target, old=None):
        if old is None:
            old = offset + len(result.flat)
            result.flat.append([col.x + z.real, z.imag])
            result.folded.append([target.x, target.y, target.z])
        points[old] = z
        targets[old] = target
        return old

    for right, seam in ((False, prev), (True, following)):
        if not seam:
            continue
        x = col.width if right else 0.0
        entries = []
        for y, p, *prior in seam:
            node = add(complex(x, y), p, *prior)
            entries.append((y, node))
            if right:
                next_seam.append((y, p, node))
        k = 0
        boundary = col.seam(right)
        for y, i in boundary:
            while k < len(entries) - 1 and abs(entries[k + 1][0] - y) < abs(
                entries[k][0] - y
            ):
                k += 1
            if abs(entries[k][0] - y) > tol:
                raise ValueError("lost seam vertex")
            ids[i] = entries[k][1]
        for (_, a), (_, b) in pairwise(boundary):
            start, stop = ids[a], ids[b]
            splits[a, b] = [
                v for y, v in entries if points[start].imag < y < points[stop].imag
            ]
            splits[b, a] = splits[a, b][::-1]
        for (_, a), (_, b) in pairwise(entries):
            if right:
                outgoing[a, b] = None
            else:
                incoming[b, a] = None

    for i, (z, w) in enumerate(zip(tile.flat, tile.landing)):
        if i in ids:
            continue
        x, y = z.real * scale, z.imag * scale
        if abs(x) < tol:
            x = 0.0
        elif abs(x - col.width) < tol:
            x = col.width
        if abs(y) < tol:
            y = 0.0
        elif abs(y - height) < tol:
            y = height
        ids[i] = add(complex(x, y), col.chart.lift(w))

    # Each panel has a rigid frame. Matching frames along the directed
    # hinges also checks cycles without accumulating drift down a long band.
    normal = col.chart.u.cross(col.chart.v)
    open_edges = {}
    area = surface_area = 0.0
    for index, face in enumerate(tile.faces):
        ring = []
        for a, b in sides(face):
            ring.append(ids[a])
            ring.extend(splits.get((a, b), ()))
        source = col.face if index == 0 and col.cover else None
        for triangle in _triangulate(ring, points):
            a, b, c = triangle
            cross = _cross(points[b] - points[a], points[c] - points[a])
            if cross <= 0:
                raise ValueError("inverted or degenerate band triangle")
            area += cross / 2
            if source is not None:
                surface_area += cross / 2
            n = normal
            if (targets[b] - targets[a]).cross(targets[c] - targets[a]).dot(n) < 0:
                n = n * -1
            result.faces.append(triangle)
            result.sources.append(source)
            for a, b in sides(triangle):
                p, q = points[a], points[b]
                if abs(abs(q - p) - (targets[b] - targets[a]).norm()) > 10 * tol:
                    raise ValueError("band panel changes length")
                if (a, b) in incoming:
                    incoming[a, b] = n
                elif (a, b) in outgoing:
                    outgoing[a, b] = n
                elif (b, a) in open_edges:
                    other = open_edges.pop((b, a))
                    result.edges.append(
                        (a, b, *_hinge(targets[a], targets[b], n, other))
                    )
                elif (a, b) in open_edges:
                    raise ValueError("duplicate band edge")
                else:
                    open_edges[a, b] = n
    for a, b in open_edges:
        p, q = points[a], points[b]
        if not (
            p.imag == q.imag
            and p.imag in (0, height)
            or p.real == q.real
            and (p.real == 0 and not prev or p.real == col.width and not following)
        ):
            raise ValueError("open seam in continuous band")
        result.edges.append((a, b, "B", None))
    if any(v is None for v in (*incoming.values(), *outgoing.values())):
        raise ValueError("missing band seam incidence")
    if abs(area - col.width * height) > 1e-8 * scale**2:
        raise ValueError("band panels do not cover their rectangle")
    if (
        col.cover
        and abs(surface_area - col.chart.tip.imag * scale**2 / 2) > 1e-8 * scale**2
    ):
        raise ValueError("incomplete surface panel")
    return result, incoming, outgoing, next_seam


class Band:
    def __init__(self, mesh, root=0):
        self.mesh = mesh
        self.walk = _walk(mesh, root)
        reference = max(
            (mesh.vertices[a] - mesh.vertices[b]).norm() for a, b in mesh.edges()
        )
        self.charts = [_chart(mesh, f, 0, reference) for f in mesh.faces]
        # A longest edge placed horizontally gives the minimum possible
        # height of each rigid triangle. Leave room for the grid fallback.
        self.height = 1.001 * max(c.tip.imag * c.length for c in self.charts)
        for c in self.charts:
            c.height = self.height
            _grid(c, 0, 0j)

    def _columns(self):
        x = 0.0
        route = _route(self.walk, self.charts)
        for (fi, _, _), (start, end, layout) in zip(self.walk, route, strict=True):
            c = self.charts[fi]
            width, tile = _column(c, start, end, layout)
            yield _Column(fi, bool(layout.site), x, width, c, tile)
            x += width

    def parts(self):
        stream = self._columns()
        col = next(stream)
        offset = edges = faces = 0
        prev, pending = [], {}
        while col:
            nxt = next(stream, None)
            following = _stitch(col, nxt, self.height) if nxt else []
            part, incoming, outgoing, seam = _part(
                col, self.height, offset, prev, following
            )
            for (_, p, a), (_, q, b) in pairwise(prev):
                part.edges.append(
                    (a, b, *_hinge(p, q, pending.pop((a, b)), incoming[b, a]))
                )
            if pending:
                raise ValueError("unpaired strip junction")
            offset += len(part.flat)
            faces += len(part.faces)
            edges += len(part.edges)
            yield part
            prev, pending, col = seam, outgoing, nxt
        if offset - edges + faces != 1:
            raise ValueError("continuous band is not a paper disk")
