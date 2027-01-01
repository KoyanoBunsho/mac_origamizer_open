"""Place congruent facet sites and full-edge connections in a strip of paper.

Demaine & Tachi (SoCG 2017, sections 5–6) use oriented polygon sites and
connections as wide as the shared mesh edge. Here the connections are confined
to strip boundaries. The clearance calculation is for our isometric extension.
"""

from dataclasses import dataclass
from math import ceil, log2, sqrt

# In units of the face diameter. Keep distinct site constraints apart even
# when a candidate attains equality in the distance bound.
_CLEARANCE = 0.015


def repeat_height(length, reference):
    """Use nested periods so both strips traverse a shared edge in sync."""
    return reference * 2 ** ceil(log2(1.08 * length / reference))


@dataclass(frozen=True)
class EdgeProfile:
    start: complex
    end: complex
    pitch: float

    @property
    def slack(self):
        return (self.pitch - abs(self.end - self.start)) / 2

    def at(self, y):
        # Reflect in alternate rows. The middle run maps isometrically from
        # one endpoint to the other; both overshoots fold back onto the edge.
        length = abs(self.end - self.start)
        phase = self.pitch - abs(y % (2 * self.pitch) - self.pitch)
        distance = length - abs(abs(phase - self.slack) - length)
        return self.start + (self.end - self.start) * (distance / length)

    def turns(self, height):
        length = abs(self.end - self.start)
        slack = self.slack
        count = round(height / self.pitch)
        for row in range(count):
            base = row * self.pitch
            for dy in (0, slack, slack + length):
                y = base + dy
                yield (y, self.at(y))
        yield (height, self.at(height))


@dataclass(frozen=True)
class Placement:
    width: float  # normalized to the longest edge of this face
    site: tuple  # (paper point, target point); empty for a transit strip
    junctions: tuple  # left and right EdgeProfile, or None at a free edge


def _gap(distance2, dy):
    return sqrt(max(0.0, distance2 - dy * dy))


def place_site(uv, junctions, height, cover, *, clearance=_CLEARANCE):
    """Minimize strip width over candidate rigid poses with nonexpanding anchors."""
    left, right = [list(g.turns(height)) if g else [] for g in junctions]
    # Check all breakpoints. Between consecutive breakpoints each side is a
    # unit-speed straight segment, so the squared-distance difference is
    # affine in either parameter separately.
    across = max(
        (_gap(abs(a - b) ** 2, y - z) for y, a in left for z, b in right), default=0.0
    )
    if not cover:
        return Placement(across + 2 * clearance, (), junctions)

    pts = tuple(uv.values())
    # Try placing each face edge parallel to its connection and compromise
    # orientations between the incident connections.
    rotations = [1 + 0j]
    for a, b in zip(pts, pts[1:] + pts[:1]):
        r = 1j * abs(b - a) / (b - a)
        rotations.extend((r, -r))
    if all(junctions):
        a, b = (1j * abs(g.end - g.start) / (g.end - g.start) for g in junctions)
        for direction in (a + b, a - b):
            if abs(direction) > 1e-10:
                r = direction / abs(direction)
                rotations.extend((r, -r))
    limits = [
        [[(y, abs(p - q) ** 2) for y, q in side] for p in pts] for side in (left, right)
    ]
    best = None
    for rotation in rotations:
        rotated = tuple(p * rotation for p in pts)
        low = clearance - min(p.imag for p in rotated)
        high = height - clearance - max(p.imag for p in rotated)
        if low > high:
            continue
        offsets = [(low + high) / 2, low, high]
        for side in (left, right):
            for y, q in side:
                for p, z in zip(pts, rotated):
                    if abs(p - q) < 1e-10:
                        offsets.append(min(high, max(low, y - z.imag)))
        for y0 in dict.fromkeys(offsets):
            xlimits = []
            for direction, corners in zip((-1, 1), limits):
                xlimits.append(
                    max(
                        direction * z.real
                        + max(
                            (_gap(d, y - z.imag - y0) for y, d in constraints),
                            default=0.0,
                        )
                        for z, constraints in zip(rotated, corners)
                    )
                )
            width = max(across, sum(xlimits)) + 2 * clearance
            if best is None or width < best.width - 1e-12:
                x0 = (width + xlimits[0] - xlimits[1]) / 2
                delta = complex(x0, y0)
                best = Placement(
                    width,
                    tuple((z + delta, p) for z, p in zip(rotated, pts)),
                    junctions,
                )
    if best is None:
        raise ValueError("facet site does not fit the available tile height")
    return best
