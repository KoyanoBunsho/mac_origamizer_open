"""Read one repeating SVG tile without loading the entire crease pattern."""

from functools import lru_cache
from xml.etree import ElementTree as ET


def _has_tiles(header):
    return (
        b'data-layout="surface-wrap"' in header
        or b'data-layout="continuous-band"' in header
    )


def wrap_preview_url(svg):
    with svg.open("rb") as src:
        header = src.read(600).split(b">", 1)[0]
    return "/api/wrap/" + svg.stem if _has_tiles(header) else None


@lru_cache(maxsize=6)
def _index(path, identity):
    with path.open("rb") as src:
        header = src.readline(16_384)
        if not _has_tiles(header):
            raise ValueError("このSVGは帯状の展開図ではありません。")
        root = ET.fromstring(header.split(b"<defs>", 1)[0] + b"</svg>")
        offsets = []
        tiles = []
        while True:
            offset = src.tell()
            line = src.readline()
            if not line.startswith(b"<pattern "):
                break
            tag = ET.fromstring(line.split(b">", 1)[0] + b"/>")
            tiles.append(
                {
                    "face": int(tag.get("data-face")),
                    "x": float(tag.get("x")),
                    "width": float(tag.get("width")),
                    "viewWidth": float(tag.get("viewBox").split()[2]),
                    "height": float(tag.get("height")) / 2,
                }
            )
            offsets.append(offset)
        return {
            "band": root.get("data-layout") == "continuous-band",
            "paperShape": root.get("data-paper-shape"),
            "paperSize": [
                float(root.get("data-paper-" + k)) for k in ("width", "height")
            ],
            "unit": root.get("data-paper-unit"),
            "notes": root.findtext("{*}desc"),
            "tiles": tiles,
        }, offsets


def wrap_preview(path, index=None):
    stat = path.stat()
    meta, offsets = _index(path, (stat.st_ino, stat.st_mtime_ns, stat.st_size))
    if index is None:
        return meta
    if not 0 <= index < len(offsets):
        raise ValueError("区間番号が範囲外です。")
    # A band has one common scale. Show the neighboring creases on either
    # side so the selected column cannot be mistaken for a separate piece.
    tiles = meta["tiles"]
    radius = 3 if meta["band"] else 0
    rows = []
    with path.open("rb") as src:
        for i in range(max(0, index - radius), min(len(tiles), index + radius + 1)):
            src.seek(offsets[i])
            row = ET.fromstring(
                b'<svg xmlns:xlink="http://www.w3.org/1999/xlink">'
                + src.readline()
                + b"</svg>"
            )
            for p in row.findall(".//path[@data-kind]"):
                item = {"kind": p.get("data-kind"), "d": p.get("d")}
                if i != index:
                    item["dx"] = (tiles[i]["x"] - tiles[index]["x"]) / tiles[index][
                        "height"
                    ]
                    item["span"] = tiles[i]["viewWidth"]
                rows.append(item)
    return rows
