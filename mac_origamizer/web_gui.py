from __future__ import annotations

import html
import os
import sys
import time
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import unquote

from .cli import run

ROOT = Path.cwd()
OUTPUT_DIR = ROOT / "outputs"
UPLOAD_DIR = ROOT / "uploads"


def _safe_name(name: str, default: str = "mesh.obj") -> str:
    name = Path(name.replace("\\x00", "")).name.strip() or default
    keep = []
    for ch in name:
        keep.append(ch if ch.isalnum() or ch in "._-" else "_")
    result = "".join(keep).strip("._")
    return result or default


def _parse_multipart(
    body: bytes, content_type: str
) -> dict[str, tuple[str | None, bytes]]:
    marker = "boundary="
    if marker not in content_type:
        raise ValueError("Expected multipart/form-data upload.")
    boundary = content_type.split(marker, 1)[1].split(";", 1)[0].strip().strip('"')
    if not boundary:
        raise ValueError("Missing upload boundary.")
    sep = ("--" + boundary).encode("utf-8")
    fields: dict[str, tuple[str | None, bytes]] = {}
    for part in body.split(sep):
        part = part.strip(b"\r\n")
        if not part or part == b"--":
            continue
        if part.endswith(b"--"):
            part = part[:-2].strip(b"\r\n")
        header_blob, _, data = part.partition(b"\r\n\r\n")
        if not _:
            continue
        headers = header_blob.decode("utf-8", errors="replace").split("\r\n")
        disposition = ""
        for h in headers:
            if h.lower().startswith("content-disposition:"):
                disposition = h
                break
        attrs: dict[str, str] = {}
        for item in disposition.split(";"):
            if "=" in item:
                k, v = item.split("=", 1)
                attrs[k.strip().lower()] = v.strip().strip('"')
        field_name = attrs.get("name")
        if field_name:
            fields[field_name] = (attrs.get("filename"), data.rstrip(b"\r\n"))
    return fields


def _page(message: str = "", links: str = "") -> bytes:
    message_html = f'<div class="message">{message}</div>' if message else ""
    links_html = f'<div class="links">{links}</div>' if links else ""
    return f"""<!doctype html>
<html lang="ja">
<head>
  <meta charset="utf-8">
  <title>Mac Origamizer Open</title>
  <style>
    body {{ font-family: -apple-system, BlinkMacSystemFont, "Helvetica Neue", sans-serif; margin: 40px; max-width: 840px; }}
    h1 {{ margin-bottom: 0.2em; }}
    .card {{ border: 1px solid #ddd; border-radius: 14px; padding: 22px; margin-top: 20px; }}
    label {{ display: block; margin: 14px 0 6px; font-weight: 600; }}
    input[type=file], input[type=number] {{ font-size: 16px; }}
    button {{ margin-top: 18px; font-size: 16px; padding: 10px 16px; border-radius: 10px; }}
    .message {{ background: #f6f8fa; border-radius: 10px; padding: 14px; margin-top: 20px; white-space: pre-wrap; }}
    .links a {{ display: inline-block; margin: 12px 12px 0 0; }}
    .note {{ color: #555; line-height: 1.5; }}
    code {{ background: #f6f8fa; padding: 2px 5px; border-radius: 5px; }}
  </style>
</head>
<body>
  <h1>Mac Origamizer Open</h1>
  <p class="note">TkinterなしのPythonでも動くブラウザ版GUIです。OBJ/STLを選ぶとSVGとFOLDを書き出します。</p>
  {message_html}
  {links_html}
  <form class="card" method="post" enctype="multipart/form-data">
    <label>Input OBJ/STL</label>
    <input name="mesh" type="file" accept=".obj,.stl" required>
    <label>Root face</label>
    <input name="root_face" type="number" value="0" min="0">
    <label><input name="write_fold" type="checkbox" checked> Also write .fold</label>
    <label><input name="experimental_tucks" type="checkbox"> Experimental tucks</label>
    <button type="submit">Generate crease pattern</button>
  </form>
  <p class="note">出力はこのフォルダ内の <code>outputs/</code> に保存されます。</p>
</body>
</html>""".encode(
        "utf-8"
    )


class Handler(BaseHTTPRequestHandler):
    def _send(
        self, status: int, body: bytes, content_type: str = "text/html; charset=utf-8"
    ) -> None:
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self) -> None:  # noqa: N802
        if self.path.startswith("/outputs/"):
            rel = unquote(self.path[len("/outputs/") :])
            target = (OUTPUT_DIR / rel).resolve()
            if (
                OUTPUT_DIR.resolve() not in target.parents
                and target != OUTPUT_DIR.resolve()
            ):
                self._send(403, b"Forbidden", "text/plain; charset=utf-8")
                return
            if not target.exists() or not target.is_file():
                self._send(404, b"Not found", "text/plain; charset=utf-8")
                return
            ctype = (
                "image/svg+xml"
                if target.suffix.lower() == ".svg"
                else "application/json"
            )
            self._send(200, target.read_bytes(), ctype)
            return
        self._send(200, _page())

    def do_POST(self) -> None:  # noqa: N802
        try:
            length = int(self.headers.get("Content-Length", "0"))
            content_type = self.headers.get("Content-Type", "")
            fields = _parse_multipart(self.rfile.read(length), content_type)
            filename, data = fields.get("mesh", (None, b""))
            if not filename or not data:
                raise ValueError("OBJ/STLファイルを選んでください。")
            original = _safe_name(filename)
            suffix = Path(original).suffix.lower()
            if suffix not in {".obj", ".stl"}:
                raise ValueError(".obj または .stl ファイルを選んでください。")
            root_raw = (
                fields.get("root_face", (None, b"0"))[1]
                .decode("utf-8", errors="ignore")
                .strip()
                or "0"
            )
            root_face = int(root_raw)
            write_fold = "write_fold" in fields
            experimental_tucks = "experimental_tucks" in fields

            UPLOAD_DIR.mkdir(exist_ok=True)
            OUTPUT_DIR.mkdir(exist_ok=True)
            stamp = time.strftime("%Y%m%d_%H%M%S")
            input_path = UPLOAD_DIR / f"{stamp}_{original}"
            input_path.write_bytes(data)
            base = OUTPUT_DIR / f"{stamp}_{Path(original).stem}"
            svg_path = base.with_suffix(".svg")
            fold_path = base.with_suffix(".fold") if write_fold else None
            svg, fold, warnings = run(
                str(input_path),
                str(svg_path),
                str(fold_path) if fold_path else None,
                root_face,
                experimental_tucks=experimental_tucks,
            )
            links = f'<a href="/outputs/{html.escape(svg.name)}" target="_blank">SVGを開く</a>'
            if fold:
                links += f'<a href="/outputs/{html.escape(fold.name)}" target="_blank">FOLDを開く</a>'
            msg = f"生成しました:\n{svg}"
            if fold:
                msg += f"\n{fold}"
            if warnings:
                msg += "\n\nWarnings:\n" + "\n".join(warnings)
            self._send(200, _page(html.escape(msg), links))
        except Exception as exc:
            self._send(200, _page("Error: " + html.escape(str(exc))))


def main(argv: list[str] | None = None) -> int:
    port = 8765
    if argv is None:
        argv = sys.argv[1:]
    if argv:
        port = int(argv[0])
    OUTPUT_DIR.mkdir(exist_ok=True)
    UPLOAD_DIR.mkdir(exist_ok=True)
    url = f"http://127.0.0.1:{port}/"
    server = ThreadingHTTPServer(("127.0.0.1", port), Handler)
    print(f"Mac Origamizer Open web GUI: {url}")
    print("Press Ctrl+C to stop.")
    try:
        webbrowser.open(url)
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nStopped.")
    finally:
        server.server_close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
