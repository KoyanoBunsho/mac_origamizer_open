from __future__ import annotations

import html
import argparse
import json
from importlib.util import find_spec
from shutil import copyfileobj
from email.parser import BytesParser
from email.policy import default
from uuid import uuid4
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.parse import unquote, urlsplit

from .cli import parse_cut, parse_pleat, run
from .mesh import read_mesh
from .wrap_preview import wrap_preview, wrap_preview_url

ASSETS = Path(__file__).with_name("static")
SAMPLES = {
    name: ASSETS / (name + ".obj") for name in ("crane", "cube", "tetrahedron", "bunny")
}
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
    # The MIME parser removes framing CRLF while preserving the actual STL bytes.
    header = f"Content-Type: {content_type}\r\nMIME-Version: 1.0\r\n\r\n".encode(
        "ascii"
    )
    form = BytesParser(policy=default).parsebytes(header + body)
    if form.get_content_type() != "multipart/form-data" or not form.is_multipart():
        raise ValueError("Expected a multipart form upload")
    fields = {}
    for part in form.iter_parts():
        name = part.get_param("name", header="content-disposition")
        if name:
            fields[name] = (part.get_filename(), part.get_payload(decode=True))
    return fields


def _mesh_data(path: Path, name: str) -> dict:
    mesh = read_mesh(path)
    return {
        "name": name,
        "size": path.stat().st_size,
        "vertices": [[p.x, p.y, p.z] for p in mesh.vertices],
        "faces": mesh.faces,
        "warnings": mesh.warnings,
        "tachiAvailable": all(find_spec(pkg) is not None for pkg in ("numpy", "scipy")),
    }


def _result_page(message, links=""):
    return (
        f'<!doctype html><html lang="ja"><meta charset="utf-8">'
        f"<title>Mac Origamizer Open</title><p>{message}</p>{links}"
        '<p><a href="/">エディタを開く</a></p></html>'
    ).encode()


class Handler(BaseHTTPRequestHandler):
    def _send(
        self, status: int, body: bytes, content_type: str = "text/html; charset=utf-8"
    ) -> None:
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-cache")
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self) -> None:  # noqa: N802
        route = urlsplit(self.path).path
        if route.startswith("/api/wrap/"):
            parts = unquote(route.removeprefix("/api/wrap/")).split("/")
            if (
                len(parts) not in (1, 2)
                or not parts[0]
                or _safe_name(parts[0]) != parts[0]
            ):
                self._json(404, {"error": "展開図が見つかりません。"})
                return
            try:
                data = wrap_preview(
                    OUTPUT_DIR / (parts[0] + ".svg"),
                    int(parts[1]) if len(parts) == 2 else None,
                )
            except (OSError, ValueError):
                self._json(404, {"error": "指定した区間を読み込めませんでした。"})
            else:
                self._json(200, data)
            return
        if route.startswith("/api/results/"):
            stem = unquote(route.removeprefix("/api/results/"))
            if (
                not stem
                or _safe_name(stem) != stem
                or not (OUTPUT_DIR / (stem + ".svg")).is_file()
            ):
                self._json(404, {"error": "保存済みの展開図が見つかりません。"})
                return
            base = "/outputs/" + stem
            self._json(
                200,
                {
                    "name": stem,
                    "svg": base + ".svg",
                    "preview": wrap_preview_url(OUTPUT_DIR / (stem + ".svg")),
                    "fold": base + ".fold"
                    if (OUTPUT_DIR / (stem + ".fold")).is_file()
                    else None,
                    "warnings": [],
                },
            )
            return
        if route == "/":
            self._send(200, (ASSETS / "index.html").read_bytes())
            return
        if (
            route == "/api/sample"
            or route.removeprefix("/api/sample/") in SAMPLES
            and route.startswith("/api/sample/")
        ):
            sample = SAMPLES[
                "crane" if route == "/api/sample" else route.rsplit("/", 1)[1]
            ]
            self._json(200, _mesh_data(sample, sample.name))
            return
        assets = {
            "/assets/editor.js": ("editor.js", "text/javascript; charset=utf-8"),
            "/assets/editor.css": ("editor.css", "text/css; charset=utf-8"),
        }
        if route in assets:
            filename, mime = assets[route]
            self._send(200, (ASSETS / filename).read_bytes(), mime)
            return
        if route.startswith("/outputs/"):
            rel = unquote(route[len("/outputs/") :])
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
            if target.stat().st_size < 8_000_000:
                self._send(200, target.read_bytes(), ctype)
            else:
                with target.open("rb") as src:
                    self.send_response(200)
                    self.send_header("Content-Type", ctype)
                    self.send_header("Content-Length", str(target.stat().st_size))
                    self.send_header("Cache-Control", "no-cache")
                    self.end_headers()
                    copyfileobj(src, self.wfile, 256 * 1024)
            return
        self._send(404, b"Not found", "text/plain; charset=utf-8")

    def _json(self, status, data):
        self._send(
            status,
            json.dumps(data, ensure_ascii=False, allow_nan=False).encode(),
            "application/json; charset=utf-8",
        )

    def do_POST(self) -> None:  # noqa: N802
        route = urlsplit(getattr(self, "path", "/")).path
        if route not in ("/", "/api/mesh", "/api/generate"):
            self._send(404, b"Not found", "text/plain; charset=utf-8")
            return
        try:
            length = int(self.headers.get("Content-Length", "0"))
            content_type = self.headers.get("Content-Type", "")
            fields = _parse_multipart(self.rfile.read(length), content_type)
            filename, data = fields.get("mesh", (None, b""))
            sample = (
                SAMPLES.get(fields.get("sample", (None, b""))[1].decode())
                if not filename
                else None
            )
            if sample:
                filename, data = sample.name, sample.read_bytes()
            if not filename or not data:
                raise ValueError("OBJ/STLファイルを選んでください。")
            original = _safe_name(filename)
            suffix = Path(original).suffix.lower()
            if suffix not in {".obj", ".stl"}:
                raise ValueError(".obj または .stl ファイルを選んでください。")

            if route == "/api/mesh":
                with TemporaryDirectory() as tmp:
                    path = Path(tmp) / original
                    path.write_bytes(data)
                    self._json(200, _mesh_data(path, original))
                return

            def field(name, default=""):
                return fields.get(name, (None, default.encode()))[1].decode().strip()

            root_face = int(field("root_face", "0") or 0)
            candidate = field("candidate")
            cuts = [parse_cut(s) for s in field("cuts").split(",") if s.strip()]
            write_fold = "write_fold" in fields
            mode = field("mode", "net")
            UPLOAD_DIR.mkdir(parents=True, exist_ok=True)
            OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
            stamp = uuid4().hex
            input_path = sample or UPLOAD_DIR / f"{stamp}_{original}"
            if not sample:
                input_path.write_bytes(data)
            stem = _safe_name(field("output_name") or Path(original).stem)
            svg_path = OUTPUT_DIR / f"{stamp}_{stem}.svg"
            fold_path = svg_path.with_suffix(".fold") if write_fold else None
            svg, fold, warnings = run(
                str(input_path),
                str(svg_path),
                str(fold_path) if fold_path else None,
                root_face,
                experimental_tucks=mode == "guides" or "experimental_tucks" in fields,
                single_sheet=mode == "single",
                sheet_method=field("sheet_method", "auto")
                if mode == "single"
                else None,
                paper_shape=field(
                    "paper_shape",
                    "rectangle" if field("sheet_method") == "band" else "convex",
                )
                if mode == "single"
                else None,
                candidate=int(candidate) if candidate else None,
                fixed_cuts=cuts,
                pleat=parse_pleat(field("pleat")) if field("pleat") else None,
            )
            if route == "/api/generate":
                self._json(
                    200,
                    {
                        "svg": "/outputs/" + svg.name,
                        "preview": wrap_preview_url(svg),
                        "fold": "/outputs/" + fold.name if fold else None,
                        "name": stem,
                        "warnings": warnings,
                    },
                )
                return
            links = f'<a href="/outputs/{html.escape(svg.name)}" target="_blank">SVGを開く</a>'
            links += f'<img alt="展開図プレビュー" src="/outputs/{html.escape(svg.name)}" style="display:block;max-width:100%;max-height:60vh">'
            if fold:
                links += f'<a href="/outputs/{html.escape(fold.name)}" target="_blank">FOLDを開く</a>'
            msg = f"生成しました:\n{svg}"
            if fold:
                msg += f"\n{fold}"
            if warnings:
                msg += "\n\nWarnings:\n" + "\n".join(warnings)
            self._send(200, _result_page(html.escape(msg), links))
        except Exception as exc:
            if route.startswith("/api/"):
                self._json(400, {"error": str(exc)})
            else:
                self._send(400, _result_page("Error: " + html.escape(str(exc))))


def main(argv: list[str] | None = None) -> int:
    global OUTPUT_DIR
    parser = argparse.ArgumentParser(description="Local crease-pattern GUI")
    parser.add_argument("port", nargs="?", type=int, default=8765)
    parser.add_argument("--output-dir", type=Path, default=OUTPUT_DIR)
    args = parser.parse_args(argv)
    port = args.port
    OUTPUT_DIR = args.output_dir.resolve()
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    UPLOAD_DIR.mkdir(parents=True, exist_ok=True)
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
