from io import BytesIO
from struct import pack

from mac_origamizer import web_gui
from mac_origamizer.exporters import read_fold


def test_browser_upload_preview_and_download(tmp_path, monkeypatch):
    monkeypatch.setattr(web_gui, "UPLOAD_DIR", tmp_path / "uploads")
    monkeypatch.setattr(web_gui, "OUTPUT_DIR", tmp_path / "out")
    # The STL attribute bytes end in CR/LF and must survive MIME decoding.
    mesh = b"solid".ljust(80, b" ") + pack(
        "<I12fH", 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0x0A0D
    )
    parts = [
        (b'mesh"; filename="input.stl', mesh),
        (b"write_fold", b"on"),
        (b"output_name", b"my.part"),
    ]
    body = (
        b"".join(
            b'--part\r\nContent-Disposition: form-data; name="'
            + name
            + b'"\r\n\r\n'
            + data
            + b"\r\n"
            for name, data in parts
        )
        + b"--part--\r\n"
    )
    handler = object.__new__(web_gui.Handler)
    handler.rfile = BytesIO(body)
    handler.headers = {
        "Content-Length": str(len(body)),
        "Content-Type": 'multipart/form-data; boundary="part"',
    }
    result = []
    handler._send = lambda *args: result.append(args)
    handler.do_POST()
    assert result[0][0] == 200
    assert b"<img " in result[0][1]
    (fold,) = web_gui.OUTPUT_DIR.glob("*my.part.fold")
    assert len(read_fold(fold).faces) == 1
    handler.path = "/outputs/" + fold.with_suffix(".svg").name
    handler.do_GET()
    assert result[-1][0] == 200 and result[-1][2] == "image/svg+xml"
    (uploaded,) = web_gui.UPLOAD_DIR.iterdir()
    assert uploaded.read_bytes() == mesh


def test_desktop_launcher_falls_back_if_tk_cannot_open_display(monkeypatch):
    from types import SimpleNamespace
    from mac_origamizer import gui

    class DisplayError(Exception):
        pass

    def no_display():
        raise DisplayError("no attached display")

    monkeypatch.setattr(gui, "tk", SimpleNamespace(TclError=DisplayError))
    monkeypatch.setattr(gui, "App", no_display)
    calls = []
    monkeypatch.setattr(web_gui, "main", calls.append)
    gui.main()
    assert calls == [[]]


def test_react_editor_loads_packaged_assets_and_sample():
    import json

    handler = object.__new__(web_gui.Handler)
    responses = []
    handler._send = lambda *args: responses.append(args)
    for route in ("/", "/assets/editor.js", "/assets/editor.css", "/api/sample"):
        handler.path = route
        handler.do_GET()
    assert all(row[0] == 200 for row in responses)
    assert b"/assets/editor.js" in responses[0][1]
    assert responses[1][2].startswith("text/javascript")
    assert responses[2][2].startswith("text/css")
    sample = json.loads(responses[3][1])
    assert sample["name"] == "crane.obj" and sample["faces"] and sample["vertices"]


def test_react_mesh_preview_then_generation(tmp_path, monkeypatch):
    import json

    monkeypatch.setattr(web_gui, "UPLOAD_DIR", tmp_path / "uploads")
    monkeypatch.setattr(web_gui, "OUTPUT_DIR", tmp_path / "outputs")
    data = b"v 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 3\n"
    body = (
        b'--part\r\nContent-Disposition: form-data; name="mesh"; filename="test.obj"\r\n\r\n'
        + data
        + b"\r\n--part--\r\n"
    )
    handler = object.__new__(web_gui.Handler)
    responses = []
    handler._send = lambda *args: responses.append(args)
    handler.headers = {
        "Content-Length": str(len(body)),
        "Content-Type": "multipart/form-data; boundary=part",
    }
    for route in ("/api/mesh", "/api/generate"):
        handler.path = route
        handler.rfile = BytesIO(body)
        handler.do_POST()
        assert responses[-1][0] == 200
        if route == "/api/mesh":
            assert json.loads(responses[-1][1])["faces"] == [[0, 1, 2]]
            assert not web_gui.OUTPUT_DIR.exists() and not web_gui.UPLOAD_DIR.exists()
    result = json.loads(responses[-1][1])
    assert result["name"] == "test" and result["fold"] is None
    handler.path = result["svg"]
    handler.do_GET()
    assert b"<polygon " in responses[-1][1]


def test_browser_cube_example_generates_square_stock(tmp_path, monkeypatch):
    import json

    monkeypatch.setattr(web_gui, "OUTPUT_DIR", tmp_path / "outputs")
    monkeypatch.setattr(web_gui, "UPLOAD_DIR", tmp_path / "uploads")
    handler = object.__new__(web_gui.Handler)
    responses = []
    handler._send = lambda *args: responses.append(args)
    handler.path = "/api/sample/cube"
    handler.do_GET()
    assert json.loads(responses[-1][1])["name"] == "cube.obj"
    fields = {
        "sample": "cube",
        "mode": "single",
        "paper_shape": "square",
        "write_fold": "on",
    }
    body = (
        "".join(
            f'--form\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n'
            for k, v in fields.items()
        )
        + "--form--\r\n"
    ).encode()
    handler.headers = {
        "Content-Type": "multipart/form-data; boundary=form",
        "Content-Length": str(len(body)),
    }
    handler.path = "/api/generate"
    handler.rfile = BytesIO(body)
    handler.do_POST()
    assert responses[-1][0] == 200
    result = json.loads(responses[-1][1])
    handler.path = result["fold"]
    handler.do_GET()
    doc = json.loads(responses[-1][1])
    assert doc["mo:paperShape"] == "square" and doc["file_frames"]


def test_open_and_browse_generated_strip_result(tmp_path, monkeypatch):
    import json
    from pathlib import Path
    from mac_origamizer.cli import run

    monkeypatch.setattr(web_gui, "OUTPUT_DIR", tmp_path)
    mesh = Path(__file__).parents[1] / "samples" / "cube.obj"
    run(
        str(mesh),
        str(tmp_path / "cube.svg"),
        None,
        0,
        paper_shape="square",
        sheet_method="strip",
    )
    handler = object.__new__(web_gui.Handler)
    responses = []
    handler._send = lambda *args: responses.append(args)

    def get(route):
        handler.path = route
        handler.do_GET()
        return responses[-1][0], json.loads(responses[-1][1])

    status, ref = get("/api/results/cube")
    assert status == 200 and ref["fold"] is None
    status, overview = get(ref["preview"])
    assert (
        status == 200
        and len(overview["tiles"]) >= 12
        and len(json.dumps(overview)) < 10000
    )
    status, paths = get(ref["preview"] + "/3")
    assert status == 200 and {p["kind"] for p in paths} >= {"M", "U"}
    assert get(ref["preview"] + "/9999")[0] == 404
    assert get(ref["preview"] + "/-1")[0] == 404
    assert get("/api/results/%2E%2E%2Fcube")[0] == 404
