# mac-origamizer-open

`mac-origamizer-open` is a small, MIT-licensed, macOS-friendly starter implementation inspired by Origamizer-style workflows.

It reads an OBJ or STL mesh, unfolds a triangular face graph into a 2D paper net, and exports a crease-pattern SVG and optional FOLD JSON file.

This is **not** a full reimplementation of Tomohiro Tachi's Origamizer algorithm. The real Origamizer system includes advanced tuck/molecule generation for folding arbitrary polyhedra. This project is deliberately smaller and open: it is a practical base that can be extended.

## Features

- Runs on macOS with the system Python 3 or Homebrew Python.
- No required third-party dependencies.
- Reads `.obj` and `.stl` files.
- Triangulates polygonal OBJ faces using a simple fan method.
- Builds a face spanning tree and unfolds the mesh into a net.
- Marks crease types:
  - black solid: boundary
  - black dashed: cut
  - red: mountain
  - blue: valley
  - gray: flat
- Writes `.svg` for viewing/printing/cutting.
- Writes `.fold` JSON for origami software pipelines.
- Includes a tiny Tkinter GUI for Mac.
- If your Python has no Tkinter support, automatically falls back to a browser-based local web GUI.

## Install / run on Mac

From this folder:

```bash
poetry run python -m mac_origamizer.cli samples/tetrahedron.obj -o tetrahedron.svg --fold tetrahedron.fold
open tetrahedron.svg
```

Or use the GUI:

```bash
poetry run python -m mac_origamizer.gui
```

If you use pyenv and see `ModuleNotFoundError: No module named '_tkinter'`, the same command now falls back to the browser GUI automatically. You can also launch the browser GUI directly:

```bash
poetry run python -m mac_origamizer.web_gui
```

Optional editable install:

```bash
poetry run python -m pip install -e .
mac-origamizer samples/cube.obj -o cube.svg --fold cube.fold
mac-origamizer-gui
```

## Example

```bash
poetry run python -m mac_origamizer.cli samples/cube.obj -o cube.svg --fold cube.fold
open cube.svg
```

## Algorithm used in this starter version

1. Load OBJ/STL mesh.
2. Convert faces to triangles.
3. Build edge-to-face adjacency.
4. Choose a root face.
5. Build a spanning tree over adjacent faces.
6. Place the root triangle in 2D.
7. Walk the spanning tree and place each neighboring triangle across its shared edge.
8. Treat tree edges as folds and non-tree mesh edges as cuts.
9. Export the net as SVG and FOLD.

This produces a useful paper net, but it does not yet guarantee non-overlap for arbitrary meshes and does not synthesize Origamizer-like tuck molecules.

## Development roadmap

Possible next steps:

- Detect and resolve overlapping faces in the net.
- Add alternative cut-tree optimization to produce nicer layouts.
- Add FOLD import/export roundtripping.
- Add DXF export.
- Add real Origamizer-inspired tuck/molecule construction.
- Add a SwiftUI wrapper or a bundled `.app` using `py2app`/Briefcase.
- Add mesh repair and normal-orientation tools.

## License

MIT License. See `LICENSE`.
