# Mac quick start

## 1. Unzip

Unzip `mac_origamizer_open.zip` anywhere, for example your Desktop.

## 2. Run the GUI

Double-click:

```text
Run_GUI.command
```

If macOS blocks it, open Terminal and run:

```bash
cd /path/to/mac_origamizer_open
chmod +x Run_GUI.command
./Run_GUI.command
```

## 3. Run from Terminal

```bash
cd /path/to/mac_origamizer_open
python3 -m mac_origamizer.cli samples/tetrahedron.obj -o tetrahedron.svg --fold tetrahedron.fold
open tetrahedron.svg
```

## 4. Optional install

```bash
python3 -m pip install -e .
mac-origamizer samples/cube.obj -o cube.svg --fold cube.fold
```

## Notes

- Use Python 3.10 or later. No additional runtime packages are required.
- The GUI uses Tkinter, which is included in most macOS Python installs.
- This is an open starter implementation, not the original proprietary Origamizer application.


## pyenv Python and `_tkinter` errors

If this happens:

```text
ModuleNotFoundError: No module named '_tkinter'
```

your pyenv Python was built without Tk support. The app now handles this by falling back to a local browser GUI:

```bash
python3 -m mac_origamizer.gui
# or directly:
python3 -m mac_origamizer.web_gui
```

Then open the URL printed in Terminal, usually:

```text
http://127.0.0.1:8765/
```

To choose where the web GUI saves SVG and FOLD files, run:

```bash
python3 -m mac_origamizer.web_gui --output-dir ~/Desktop/origami
```

Select the cube sample (立方体) and click **展開図を生成** to see the crease pattern for an uncut square. For your own mesh, select **一枚紙** and choose the paper shape under **用紙の形**. Use **書き出し** to download the SVG or FOLD file.

The command-line version does not need Tkinter:

```bash
python3 -m mac_origamizer.cli samples/tetrahedron.obj -o tetrahedron.svg --fold tetrahedron.fold
```

Optional: to rebuild pyenv Python with Tk support, install Tcl/Tk with Homebrew and reinstall Python. The browser GUI is usually easier.
