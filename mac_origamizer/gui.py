from __future__ import annotations

from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from xml.etree import ElementTree

from .cli import parse_cut, parse_pleat, run

try:
    import tkinter as tk
    from tkinter import filedialog, messagebox, ttk
except ImportError:
    tk = None  # type: ignore[assignment]


if tk is not None:

    class App(tk.Tk):
        def __init__(self) -> None:
            super().__init__()
            self.title("Mac Origamizer Open")
            self.geometry("750x730")
            self.executor = ThreadPoolExecutor(max_workers=1)
            self.protocol("WM_DELETE_WINDOW", self.close)
            self.input_var = tk.StringVar()
            self.output_var = tk.StringVar()
            self.fold_var = tk.BooleanVar(value=True)
            self.mode_var = tk.StringVar(value="Paper net")
            self.candidate_var = tk.StringVar()
            self.pleat_var = tk.StringVar()
            self.cuts_var = tk.StringVar()
            self.root_var = tk.IntVar(value=0)
            self._build_ui()

        def _build_ui(self) -> None:
            pad = {"padx": 14, "pady": 8}
            title = ttk.Label(
                self,
                text="Origamizer-inspired crease-pattern generator",
                font=("Helvetica", 18, "bold"),
            )
            title.pack(anchor="w", **pad)

            frame = ttk.Frame(self)
            frame.pack(fill="x", **pad)

            ttk.Label(frame, text="Input OBJ/STL").grid(row=0, column=0, sticky="w")
            ttk.Entry(frame, textvariable=self.input_var, width=70).grid(
                row=1, column=0, sticky="we", padx=(0, 8)
            )
            ttk.Button(frame, text="Choose…", command=self.choose_input).grid(
                row=1, column=1
            )

            ttk.Label(frame, text="Output SVG").grid(
                row=2, column=0, sticky="w", pady=(12, 0)
            )
            ttk.Entry(frame, textvariable=self.output_var, width=70).grid(
                row=3, column=0, sticky="we", padx=(0, 8)
            )
            ttk.Button(frame, text="Save as…", command=self.choose_output).grid(
                row=3, column=1
            )

            opts = ttk.Frame(self)
            opts.pack(fill="x", **pad)
            ttk.Label(opts, text="Root face").pack(side="left")
            ttk.Spinbox(
                opts, from_=0, to=999999, textvariable=self.root_var, width=8
            ).pack(side="left", padx=(8, 24))
            ttk.Checkbutton(opts, text="Also write .fold", variable=self.fold_var).pack(
                side="left"
            )
            ttk.Combobox(
                opts,
                state="readonly",
                textvariable=self.mode_var,
                width=18,
                values=(
                    "Paper net",
                    "Square sheet",
                    "Rectangular sheet",
                    "Single sheet",
                    "Tuck guides",
                ),
            ).pack(side="left", padx=12)

            settings = ttk.Frame(self)
            settings.pack(fill="x", **pad)
            ttk.Label(settings, text="Candidate (blank = auto)").pack(side="left")
            ttk.Entry(settings, textvariable=self.candidate_var, width=4).pack(
                side="left", padx=6
            )
            ttk.Label(settings, text="Fixed cuts (e.g. 0-3, 2-5)").pack(
                side="left", padx=6
            )
            ttk.Entry(settings, textvariable=self.cuts_var).pack(
                side="left", fill="x", expand=True
            )
            ttk.Label(settings, text="Pleat (edge:width)").pack(side="left", padx=6)
            ttk.Entry(settings, textvariable=self.pleat_var, width=10).pack(side="left")
            self.generate_button = ttk.Button(
                self, text="Generate crease pattern", command=self.generate
            )
            self.generate_button.pack(anchor="w", **pad)
            self.progress = ttk.Progressbar(self, mode="indeterminate")
            self.progress.pack(fill="x", padx=14)
            self.canvas = tk.Canvas(
                self, background="white", height=240, highlightthickness=0
            )
            self.canvas.pack(fill="both", expand=True, **pad)
            self.details = tk.Text(self, height=5, wrap="word", state="disabled")
            self.details.pack(fill="x", **pad)

        def close(self):
            self.executor.shutdown(wait=False, cancel_futures=True)
            self.destroy()

        def show_details(self, text):
            self.details.configure(state="normal")
            self.details.delete("1.0", "end")
            self.details.insert("end", text)
            self.details.configure(state="disabled")

        def choose_input(self) -> None:
            path = filedialog.askopenfilename(
                filetypes=[("3D mesh", "*.obj *.stl"), ("All files", "*.*")]
            )
            if not path:
                return
            previous = self.input_var.get()
            self.input_var.set(path)
            if (
                not self.output_var.get()
                or previous
                and self.output_var.get() == str(Path(previous).with_suffix(".svg"))
            ):
                self.output_var.set(str(Path(path).with_suffix(".svg")))

        def choose_output(self) -> None:
            path = filedialog.asksaveasfilename(
                defaultextension=".svg", filetypes=[("SVG", "*.svg")]
            )
            if path:
                self.output_var.set(path)

        def generate(self) -> None:
            input_path = self.input_var.get().strip()
            output_path = self.output_var.get().strip()
            if not input_path:
                messagebox.showerror(
                    "Missing input", "Choose an OBJ or STL file first."
                )
                return
            if not output_path:
                output_path = str(Path(input_path).with_suffix(".svg"))
                self.output_var.set(output_path)
            fold_path = (
                str(Path(output_path).with_suffix(".fold"))
                if self.fold_var.get()
                else None
            )
            try:
                candidate = self.candidate_var.get().strip()
                future = self.executor.submit(
                    run,
                    input_path,
                    output_path,
                    fold_path,
                    self.root_var.get(),
                    pleat=parse_pleat(self.pleat_var.get())
                    if self.pleat_var.get().strip()
                    else None,
                    candidate=int(candidate) if candidate else None,
                    fixed_cuts=[
                        parse_cut(s)
                        for s in self.cuts_var.get().split(",")
                        if s.strip()
                    ],
                    single_sheet=self.mode_var.get() == "Single sheet",
                    paper_shape={
                        "Square sheet": "square",
                        "Rectangular sheet": "rectangle",
                    }.get(self.mode_var.get()),
                    experimental_tucks=self.mode_var.get() == "Tuck guides",
                )
            except (ValueError, tk.TclError) as exc:
                messagebox.showerror("Invalid layout option", str(exc))
                return
            self.generate_button.state(["disabled"])
            self.progress.start()
            self.canvas.delete("all")
            self.show_details("Generating…")
            self.after(80, self.finish, future)

        def finish(self, future):
            if not future.done():
                self.after(80, self.finish, future)
                return
            self.progress.stop()
            self.generate_button.state(["!disabled"])
            try:
                svg, fold, warnings = future.result()
                doc = ElementTree.parse(svg)
                scale = (
                    min(self.canvas.winfo_width(), self.canvas.winfo_height()) / 1000
                )
                for line in doc.iter("{http://www.w3.org/2000/svg}line"):
                    coords = [
                        float(line.attrib[k]) * scale for k in ("x1", "y1", "x2", "y2")
                    ]
                    dash = tuple(map(int, line.get("stroke-dasharray", "").split()))
                    self.canvas.create_line(*coords, fill=line.get("stroke"), dash=dash)
                self.show_details(
                    "\n".join([str(svg), *([str(fold)] if fold else []), *warnings])
                )
            except Exception as exc:
                self.show_details(str(exc))
                messagebox.showerror("Generation failed", str(exc))

else:
    App = None  # type: ignore[assignment]


def main() -> None:
    if tk is not None:
        try:
            app = App()
        except tk.TclError as exc:
            print(f"Tkの初期化に失敗しました。{exc}")
        else:
            app.mainloop()
            return

    from .web_gui import main as web_main

    print("ブラウザ版GUIを起動します。")
    web_main([])


if __name__ == "__main__":
    main()
