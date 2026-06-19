from __future__ import annotations

from pathlib import Path

from .cli import run

try:
    import tkinter as tk
    from tkinter import filedialog, messagebox, ttk
except ModuleNotFoundError:
    tk = None  # type: ignore[assignment]


if tk is not None:

    class App(tk.Tk):
        def __init__(self) -> None:
            super().__init__()
            self.title("Mac Origamizer Open")
            self.geometry("680x360")
            self.resizable(False, False)
            self.input_var = tk.StringVar()
            self.output_var = tk.StringVar()
            self.fold_var = tk.BooleanVar(value=True)
            self.tucks_var = tk.BooleanVar(value=False)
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
            ttk.Checkbutton(
                opts,
                text="Experimental tucks",
                variable=self.tucks_var,
            ).pack(side="left", padx=(24, 0))

            ttk.Button(
                self, text="Generate crease pattern", command=self.generate
            ).pack(anchor="w", **pad)

            note = (
                "This is an open starter implementation, not a byte-for-byte clone of Origamizer.\n"
                "It creates a paper net by cutting non-tree mesh edges. Red = mountain, blue = valley, dashed black = cut."
            )
            ttk.Label(self, text=note, foreground="#555").pack(anchor="w", **pad)

        def choose_input(self) -> None:
            path = filedialog.askopenfilename(
                filetypes=[("3D mesh", "*.obj *.stl"), ("All files", "*.*")]
            )
            if not path:
                return
            self.input_var.set(path)
            if not self.output_var.get():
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
                svg, fold, warnings = run(
                    input_path,
                    output_path,
                    fold_path,
                    self.root_var.get(),
                    experimental_tucks=self.tucks_var.get(),
                )
            except Exception as e:
                messagebox.showerror("Generation failed", str(e))
                return
            msg = f"Wrote:\n{svg}"
            if fold:
                msg += f"\n{fold}"
            if warnings:
                msg += "\n\nWarnings:\n" + "\n".join(warnings)
            messagebox.showinfo("Done", msg)

else:
    App = None  # type: ignore[assignment]


def main() -> None:
    if tk is None:
        print("Tkinterが使えないPythonなので、ブラウザ版GUIを起動します。")
        from .web_gui import main as web_main

        web_main([])
        return
    App().mainloop()  # type: ignore[union-attr]


if __name__ == "__main__":
    main()
