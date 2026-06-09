from __future__ import annotations

import argparse
from pathlib import Path

from .exporters import write_fold, write_svg
from .mesh import read_mesh
from .unfold import unfold_mesh


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="mac-origamizer",
        description="Generate an Origamizer-inspired paper net / crease pattern from OBJ or STL.",
    )
    p.add_argument("input", help="Input triangular or polygonal .obj, or .stl mesh")
    p.add_argument(
        "-o", "--output", help="Output SVG path. Defaults to input name + .svg"
    )
    p.add_argument("--fold", help="Optional .fold JSON output path")
    p.add_argument(
        "--root-face", type=int, default=0, help="Root face index for the net"
    )
    p.add_argument(
        "--no-face-fill", action="store_true", help="Do not shade face interiors in SVG"
    )
    return p


def run(
    input_path: str,
    output: str | None,
    fold: str | None,
    root_face: int,
    show_faces: bool = True,
) -> tuple[Path, Path | None, list[str]]:
    mesh = read_mesh(input_path)
    pattern = unfold_mesh(mesh, root_face=root_face)
    svg_path = Path(output) if output else Path(input_path).with_suffix(".svg")
    write_svg(pattern, svg_path, show_faces=show_faces)
    fold_path = None
    if fold:
        fold_path = Path(fold)
        write_fold(pattern, fold_path)
    return svg_path, fold_path, pattern.warnings


def main(argv: list[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    svg_path, fold_path, warnings = run(
        args.input, args.output, args.fold, args.root_face, not args.no_face_fill
    )
    print(f"Wrote SVG: {svg_path}")
    if fold_path:
        print(f"Wrote FOLD: {fold_path}")
    for w in warnings:
        print(f"Warning: {w}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
