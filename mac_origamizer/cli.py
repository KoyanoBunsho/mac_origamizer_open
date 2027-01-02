from __future__ import annotations

import argparse
from contextlib import ExitStack
from tempfile import NamedTemporaryFile
from pathlib import Path

from .band import Band
from .band_export import write_band
from .exporters import read_fold, write_fold, write_svg
from .mesh import read_mesh, read_obj
from .molecules import build_molecule_mesh
from .single_sheet import single_sheet as make_single_sheet
from .surface_wrap import SurfaceWrap
from .wrap_export import write_wrap
from .tucking import (
    add_edge_tucking_bridges,
    add_experimental_tucking_molecules,
    add_vertex_tucking_molecules,
)
from .unfold import unfold_mesh


UNITS = ("unit", "in", "pt", "m", "cm", "mm", "um", "nm")


def parse_cut(value):
    try:
        a, b = map(int, value.strip().split("-"))
        if a < 0 or b < 0 or a == b:
            raise ValueError
        return min(a, b), max(a, b)
    except ValueError as exc:
        raise ValueError(f"Expected a cut like 2-5, got {value!r}") from exc


def parse_pleat(value):
    edge, sep, width = value.partition(":")
    if not sep:
        raise ValueError("Expected an edge and width like 0-2:0.1")
    return parse_cut(edge), float(width)


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="mac-origamizer",
        description="Generate an Origamizer-inspired paper net / crease pattern from OBJ or STL.",
    )
    p.add_argument("input", help="OBJ/STL mesh or triangulated 2D FOLD pattern")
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
    p.add_argument(
        "--experimental-edge-tucks",
        action="store_true",
        help=(
            "Replace paired cut copies with experimental edge-tucking bridge "
            "creases. This visualizes where no-cut tucking molecules would go, "
            "but it is not a full Origamizer solver."
        ),
    )
    p.add_argument(
        "--experimental-vertex-tucks",
        action="store_true",
        help=(
            "Add experimental vertex-tucking molecule guides that connect "
            "multiple 2D copies of each original mesh vertex."
        ),
    )
    p.add_argument(
        "--experimental-tucks",
        action="store_true",
        help="Enable both experimental edge and vertex tucking molecule guides.",
    )
    p.add_argument(
        "--molecule-report",
        action="store_true",
        help="Include a molecule-mesh summary in warnings/output.",
    )
    p.add_argument(
        "--candidates",
        type=int,
        help="Layouts to compare (default 4 for nets, 16 for single sheets)",
    )
    p.add_argument(
        "--candidate",
        type=int,
        help="Use one layout by zero-based index (Tachi methods: cut tree pruning rounds)",
    )
    p.add_argument(
        "--cut",
        action="append",
        type=parse_cut,
        default=[],
        metavar="U-V",
        help="Force a seam between two zero-based welded vertex indices; repeatable",
    )
    p.add_argument(
        "--flip-side", action="store_true", help="View the reverse side of the sheet"
    )
    p.add_argument(
        "--single-sheet",
        action="store_true",
        help="Construct a convex sheet with folded tuck panels",
    )
    p.add_argument(
        "--paper",
        dest="paper_shape",
        choices=("square", "rectangle", "convex"),
        help="Generate one uncut sheet with this outline (implies --single-sheet)",
    )
    p.add_argument(
        "--sheet-method",
        choices=(
            "auto",
            "exact",
            "tucks",
            "tachi-map",
            "tachi-crimp",
            "tachi",
            "strip",
            "band",
        ),
        help="Single-sheet construction: search (auto), minimum-area direct development of a rational OBJ disk (exact), boundary pockets (tucks), Tachi 2010 2D study (tachi-map), experimental crimp pose (tachi-crimp) or convex 3D verification (tachi), experimental tiles (strip), or one connected band (band, default rectangle)",
    )
    p.add_argument(
        "--pleat",
        type=parse_pleat,
        metavar="U-V:WIDTH",
        help="Insert an edge tuck of this width in single-sheet mode",
    )
    p.add_argument("--unit", choices=UNITS, help="Coordinate unit, without rescaling")
    return p


def run(
    input_path: str,
    output: str | None,
    fold: str | None,
    root_face: int,
    show_faces: bool = True,
    experimental_edge_tucks: bool = False,
    experimental_vertex_tucks: bool = False,
    experimental_tucks: bool = False,
    molecule_report: bool = False,
    *,
    candidates=None,
    candidate=None,
    fixed_cuts=(),
    flip_side=False,
    single_sheet=False,
    paper_shape=None,
    sheet_method=None,
    unit=None,
    pleat=None,
) -> tuple[Path, Path | None, list[str]]:
    single_sheet = single_sheet or paper_shape is not None or sheet_method is not None
    if sheet_method not in (
        None,
        "auto",
        "exact",
        "tucks",
        "tachi-map",
        "tachi-crimp",
        "tachi",
        "strip",
        "band",
    ):
        raise ValueError("Unknown single-sheet construction")
    if sheet_method == "band" and paper_shape is None:
        paper_shape = "rectangle"
    if sheet_method == "strip" and paper_shape is None:
        paper_shape = "square"
    wrap = None
    guides = experimental_tucks or experimental_edge_tucks or experimental_vertex_tucks
    if unit is not None and unit not in UNITS:
        raise ValueError("Unknown coordinate unit")
    if pleat and not single_sheet:
        raise ValueError("An edge pleat requires single-sheet mode")
    if single_sheet and guides:
        raise ValueError(
            "Select a single-sheet pattern or an experimental guide overlay"
        )
    if Path(input_path).suffix.lower() == ".fold":
        if (
            single_sheet
            or guides
            or root_face
            or fixed_cuts
            or flip_side
            or candidate is not None
            or candidates is not None
        ):
            raise ValueError("Mesh layout options require OBJ or STL input")
        pattern = read_fold(input_path)
    else:
        if sheet_method == "exact":
            if Path(input_path).suffix.lower() != ".obj":
                raise ValueError("Exact development requires an OBJ disk.")
            mesh = read_obj(input_path, exact=True)
        else:
            mesh = read_mesh(input_path)
        candidates = (16 if single_sheet else 4) if candidates is None else candidates
        generate = make_single_sheet if single_sheet else unfold_mesh
        wrap_allowed = paper_shape in ("square", "rectangle") and not (
            fixed_cuts or pleat or candidate is not None or flip_side
        )
        if sheet_method in ("strip", "band") and not wrap_allowed:
            raise ValueError(
                "帯状の折り込みは正方形・長方形に対応します。切断辺・ひだ・展開候補・裏面指定はコンパクトな展開候補用です。"
            )
        if sheet_method in ("strip", "band"):
            wrap = (
                Band(mesh, root_face)
                if sheet_method == "band"
                else SurfaceWrap(mesh, root_face, paper_shape)
            )
        else:
            try:
                pattern = generate(
                    mesh,
                    root_face,
                    candidates=candidates,
                    candidate=candidate,
                    fixed_cuts=fixed_cuts,
                    flip_side=flip_side,
                    **(
                        {
                            "pleat": pleat,
                            "paper_shape": paper_shape or "convex",
                            "method": sheet_method or "auto",
                        }
                        if single_sheet
                        else {}
                    ),
                )
            except ValueError as exc:
                if not (
                    wrap_allowed
                    and sheet_method in ("auto", None)
                    and str(exc).startswith("No single-sheet solution")
                ):
                    raise
                wrap = SurfaceWrap(mesh, root_face, paper_shape)
    if unit and wrap is None:
        pattern.unit = unit
    report_warnings: list[str] = []
    if molecule_report and wrap is None:
        if pattern.surface_sources is None:
            molecule_mesh = build_molecule_mesh(pattern)
            report_warnings.append("Molecule mesh: " + molecule_mesh.summary())
            report_warnings.extend(molecule_mesh.warnings)
        else:
            tucks = pattern.surface_sources.count(None)
            report_warnings.append(
                f"{len(pattern.faces) - tucks} surface panels, {tucks} tuck panels."
            )
    if experimental_tucks:
        pattern = add_experimental_tucking_molecules(pattern)
    else:
        if experimental_edge_tucks:
            pattern = add_edge_tucking_bridges(pattern)
        if experimental_vertex_tucks:
            pattern = add_vertex_tucking_molecules(pattern)
    svg_path = Path(output) if output else Path(input_path).with_suffix(".svg")
    fold_path = Path(fold) if fold else None
    paths = [svg_path] + ([fold_path] if fold_path else [])
    resolved = [p.resolve() for p in (Path(input_path), *paths)]
    if len(set(resolved)) != len(resolved):
        raise ValueError("The input, SVG and FOLD paths must be distinct")
    with ExitStack() as cleanup:
        pending = []
        for path in paths:
            if path.is_dir():
                raise ValueError(f"Output is a directory: {path}")
            with NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
                staged = Path(tmp.name)
            cleanup.callback(staged.unlink, missing_ok=True)
            pending.append((staged, path))
        if isinstance(wrap, Band):
            report_warnings.extend(
                write_band(
                    wrap,
                    paper_shape,
                    pending[0][0],
                    pending[1][0] if fold_path else None,
                    unit or "unit",
                )
            )
        elif wrap is not None:
            report_warnings.extend(wrap.warnings)
            write_wrap(
                wrap,
                pending[0][0],
                pending[1][0] if fold_path else None,
                unit or "unit",
            )
        else:
            report_warnings.extend(pattern.warnings)
            write_svg(pattern, pending[0][0], show_faces=show_faces)
            if fold_path:
                write_fold(pattern, pending[1][0])
        for staged, path in pending:
            staged.replace(path)
    return svg_path, fold_path, report_warnings


def main(argv: list[str] | None = None) -> int:
    parser = build_arg_parser()
    args = parser.parse_args(argv)
    try:
        svg_path, fold_path, warnings = run(
            args.input,
            args.output,
            args.fold,
            args.root_face,
            not args.no_face_fill,
            args.experimental_edge_tucks,
            args.experimental_vertex_tucks,
            args.experimental_tucks,
            args.molecule_report,
            candidates=args.candidates,
            candidate=args.candidate,
            fixed_cuts=args.cut,
            flip_side=args.flip_side,
            single_sheet=args.single_sheet,
            paper_shape=args.paper_shape,
            sheet_method=args.sheet_method,
            unit=args.unit,
            pleat=args.pleat,
        )
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    print(f"Wrote SVG: {svg_path}")
    if fold_path:
        print(f"Wrote FOLD: {fold_path}")
    for w in warnings:
        print(f"Warning: {w}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
