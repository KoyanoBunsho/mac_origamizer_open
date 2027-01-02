"""Audit the bundled Bunny and optionally export a reduced Tachi 2010 map.

Run python3 -m scripts.verify_exact [--export-dir build/exact].
The determinant witnesses use the OBJ decimals. The separate map experiment
uses the same floating-point tests as the ordinary tachi-map generator.
"""

import argparse
from collections import Counter
import json
from pathlib import Path

from mac_origamizer.exporters import write_fold, write_svg
from mac_origamizer.geometry import Vec3
from mac_origamizer.mesh import Mesh, read_obj
from mac_origamizer.origamizer_exact import trivalent_obstructions
from mac_origamizer.tachi import Mapping, _cuts, _schema
from mac_origamizer.tachi_diagram import _split, diagram
from scripts.verify_bunny import check_disk

BUNNY = Path(__file__).resolve().parents[1] / "mac_origamizer/static/bunny.obj"


def verify(root=1200, prune=51, export_dir=None):
    source = read_obj(BUNNY, exact=True)
    xyz = [(p.x, p.y, p.z) for p in source.vertices]
    mesh = Mesh([Vec3(*map(float, p)) for p in xyz], source.faces)
    cuts = _cuts(mesh, root, set(), prune)
    blocked = trivalent_obstructions(xyz, mesh.faces, cuts)
    m = Mapping(*_schema(mesh, cuts))
    m.rotate()
    m.translate()
    m.refine()
    m.place(mesh, root)
    initial, _, _ = _split(m)
    reduced, _, _ = _split(m, compact=True)
    counts = [len(pairs) - 1 for pairs in reduced]
    # Repeat the global checks from fresh rings and reconstruct all cells.
    verified, _, conflicts = _split(m, counts)
    if conflicts or verified != reduced:
        raise ValueError("The reduced subdivision is inconsistent.")
    result = dict(
        root_face=root,
        prune=prune,
        mesh_warnings=source.warnings,
        vertices=len(xyz),
        edges=len(mesh.edges()),
        faces=len(mesh.faces),
        cut_disk_vertices=len(m.fans),
        cut_disk_edges=m.n,
        trivalent_obstructions=[
            dict(center=i, neighbors=neighbors, determinant=str(det))
            for i, neighbors, det in blocked
        ],
        straight_edges=int(sum(m.theta[: m.n] == 0)),
        minimum_absolute_turn=float(min(abs(m.theta[: m.n]))),
        original_intervals=sum(len(pairs) - 1 for pairs in initial),
        reduced_intervals=sum(counts),
        remaining_violations=conflicts,
        intervals_histogram=dict(sorted(Counter(counts).items())),
    )
    pattern = diagram(m, counts)
    if Counter(i for i in pattern.surface_sources if i is not None) != Counter(
        range(len(mesh.faces))
    ):
        raise ValueError(
            "The reduced map does not contain every target face exactly once."
        )
    result["panels"] = len(pattern.faces)
    if export_dir is not None:
        export_dir.mkdir(parents=True, exist_ok=True)
        pattern.tachi = True
        pattern.warnings.append("Local reduction of equal arc subdivisions. 2D only.")
        fold = export_dir / "bunny-reduced.fold"
        write_fold(pattern, fold)
        result["disk"] = check_disk(json.loads(fold.read_text()))
        write_svg(pattern, export_dir / "bunny-reduced.svg")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root-face", type=int, default=1200)
    parser.add_argument("--prune", type=int, default=51)
    parser.add_argument("--export-dir", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.root_face, args.prune, args.export_dir), indent=2))
