from fractions import Fraction

import pytest

pytest.importorskip("numpy")
pytest.importorskip("scipy")
from scripts.verify_exact import verify  # noqa: E402


def test_bunny_obstructions_and_smaller_valid_subdivision(tmp_path):
    result = verify(export_dir=tmp_path)
    assert result["vertices"] - result["edges"] + result["faces"] == -2
    assert result["cut_disk_vertices"] - result["cut_disk_edges"] + result["faces"] == 1
    blocked = result["trivalent_obstructions"]
    assert len(blocked) == 16
    assert blocked[0]["center"] == 114
    assert blocked[0]["neighbors"] == (90, 104, 121)
    assert Fraction(blocked[0]["determinant"]) == Fraction(-4047498386649613, 10**24)
    assert result["straight_edges"] == 0
    assert result["reduced_intervals"] < result["original_intervals"]
    assert result["remaining_violations"] == 0
    assert result["disk"]["panels"] == result["panels"]
    assert result["disk"]["relative_area_error"] < 1e-9
