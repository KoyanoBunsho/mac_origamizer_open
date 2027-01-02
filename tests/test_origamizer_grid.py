import json

import pytest

from mac_origamizer.origamizer_grid import check_mesh, main, make_instance
from mac_origamizer.origamizer_value import compute
from scripts.verify_grid import audit, hamilton, normalized


SQUARE = [(0, 0), (1, 0), (1, 1), (0, 1)]


def test_translation_and_budget(tmp_path, capsys):
    sites = tmp_path / "grid.json"
    sites.write_text(json.dumps([(x + 10**80, y - 42) for x, y in reversed(SQUARE)]))
    main([str(sites)])
    target = json.loads(capsys.readouterr().out)
    assert target == make_instance(SQUARE)
    assert target["gap_YES"] < target["B"] < target["gap_NO"]
    # The general area tests do not certify this reduction's upper bound.
    result = compute(
        target["vertices"], target["faces"], target["epsilon"], budget=target["B"]
    )
    assert result["decision"] == "UNKNOWN"
    target["faces"][0].reverse()
    with pytest.raises(AssertionError):
        check_mesh(target)


def test_fixed_no_and_bad_input():
    fixed = normalized([])
    assert not hamilton(fixed, True)
    for sites in [[(1, 1)], SQUARE + [(x + 5, y) for x, y in SQUARE]]:
        assert normalized(sites) == fixed
    for bad in [[(True, 1)], [(0, 1.0)], [(1,)], SQUARE * 2]:
        with pytest.raises(ValueError):
            make_instance(bad)


def test_exhaustive_grid_audit():
    assert audit() == {
        "graphs": 382,
        "yes": 196,
        "no": 186,
        "unique_targets": 284,
        "yes_witnesses": 131,
        "panel_lifts": 21911,
    }


def test_stretched_instances():
    from scripts.verify_grid import audit_stretch

    assert len(audit_stretch()) == 20


def test_comb_example(capsys):
    from fractions import Fraction as F

    main(["--example", "--ratio", "1e-30", "--audit-yes"])
    target = json.loads(capsys.readouterr().out)
    assert target["stretch"] == 10**30
    assert target["audit"]["low_excursions"] == 8
    assert target["audit"]["checked_faces"] == len(target["faces"]) == 110
    assert F(target["relative_error_upper_bound"]) == F(1, 3435973836800 * 10**30)
    assert make_instance(SQUARE, ratio="3/7") == make_instance(SQUARE, stretch=3)
    for kw in [
        dict(ratio=0),
        dict(ratio=-1),
        dict(stretch=False),
        dict(stretch=0),
        dict(stretch=1.5),
        dict(ratio=0.1),
        dict(ratio=1, stretch=2),
    ]:
        with pytest.raises(ValueError):
            make_instance(SQUARE, **kw)
