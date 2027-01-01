import pytest

np = pytest.importorskip("numpy")
pytest.importorskip("scipy")

from scripts.verify_bunny import (  # noqa: E402
    check_disk,
    margins,
    minimum_square,
    pin,
    rigid_check,
    sample,
)


def test_square_and_flat_reflections():
    # For a thin rectangle the optimum falls between hull-edge events.
    hull, side, _ = minimum_square(np.array([[0, 0], [4, 0], [4, 1], [0, 1]]))
    assert side == pytest.approx(5 / np.sqrt(2))
    diamond = np.array([[0.5, 0], [1, 0.5], [0.5, 1], [0, 0.5]])
    flat, _ = margins(diamond)
    assert flat["folds"] == 4
    assert flat["margin_fraction"] == pytest.approx(0.5)
    assert flat["max_overhang"] < 1e-12
    square, _, _ = minimum_square(np.array([[0, 0], [1, 0], [1, 1], [0, 1]]))
    assert margins(square)[0]["folds"] == 0


def test_pin_outside_triangle_and_tolerance():
    triangle = np.array([[0, 0], [1, 0], [0, 1]])
    target = np.array([[1, 2, 3], [1, 2, 4], [2, 2, 3]])
    center, radius = pin(np.array([-1, 2]), triangle, target, 1e-10)
    assert np.allclose(center, [3, 2, 2])
    assert 0 < radius < 1e-4


def test_sample_rigidity_and_flat_control():
    doc, target = sample()
    assert check_disk(doc)["panels"] == 58027
    paper = np.asarray(doc["vertices_coords"])
    fixed = [
        face
        for face, src in zip(
            doc["faces_vertices"], doc["faces_mo:surface"], strict=True
        )
        if src is not None
    ]
    planar = np.pad(paper[fixed], ((0, 0), (0, 0), (0, 1)))
    valid = rigid_check(doc, planar, 1e-10, across_joins=True)
    assert valid["checked_edges"] > 0
    assert valid["conflicting_vertices"] == valid["conflicting_edges"] == 0
    # The obstruction persists even with looser tolerances and no
    # constraints across joined pairs of triangles.
    direct = rigid_check(doc, target, 1e-6, across_joins=False)
    assert direct["conflicting_vertices"] > 0
    witness = next(
        h for h in direct["edge_witnesses"] if h["vertices"] == [29253, 29254]
    )
    assert witness["target"] - witness["error_bound"] > 10 * witness["paper"]
