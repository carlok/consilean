"""Hits and random seeds: how they are matched, mixed and judged."""

import random

import pytest

from consilean.anonhash.sprint18 import Row, choose, judge, render, shares


def test_shares_add_up_and_keep_the_proportions() -> None:
    strata = [(1, "rewrite")] * 2 + [(1, "discharge")] * 4 + [(2, "rewrite")]
    got = shares(strata, 3000)
    assert sum(got.values()) == 3000
    assert got == {(1, "rewrite"): 857, (1, "discharge"): 1714, (2, "rewrite"): 429}


def test_no_random_seed_is_used_in_both_halves() -> None:
    hit = Row("Hit.0", (1, "rewrite"), ("a", "b"), "later")
    drawn = [Row(f"s{i}", (1, "rewrite"), ("a", "b")) for i in range(20)]
    others = choose({"development": [hit], "test": [hit]}, drawn, 10, random.Random(0))
    assert len({r.name for rows in others.values() for r in rows}) == 20
    with pytest.raises(ValueError):
        choose({"development": [hit], "test": [hit]}, drawn, 11, random.Random(0))


def test_both_predictions_are_judged() -> None:
    known = [(True, (1, "rewrite"), 0.0)] * 4 + [(False, (1, "rewrite"), 0.0)] * 100
    others = [float(i) for i in range(100)]
    low = [0.0] * 4 + others
    columns = {name: low for name in ("surprise", "use", "bridge", "short", "common")}
    columns["score"] = [100.0, 100.0, 95.0, 0.0, *others]
    columns["popular"] = [100.0, 100.0, 0.0, 0.0, *others]
    got = judge(columns, known, [True] * 4 + [False] * 100)
    assert got["shares"]["score"] == 0.75 and got["best dull"] == "popular"
    assert got["holds"] == [True, True]
    assert got["parents already together"] == [1.0, 0.0]


def test_the_report_says_which_prediction_failed() -> None:
    known = [(True, (1, "rewrite"), 0.0)] * 4 + [(False, (1, "rewrite"), 0.0)] * 100
    others = [float(i) for i in range(100)]
    columns = {name: [100.0, 100.0, 100.0, 0.0, *others] for name in ("score", "surprise", "use", "bridge", "short", "common", "popular")}
    got = judge(columns, known, [False] * 104)
    assert got["holds"] == [True, False]
    fitted = {"model": {"weights": [0.1, 2.0, -1.0]}, "development": got | {"level 1 hits in a million draws": 0.4}}
    text = render(fitted, got)
    assert "**H19 does not hold.**" in text and "| 1.5 | 1.00 | fails |" in text and "| 0.50 | 0.75 | holds |" in text
    later = render(fitted, got, 19)
    assert "**H20 does not hold.**" in later and "container/sprint19.sh" in later and "H19" not in later
