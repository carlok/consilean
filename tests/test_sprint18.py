"""Hits and random seeds: how they are matched, mixed and judged."""

import random

import pytest

from consilean.anonhash.sprint18 import Row, choose, judge, shares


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
