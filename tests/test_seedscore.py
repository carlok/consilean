"""The scores of seeds and the ranking of hits."""

import math
import random

import pytest

from consilean.anonhash.seedscore import FEATURES, Seed, combined, distance, fit, interval, rarity, share_on_top, solve, values

STATEMENTS = [{"Eq", "a"}, {"Eq", "b"}, {"Eq", "a", "b"}, {"Eq"}]
RARE = rarity(STATEMENTS)


def test_what_every_statement_has_weighs_nothing() -> None:
    assert RARE["Eq"] == 0
    assert distance({"Eq", "a"}, {"Eq", "b"}, RARE) == 1
    assert distance({"Eq", "a"}, {"a"}, RARE) == 0
    assert distance({"Eq"}, {"Eq"}, RARE) == 0


def test_the_newest_parent_is_compared_with_the_others() -> None:
    users = {0: frozenset({7, 8}), 1: frozenset({8, 9}), 2: frozenset({7, 8, 9})}
    got = values(Seed("s", (0, 1, 2), 10, 99, ("Eq", "a")), users, STATEMENTS, RARE)
    assert got["use"] == pytest.approx(math.log(1 + 2))
    assert got["bridge"] == pytest.approx(0.5)
    assert got["surprise"] == pytest.approx(math.log(100) - math.log(10))
    assert got["short"] == -10
    assert got["popular"] == pytest.approx((2 * math.log(3) + math.log(4)) / 3)
    assert got["common"] == pytest.approx(-math.log(2) / 2)


def test_an_equal_score_is_not_on_top() -> None:
    others = [float(i) for i in range(100)]
    assert share_on_top([89.0, 89.5, 99.0, 0.0], others) == 0.5
    assert share_on_top([1.0] * 5, [1.0] * 50) == 0


def test_the_fit_finds_the_feature_that_matters() -> None:
    g = random.Random(0)
    rows = [{f: g.gauss(0, 1) for f in FEATURES} for _ in range(600)]
    hit = [r["use"] + g.gauss(0, 0.3) > 1.2 for r in rows]
    model = fit(rows, hit)
    weights = dict(zip(FEATURES, model["weights"], strict=True))
    assert weights["use"] > 5 * max(abs(weights["surprise"]), abs(weights["bridge"]))
    score = [combined(r, model) for r in rows]
    assert share_on_top([s for s, h in zip(score, hit, strict=True) if h], [s for s, h in zip(score, hit, strict=True) if not h]) > 0.8


def test_solve_and_interval() -> None:
    assert solve([[0.0, 2.0], [1.0, 1.0]], [4.0, 5.0]) == pytest.approx([3.0, 2.0])
    low, high = interval(15, 30)
    assert low == pytest.approx(0.3315, abs=1e-3) and high == pytest.approx(0.6685, abs=1e-3)
