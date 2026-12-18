"""Later twins, what counts as listed, and where the finder points."""

import pytest

from consilean.anonhash import render11
from consilean.anonhash.score import GoldEntry, Table
from consilean.anonhash.sprint10 import links
from consilean.anonhash.sprint11 import NO_PAIR, came_true, interval, later_twins, pointing, score_twins
from tests.test_sprint10 import hole


def table(*names: str) -> Table:
    out = Table()
    for name in names:
        out.add(name, "M", "theorem", False, 1, name, ())
    return out


def test_a_later_twin_is_new_could_be_stated_and_has_an_unchanged_source() -> None:
    old = table("s", "had", "had_t", "changed", "gone", "there", "x")
    new = table("s", "t", "had", "t2", "changed", "t3", "gone", "t4", "there", "t5", "x", "t6", "fresh", "t7", "r", "t8")
    given = {
        "s": ("there", "ks", "s"),
        "had": ("there", "kh", "had"),
        "had_t": ("not there", "kt", ""),
        "changed": ("not there", "kc", ""),
        "gone": ("missing constant", "", "C"),
        "there": ("there", "kr", "there"),
        "x": ("there", "kx", "x"),
    }
    # The finder's own hole for the twin `t` is in the same file. It must not hide the twin.
    given["Consilean.Statement.0.0"] = ("there", "nt", "t")
    here = {name: (f"n{name}", "") for name in new.name}
    here |= {"s": ("ks", ""), "had": ("kh", ""), "there": ("kr", ""), "x": ("kx", ""), "t5": ("kt", ""), "t6": ("n6", "New")}
    pairs = [("s", "t"), ("had", "t2"), ("changed", "t3"), ("gone", "t4"), ("there", "t5"), ("x", "t6"), ("fresh", "t7"), ("s", "s")]
    gold = [GoldEntry(a, b, "", False) for a, b in pairs] + [GoldEntry("r", "t8", "1 2", False)]
    twins, dropped = later_twins(old, new, [GoldEntry("had", "had_t", "", False)], gold, given, here)
    assert twins == [("s", "t")]
    assert dropped == {
        "the twin is older": 1,
        "the source changed": 2,
        "an older theorem has the statement": 1,
        "the statement needs a newer constant": 1,
        "the source is new": 1,
    }


def test_a_twin_is_listed_through_either_way_of_writing_the_hole() -> None:
    holes = [{**hole("h1", "a", "open"), "name": "Consilean.Statement.0.0"}, {**hole("h2", "b", "filled"), "name": "Consilean.Statement.0.1"}]
    given = {
        "Consilean.Statement.0.0": ("not there", "k1", ""),
        "Consilean.Statement.0.1": ("missing constant", "", "C"),
        "Consilean.Shown.0.1": ("there", "k2", "t2"),
    }
    here = {f"t{i}": (f"k{i}", "") for i in range(1, 5)}
    result = score_twins([(c, f"t{i}") for i, c in enumerate("abcd", 1)], here, holes, given, {"c": [("no entry", "X")]})
    assert [row["found"] for row in result["rows"]] == ["open", "filled", "a constant has no entry", NO_PAIR]
    assert (result["listed"], result["filled"], result["share"]) == (2, 1, 0.5)


def test_pointing_compares_filled_holes_with_the_rest_of_the_linked_pairs() -> None:
    linked = links([GoldEntry("K", "L", "", False)])
    attempts = [
        ("a", "K", "L", "hole", "s1"),
        ("b", "K", "L", "hole", "s2"),
        ("c", "K", "L", "no entry", "X"),
        ("d", "K", "L", "known", "T"),
        ("d", "L", "K", "no entry", "X"),
        ("e", "K", "M", "hole", "s3"),
        ("f", "K", "L", "hole", "s1"),
    ]
    holes = [hole("s1", "a", "filled"), hole("s2", "b", "open"), hole("s3", "e", "filled", pair=("K", "M"))]
    data = pointing(attempts, holes, linked, {"a", "c", "e"})
    assert (data["tried"], data["already_there"], data["flagged"], data["others"]) == (5, 1, 2, 2)
    assert (data["flagged_gained"], data["others_gained"], data["ratio"]) == (1, 1, 1.0)
    assert pointing(attempts, holes, linked, {"a"})["ratio"] is None


def test_a_hole_came_true_when_the_newer_library_states_it() -> None:
    holes = [{**hole(f"s{i}", c, v), "name": f"Consilean.Statement.0.{i}"} for i, (c, v) in enumerate([("a", "filled"), ("b", "filled"), ("c", "open")])]
    given = {
        "Consilean.Statement.0.0": ("there", "k0", "new_name"),
        "Consilean.Statement.0.1": ("missing constant", "", "C"),
        "Consilean.Statement.0.2": ("there", "k2", "other"),
    }
    data = came_true(holes, given, links([GoldEntry("K", "L", "", False)]), table("old_name"))
    assert data["counts"]["linked"] == {"filled": 2, "there": 1, "there, under a new name": 1, "cannot be compared": 1}
    assert [row["theorem"] for row in data["rows"]] == ["new_name"]


def test_the_interval_holds_the_share_and_stays_inside_the_unit() -> None:
    low, high = interval(24, 80)
    assert 0.2 < low < 0.3 < high < 0.42
    assert interval(0, 10)[0] == pytest.approx(0) and interval(10, 10)[1] == pytest.approx(1)


def test_the_table_says_when_a_prediction_is_not_decided() -> None:
    part = {"twins": 2, "listed": 1, "filled": 1, "share": 0.5, "misses": {NO_PAIR: 1}, "rows": [{"source": "s", "target": "t", "found": "filled"}]}
    data = {
        "all": part, "parts": {"to_additive": part}, "dropped": {"to_additive": {"the source is new": 3}}, "interval": (0.1, 0.9),
        "pointing": {"tried": 4, "already_there": 1, "flagged": 2, "flagged_gained": 1, "others": 1, "others_gained": 0,
                     "flagged_share": 0.5, "others_share": 0.0, "ratio": None},
        "held_listed": True, "held_pointing": None, "came_true": {"counts": {"linked": {"filled": 1}, "other": {}}, "rows": []},
        "check": {"declarations": 1, "refused": [], "filled": 1, "more_axioms": [], "sorry": 0}, "steps": [],
    }  # fmt: skip
    meta = {"mathlib": "v1", "lean": "v1", "revision": "r", "seed": 0, "older": "v0"}
    text = render11.foresight(data, meta)
    assert "| not decided |" in text and "| held |" in text and "| the source is new | 3 |" in text
    assert "Shown: 0" in render11.came_true(data, meta)
