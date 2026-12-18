"""The hole finder: planted holes and traps, renaming, and the bookkeeping."""

import pytest

from consilean.anonhash import render10
from consilean.anonhash.score import GoldEntry, Table
from consilean.anonhash.sprint10 import (
    EXPECTED,
    EXPECTED_HIDDEN,
    HIDE,
    by_statement,
    draw,
    filled_in_order,
    links,
    load_holes,
    planted,
    score_hidden,
    split_answers,
    summarize_library,
    theorem_pairs,
    verdicts,
    verify,
)
from tests.test_anonhash import ROOT, container, rename

SOURCE = (ROOT / "tests" / "fixtures" / "sprint10" / "Planted.lean").read_text(encoding="utf-8")


def hole(statement: str, source: str, verdict: str, reason: str = "", pair=("K", "L"), constant: str = "") -> dict[str, str]:
    cells = (statement, source, *pair, f"S.{source}", verdict, reason, constant)
    return dict(zip(("statement", "source", "from", "to", "name", "verdict", "reason", "constant"), cells, strict=True))


@container
def test_planted_holes_are_filled_and_the_trap_stays_open(tmp_path) -> None:
    out = planted(SOURCE, "Planted", tmp_path)
    assert verdicts(out, "Planted.") == EXPECTED
    trap = next(row for row in load_holes(out) if row["source"] == "Planted.alphaFixed")
    assert (trap["reason"], trap["constant"]) == ("no counterpart", "Planted.alphaFree")
    check = verify(out, ["Planted"], (tmp_path / "lib",))
    assert check["passed"] and check["filled"] >= 2 and check["sorry"] == 0


@container
def test_a_hidden_twin_is_found_again_but_not_proved_from_itself(tmp_path) -> None:
    planted(SOURCE, "Planted", tmp_path)
    out = planted(SOURCE, "Planted", tmp_path, HIDE)
    found = verdicts(out, "Planted.")
    assert {name: found[name] for name in EXPECTED_HIDDEN} == EXPECTED_HIDDEN
    # Only holes with a hidden statement are tried.
    assert {found[name] for name in EXPECTED} == {"not tried"}


@container
def test_renaming_keeps_the_holes(tmp_path) -> None:
    for seed in (5, 6):
        text, codes = rename(SOURCE, seed)
        out = planted(text, f"Coded{seed}", tmp_path)
        coded = {f"{codes['Planted']}.{codes[name.split('.')[1]]}": verdict for name, verdict in EXPECTED.items()}
        assert verdicts(out, f"{codes['Planted']}.") == coded


def test_one_statement_counts_once_and_a_filled_hole_speaks_for_it() -> None:
    groups = by_statement([hole("s", "a", "open", "r"), hole("s", "b", "filled", "p"), hole("t", "c", "open", "r")])
    assert [[row["source"] for row in rows] for rows in groups] == [["b", "a"], ["c"]]


def test_only_pairs_of_theorems_are_drawn_and_always_the_same() -> None:
    table = Table()
    for name, kind in (("a", "theorem"), ("b", "theorem"), ("c", "definition"), ("d", "definition")):
        table.add(name, "M", kind, False, 1, name, ())
    gold = [GoldEntry("a", "b", "", False), GoldEntry("c", "d", "", False), GoldEntry("b", "a", "1 2", False)]
    assert theorem_pairs(table, gold) == [("a", "b")]
    many = [(f"s{i:03}", f"t{i:03}") for i in range(200)]
    assert draw(many, 50) == draw(many, 50) and len(set(draw(many, 50))) == 50


def test_hidden_twins_are_scored_by_statement_and_misses_by_their_last_step() -> None:
    pairs = [(f"s{i}", f"t{i}") for i in range(7)]
    hidden = {f"t{i}": f"k{i}" for i in range(7)} | {"s5": "k9"}
    holes = [hole("k0", "s0", "filled", "p"), hole("k1", "other", "open", "no counterpart"), hole("z", "s2", "open", "not tried")]
    attempts = {
        "s2": [("no entry", "X"), ("hole", "z")],
        "s3": [("no entry", "X"), ("no entry", "Y"), ("no entry", "X")],
        "s4": [("no entry", "X"), ("known", "T")],
    }
    result = score_hidden(pairs, hidden, holes, attempts)
    assert (result["found"], result["filled"], result["held_found"], result["held_filled"]) == (2, 1, False, False)
    assert result["reasons"] == {"no counterpart": 1}
    assert sorted(result["misses"].values()) == [1, 1, 1, 1, 1]
    assert result["misses"]["its source is hidden too"] == result["misses"]["no theory pair fits its source"] == 1
    assert result["blockers"] == [("X", 1), ("Y", 1)]


def test_the_library_table_keeps_linked_pairs_apart() -> None:
    holes = [
        hole("s", "a", "filled", "p", ("Mul", "Add")),
        hole("s", "a", "open", "r", ("Mul", "Max")),
        hole("t", "b", "open", "no counterpart", ("Mul", "Max"), "c"),
        hole("u", "d", "filled", "q", ("Mul", "Max")),
    ]
    theories = [{"from": "Mul", "to": to, "pairs": "9", "sources": "4"} for to in ("Add", "Max")]
    data = summarize_library(holes, theories, links([GoldEntry("Mul", "Add", "", False)]))
    assert data["counts"] == {"linked": {"filled": 1, "open": 0}, "other": {"filled": 1, "open": 1}}
    assert [(row["to"], row["filled"], row["open"]) for row in data["theories"]] == [("Max", 1, 2), ("Add", 1, 0)]
    assert data["blockers"] == [["no counterpart", "c", 1]]
    assert sorted(row["source"] for row in filled_in_order(holes)) == ["a", "d"]


def test_answers_are_split_by_link_and_count_a_statement_once() -> None:
    holes = [hole("s", "a", "filled", "p", ("Mul", "Add")), hole("s", "b", "filled", "q", ("Mul", "Max")), hole("t", "c", "filled", "r", ("Mul", "Max"))]
    linked = links([GoldEntry("Mul", "Add", "", False)])
    assert split_answers(holes, {"S.a": "closed"}, linked) == {"linked": {"closed": 1}, "other": {"not tried": 1}}


@pytest.mark.parametrize(("found", "filled"), [(True, False), (False, True)])
def test_the_hidden_table_states_a_miss(found, filled) -> None:
    data = {
        "pairs": 4, "population": 9, "hidden": 5, "found": 2, "found_share": 0.5, "filled": 1, "filled_share": 0.5,
        "held_found": found, "held_filled": filled, "reasons": {}, "misses": {}, "blockers": [], "steps": [],
        "recovered": {"pairs": 3, "found": 2, "other_pairs": 1, "other_found": 0},
        "check": {"declarations": 1, "refused": [], "filled": 1, "more_axioms": [], "sorry": 0},
    }  # fmt: skip
    text = render10.hidden(data, {"mathlib": "v0", "lean": "v0", "revision": "r", "seed": 0})
    assert text.count("| missed |") == 1 and text.count("| held |") == 1
