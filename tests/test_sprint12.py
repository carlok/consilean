"""The key without its answers, the trial pairs, and the verdict of H10."""

import json

import pytest

from consilean.anonhash import render12, sprint12
from consilean.anonhash.score import Table

META = {"mathlib": "new", "lean": "lean", "revision": "r", "seed": 0, "older": "old"}
CHECK = {"declarations": 1, "filled": 1, "refused": [], "more_axioms": [], "sorry": 0}


def test_theorem_entries_are_removed_and_the_rest_stays_in_order(tmp_path) -> None:
    key, out = tmp_path / "key.tsv", tmp_path / "bare.tsv"
    key.write_text("source\ttarget\n" + "T\tU\nlemma\tlemma'\nD\tE\n", encoding="utf-8")
    assert sprint12.without_theorems(key, {"T": "structure", "lemma": "theorem", "D": "definition"}, out) == 1
    assert out.read_text(encoding="utf-8") == "source\ttarget\nT\tU\nD\tE\n"


def test_trial_pairs_share_no_theorem_with_the_scored_ones(tmp_path, monkeypatch) -> None:
    monkeypatch.setenv("CONSILEAN_SPRINT7_CACHE", str(tmp_path))
    everything = [(f"a{i}", f"b{i}") for i in range(1500)] + [(f"b{i}", f"a{i}") for i in range(1500)]
    monkeypatch.setattr(sprint12, "load_table", lambda path: Table())
    monkeypatch.setattr(sprint12, "load_gold", lambda path: [])
    monkeypatch.setattr(sprint12.sprint10, "theorem_pairs", lambda table, gold: sorted(everything))
    scored, trial, population = sprint12.pairs_of("to_dual")
    assert (len(scored), len(trial), population) == (1000, 200, 3000)
    assert not {name for pair in scored for name in pair} & {name for pair in trial for name in pair}


@pytest.mark.parametrize(("listed", "held"), [(1, True), (0, False)])
def test_h10_holds_only_if_every_prediction_does(tmp_path, monkeypatch, listed: int, held: bool) -> None:
    monkeypatch.setenv("CONSILEAN_SPRINT7_CACHE", str(tmp_path))
    step = {"name": "s", "seconds": 1.0, "peak_bytes": 2**30}
    hidden = {
        "pairs": 10, "found": 8, "found_share": 0.8, "filled": 7, "filled_share": 0.875, "reasons": {"refused": 1}, "misses": {"x": 2},
        "blockers": [["C", 2]], "population": 20, "hidden": 12, "check": CHECK, "steps": [step],
    }  # fmt: skip
    for key in sprint12.KEYS:
        (tmp_path / f"h10-hidden-{key}.json").write_text(json.dumps(hidden))
    row = {"source": "s", "target": "t", "found": "filled"}
    parts = {key: {"twins": 1, "listed": listed, "filled": listed, "rows": [row]} for key in sprint12.KEYS}
    later = {"parts": parts, "dropped": {}, "checks": dict.fromkeys(sprint12.KEYS, CHECK), "steps": [step]}
    (tmp_path / "h10-later.json").write_text(json.dumps(later))
    data = sprint12.measure()
    assert data["held"] is held
    assert all(part["held"] == {"found": True, "filled": True} for part in data["hidden"].values())
    text = render12.tests(data, META)
    assert f"**H10 {'held' if held else 'missed'}**" in text
    assert f"| later twins listed | {2 * listed} of 2" in text


def test_a_missed_twin_says_whether_the_entry_came_later() -> None:
    rows = [{"source": s, "target": f"{s}'", "found": f} for s, f in (("a", "filled"), ("b", "x"), ("c", "x"), ("d", "x"), ("e", "x"))]
    attempts = {"b": [("no entry", "New")], "c": [("no entry", "Never")], "d": [("not a statement", "out of time")]}
    found = sprint12.why_missed(rows, attempts, {"Old"}, {"Old", "New"})
    assert [(r["source"], r["outcome"], r["later_entry"]) for r in found] == [
        ("b", "no entry", True),
        ("c", "no entry", False),
        ("d", "not a statement", False),
        ("e", "unchanged", False),
    ]
    text = render12.missed({"to_dual": found}, META)
    assert "has one in the newer: 1 of 2." in text
