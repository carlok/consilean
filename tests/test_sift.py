"""Sifting the proposed links."""

from pathlib import Path

from consilean.anonhash import sift
from consilean.anonhash.sift import Definition

RESTS = {
    "GoingDown": Definition("type", ("Ideal", "idealOrder")), "GoingUp": Definition("type", ("Ideal", "idealOrder")),
    "idealOrder": Definition("instance", ("ofSets",)), "ofSets": Definition("instance", ("Sets",)),
    "LeftExt": Definition("definition", ("functorCategory", "Functor")), "RightExt": Definition("definition", ("functorCategory", "Functor")),
    "functorCategory": Definition("instance", ("Functor",)), "Functor": Definition("type", ()),
}


def test_a_link_on_an_assumed_order_is_doubtful() -> None:
    outcome = {"ofSets": "not a definition", "Functor": "no equal"}
    assert sift.assumed(("GoingDown", "GoingUp"), RESTS, outcome, set()) == ["ofSets"]


def test_a_type_that_was_assumed_is_not_enough() -> None:
    assert sift.assumed(("LeftExt", "RightExt"), RESTS, {"Functor": "no equal"}, set()) == []


def test_the_walk_stops_at_known_entries_and_at_what_was_proved() -> None:
    assert sift.assumed(("GoingDown", "GoingUp"), RESTS, {"ofSets": "blocked"}, {"idealOrder"}) == []
    assert sift.assumed(("GoingDown", "GoingUp"), RESTS, {"ofSets": "fixed"}, set()) == []


def test_the_file_is_read(tmp_path: Path) -> None:
    path = tmp_path / "rests"
    path.write_text("a\ttype\tb c\t\nb\tother\t\t\n", encoding="utf-8")
    assert sift.load_rests(path)["b"].below == ()
    assert set(sift.load_rests(path)["a"].below) - {""} == {"b", "c"}


def test_the_lists_can_be_written() -> None:
    rows = [{"pair": ["a", "b"], "order": "", "module": "M", "why": []}, {"pair": ["c", "d"], "order": "", "module": "M", "why": ["i"]}]
    files = sift.render({"checks": [{"run": "r", "right": [("a", "b")], "doubtful": []}], "lists": {"to_dual": rows}}, {"mathlib": "new", "revision": "r", "older": "old"})
    assert "| `to_dual` | 2 | 1 | 1 |" in files["sprint13-sift.md"]
    assert "`a`" in files["sprint13-clean-dual.md"] and "`c`" not in files["sprint13-clean-dual.md"]
