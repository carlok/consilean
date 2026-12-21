"""The tables of Sprint 15."""

from consilean.anonhash import render15

META = {"mathlib": "v", "revision": "r"}
VOTES = {
    "clean": {"links": [("A", "B"), ("C", "D")], "votes": {("A", "B"): [3, 0], ("C", "D"): [0, 1]}},
    "doubtful": {"links": [("E", "F"), ("G", "H")], "votes": {("E", "F"): [4, 1]}},
    "random": {"links": [(f"r{k}", f"s{k}") for k in range(10)], "votes": {}},
}


def change(kind: str, source: str, target: str, state: str, *causes: str) -> dict:
    return {"kind": kind, "source": source, "target": target, "state": state, "causes": list(causes), "order": "", "module": "M"}


def result(changes: list[dict], start: int = 0, **compared) -> dict:
    compare = {"lost": [], "other_types": [], "replaced": 1, "same_type": 1, "same_variables": 0, "more_axioms": {}, "bad_axioms": {}} | compared
    return {"start": start, "changes": changes, "rounds": [{}], "left_out": {"tags": {"x": 2}}, "compare": compare, "lines": {"deleted": 5, "added": 3, "net": 2}, "void": bool(compare["lost"])}


MAIN = result([change("tag", "A", "B", "in"), change("tag", "C", "D", "out", "rule 1, M: no"), change("theorem", "a", "b", "replace"), change("theorem", "c", "d", "in", "rule 2, M: no")])
SECOND = result([*MAIN["changes"][:1], change("tag", "E", "F", "in"), change("tag", "G", "H", "out", "rule 3, M: no")], start=1)


def test_scores_count_survivors() -> None:
    found = render15.scores(VOTES, {"main": MAIN}, (0.9, 0.5))
    assert (found["C"], found["D"], found["C held"], found["D held"], found["H14"]) == (0.5, 0.5, False, True, True)
    assert render15.scores(VOTES, {"main": result(MAIN["changes"], lost=["x"])}, (0.9, 0.5))["D held"] is False


def test_the_result_names_every_test_and_the_second_run() -> None:
    text = render15.tests(VOTES, {"main": MAIN, "second": SECOND}, (0.9, 0.5), META)
    assert "| H15 C: tags that survive | at least 0.90 | 0.5000 | missed |" in text and "| at least 0.50 | 0.5000 | held |" in text
    assert "| supported by H14 | 1 | 1 | 1.0000 |" in text and "| not supported | 1 | 0 | 0.0000 |" in text
    assert "| theorem | rule 2 | 1 |" in text
    assert "void" in render15.tests(VOTES, {"main": result(MAIN["changes"], lost=["x"])}, (0.9, 0.5), META)


def test_every_link_is_listed_once_with_its_place() -> None:
    text = render15.pairs(VOTES, {"main": MAIN, "second": SECOND}, META)
    for line in ("| `A` | `B` | 3 | 0 | works |", "| `C` | `D` | 0 | 1 | taken back |", "| `E` | `F` | 4 | 1 | works |", "| `G` | `H` | 0 | 0 | taken back |"):
        assert text.count(line) == 1
    assert "## Clean links, supported: 1" in text and "## Clean links, only failures: 1" in text and "## Doubtful links, the rest: 1" in text


def test_new_statements_leave_out_what_exists() -> None:
    rows = [{"source": n, "verdict": v, "detail": d, "statement": f"S{n}", "module": "M"} for n, v, d in (("a", "new", ""), ("b", "itself", ""), ("c", "known", "x"))]
    text = render15.new_statements(rows, META)
    assert "Sa" in text and "Sb" not in text and "Sc" not in text and "| `c` | `x` |" in text and "| not found in Mathlib | 1 |" in text


WIDE = result([*[c for c in MAIN["changes"] if c["state"] != "out" or c["kind"] != "tag"], change("tag", "C", "D", "in"), change("tag", "X", "Y", "out", "rule 3, M: no")], start=3)
WIDE["changes"][0] = change("tag", "A", "B", "out", "rule 4, M: no")


def test_the_wide_run() -> None:
    found = render15.scores(VOTES, {"main": MAIN, "wide": WIDE}, (0.9, 0.5))
    assert (found["E"], found["E held"]) == (0.5, False)
    text = render15.tests(VOTES, {"main": MAIN, "wide": WIDE}, (0.9, 0.5), META)
    assert "| H16 E: tags that survive | at least 0.90 | 0.5000 | missed |" in text
    assert "| tags taken back by H15 and tried again | 1 |" in text and "| of those, still there now | 1 |" in text
    assert "| changes of the first run of H15 taken back because of the new ones | 1 |" in text and "| tag | 1 |" in text
    assert render15.place_of({"main": MAIN, "wide": WIDE})[("A", "B")] == "taken back"
    assert render15.place_of({"main": MAIN, "wide": WIDE})[("C", "D")] == "works"


def test_the_bound_of_h14() -> None:
    high = {**VOTES, "random": {"links": VOTES["random"]["links"], "votes": {("r0", "s0"): [3, 0]}}}
    found = render15.scores(VOTES, {}, (0.9, 0.5), high)
    assert (found["H14 high"], found["H14"]) == (0.1, "undecided")
    assert render15.scores(VOTES, {}, (0.9, 0.5), VOTES)["H14"] == "held"
    text = render15.tests(VOTES, {}, (0.9, 0.5), META, high)
    assert "| H14: random links that are supported, bound | at most 0.05 | 0.0000 to 0.1000 | undecided |" in text
    assert "| random, high bound | 10 | 1 | 0 | 0 | 9 | 0.1000 |" in text
