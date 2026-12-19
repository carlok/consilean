"""The parts of Sprint 14 that need no Lean."""

import pytest

from consilean.anonhash import explore14, render14, sprint13, sprint14
from consilean.anonhash.sift import Definition


def row(**fields: str) -> dict[str, str]:
    return {"stage": "1", "kind": "link", "source": "a", "target": "b", "order": "", "before": "", "command": "done", "found": "b", "found_order": "", "made": "", "same": "", "detail": ""} | fields


@pytest.mark.parametrize("text", ["", "3 4", "4 6, 7 8", "1 2 3", "1 3 2"])
def test_an_order_is_written_as_it_is_read(text: str) -> None:
    assert sprint13.order_of(sprint14.cycles(sprint13.order_of(text))) == sprint13.order_of(text)


def test_an_order_that_moves_inner_arguments_is_refused() -> None:
    with pytest.raises((ValueError, KeyError)):
        sprint14.cycles(sprint13.order_of("2 (1 2)"))


def test_a_link_counts_only_with_the_learned_order() -> None:
    assert sprint14.accepted(row()) and sprint14.accepted(row(order="4 3", found_order="3 4"))
    assert not sprint14.accepted(row(found_order="3 4")) and not sprint14.accepted(row(found=""))
    assert sprint14.reason(row(found_order="3 4")) == "another order of arguments"


def test_the_walk_stops_at_known_names() -> None:
    rests = {"a": Definition("definition", ("c", "known")), "c": Definition("definition", ("d",)), "known": Definition("definition", ("hidden",))}
    assert sprint14.rests_on([("a", "b")], rests, {"known"}) == {"a", "b", "c", "d"}


def test_theorem_tasks_take_each_new_pair_once() -> None:
    module = {name: "Mathlib.M" for name in "abcdefgh"} | {"core": "Init.M"}
    now = {"b": ("known", "a"), "a": ("known", "b"), "d": ("known", "c"), "e": ("known", "e"), "f": ("known", "g"), "h": ("hole", "1"), "c": ("hole", "2"), "core": ("known", "a")}
    before = {"f": ("known", "g"), "a": ("no entry", "x")}
    assert sprint14.theorem_tasks(now, [before], module, set()) == [(4, "pair", "a", "b", ""), (4, "pair", "d", "c", ""), (4, "hole", "h", "", "")]
    assert sprint14.theorem_tasks(now, [before], module, {"b", "c"}) == [(4, "hole", "h", "", "")]


def test_random_links_match_in_type_and_use_no_name_twice() -> None:
    classes = [(f"n{k}", k % 3, (k + 1) % 3) for k in range(30)]
    own = {name: a for name, a, _ in classes}
    pairs = sprint14.drawn(classes, 0)
    assert pairs == sprint14.drawn(classes[::-1], 0) and len(pairs) > 5
    assert all(own[b] == (own[a] + 1) % 3 for a, b in pairs) and len({n for p in pairs for n in p}) == 2 * len(pairs)


def test_equal_values_are_passed_over() -> None:
    rows = [row(same="equal"), row(same="different"), row(same="out of time", found="", command="error", detail="`to_dual` validation failed: x")]
    table = sprint14.random_table(rows)
    assert (table["links"], table["accepted"], table["equal"], table["refused"]) == (2, 1, 1, {"other type": 1})


def test_reasons_read_only_the_first_part() -> None:
    failed = row(kind="pair", command="error", detail="The translated value is not type correct. x || link: `to_dual` validation failed: y")
    assert sprint14.reason(failed) == "value does not translate"
    assert sprint14.reason(row(kind="pair", same="other")) == "another statement"


def test_the_tables_can_be_written() -> None:
    meta = {"mathlib": "new", "lean": "l", "revision": "r" * 40}
    check = {"declarations": 1, "filled": 1, "refused": [], "more_axioms": [], "sorry": 0, "passed": True}
    links = {"links": 2, "accepted": 1, "by_structure": 0, "refused": [{"source": "a", "target": "b", "reason": "other type", "detail": ""}]}
    use = {"pairs": 4, "regenerated": [["t", "u"]], "failed": [{"source": "v", "target": "w", "reason": "time", "detail": ""}]}
    data = {
        "accept": {"clean": links, "doubtful": links, "random": {"links": 1, "accepted": 1, "values": {"different": 1}, "equal": 0, "refused": {}}},
        "use": {name: use for name in ("main", "alone", "none", "doubtful")}, "groups": {"clean": 2}, "support": [{"source": "s", "order": "1 2", "command": "done", "detail": ""}],
        "holes": {"tried": 2, "made": ["h"], "failed": {"time": 1}}, "shares": {"A": 0.5, "B": 0.25}, "checks": {"main": check}, "steps": [{"name": "x", "seconds": 1.0, "peak_bytes": 1}],
    }
    files = render14.tests(data, meta)
    assert "| A: clean links that `to_dual` accepts | 1 of 2, 0.5000 | at least 0.80 | missed |" in files["sprint14-tests.md"]
    assert "| `t` | `u` |" in files["sprint14-regenerated.md"]
    data["checks"]["main"] = check | {"passed": False}
    assert "| void |" in render14.tests(data, meta)["sprint14-tests.md"]
    planted = {"rows": [{"run": "planted", "case": "High", "expected": "True", "found": "True"}], "same": {"planted": True}, "checks": {"planted": check}, "development": {**links, "use": use}, "passed": True}
    assert "**Every gate passed.**" in render14.gates(planted, meta)


def test_theorems_written_by_hand_are_found_by_name() -> None:
    text = "namespace A\n@[simp] theorem B.one (x : Nat) :\n    x = x :=\n  rfl\n\nprotected lemma two : True := trivial\n\ndef three := 1\n"
    names = explore14.declared(text)
    assert names == {"B.one": [3], "two": [1]}
    assert explore14.size("A.B.one", names) == 3 and explore14.size("A.two", names) == 1
    assert explore14.size("A.three", names) is None and explore14.size("A.one", names) is None


def test_the_exploratory_table_can_be_written() -> None:
    rows = [{"pair": ("a", "b"), "module": "M", "same": True, "hand": True, "lines": 3, "free": False}, {"pair": ("c", "d"), "module": "M", "same": True, "hand": False, "lines": None, "free": False}]
    axioms = [{"source": "c", "target": "d", "extra": "propext", "brings": ["e"]}]
    text = explore14.render({"main": rows, "doubtful": []}, {"mathlib": "m", "revision": "r"}, axioms, {"main": 1}, (2, 1))
    assert "1 of 2 pairs are regenerated, 0.5000, and not 2" in text and "| `M` | 1 | 1 | 3 |" in text
    assert "take about 3 lines" in text and "2 reached Mathlib, and it accepted 1" in text
