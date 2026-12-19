"""The parts of Sprint 13 that need no Lean."""

from pathlib import Path

from consilean.anonhash import render13, sprint13
from consilean.anonhash.score import GoldEntry, Table


def library(*rows: tuple[str, str, str, bool], projections: tuple[str, ...] = ()) -> sprint13.Library:
    table = Table()
    for name, module, kind, auxiliary in rows:
        table.add(name, module, kind, auxiliary, 1, name, ())
    return sprint13.Library(table, frozenset(projections))


SMALL = library(
    ("Fork", "M.A", "structure", False), ("Fork.mk", "M.A", "constructor", True), ("Fork.leg", "M.A", "definition", False),
    ("Fork.helper", "M.A", "definition", False), ("Cofork", "M.A", "structure", False), ("Cofork.mk", "M.A", "constructor", True),
    ("low", "M.B", "definition", False), ("high", "M.B", "definition", False), ("fact", "M.B", "theorem", False), ("fact'", "M.B", "theorem", False),
    projections=("Fork.leg",),
)


def entry(source: str, target: str, reorder: str = "") -> GoldEntry:
    return GoldEntry(source, target, reorder, False)


def test_orders_compare_as_permutations() -> None:
    assert sprint13.order_of("") == ()
    assert sprint13.order_of("3 4") == sprint13.order_of("4 3") == (1, 2, 4, 3)
    assert sprint13.order_of("1 2 3") == (2, 3, 1) != sprint13.order_of("3 2 1")
    assert sprint13.order_of("2 (1 2)") == (-1,)
    assert sprint13.order_of("2 (1 2), 3 4") == (1, 2, 4, 3, -1)


def test_only_pairs_of_definitions_count_and_each_once() -> None:
    gold = [entry("Fork", "Cofork"), entry("Cofork", "Fork"), entry("fact", "fact'"), entry("Fork.mk", "Cofork.mk"), entry("low", "low", "1 2"), entry("high", "low", "1 2")]
    assert sprint13.linked_pairs(SMALL, gold) == {("Cofork", "Fork"): (), ("high", "low"): (2, 1)}


def test_whole_modules_are_drawn_until_a_fifth() -> None:
    pairs = [(f"a{i}", f"b{i}") for i in range(20)]
    module = {f"a{i}": f"M{i // 2}" for i in range(20)}
    chosen = sprint13.drawn(pairs, module, 1)
    assert len(chosen) == 4
    assert all((f"a{i ^ 1}", f"b{i ^ 1}") in chosen for i in range(20) if (f"a{i}", f"b{i}") in chosen)
    assert chosen == sprint13.drawn(pairs, module, 1)


def test_hiding_takes_the_parts_along_and_leaves_marks(tmp_path: Path) -> None:
    key, extras, out = tmp_path / "key", tmp_path / "extras", tmp_path / "out"
    key.write_text("h\nFork\tCofork\nFork.mk\tCofork.mk\nFork.leg\tx\nFork.helper\ty\nCofork.mk\tFork.mk\nlow\thigh\n")
    extras.write_text("h\nargument\tFork\t1\nfixed\tFork\t\nlevels\tlow\t1 2\n")
    assert sprint13.hide_entries(SMALL, {"Cofork", "Fork"}, key, extras, out) == 4
    assert Path(f"{out}.tsv").read_text() == "h\nFork.helper\ty\nlow\thigh\n"
    assert Path(f"{out}.extras").read_text() == "h\nfixed\tFork\t\nlevels\tlow\t1 2\n"


def test_scores_need_the_same_order_and_judge_only_what_the_key_mentions() -> None:
    answers = {("a", "b"): (), ("c", "d"): (2, 1), ("e", "f"): ()}
    linked = answers | {("g", "h"): ()}
    learned = {("a", "b"): (), ("c", "d"): (), ("g", "h"): (), ("x", "y"): (), ("e", "z"): ()}
    result = sprint13.score_links(learned, answers, linked, {name for pair in linked for name in pair})
    assert (result["hit"], result["judged"], result["right"]) == (1, 4, 2)
    assert result["unjudged"] == [["x", "y"]]
    assert result["swapped"] == 1 and result["swapped_hit"] == 0
    assert result["missed"] == [["c", "d"], ["e", "f"]]


def test_a_completed_key_keeps_the_old_entries(tmp_path: Path) -> None:
    (tmp_path / "key").write_text("h\na\tb\n")
    (tmp_path / "new.links").write_text("h\nc\td\n")
    sprint13.complete(tmp_path / "key", None, tmp_path / "new", tmp_path / "full")
    assert (tmp_path / "full.tsv").read_text() == "h\na\tb\nc\td\n"


def test_an_older_library_without_one_side_gives_no_later_pair() -> None:
    old = library(("low", "M.B", "definition", False), ("high", "M.B", "definition", False), ("Fork", "M.A", "structure", False))
    gold = [entry("high", "low", "1 2"), entry("Fork", "Cofork")]
    assert sprint13.later_pairs(old, SMALL, [], gold) == {("high", "low"): (2, 1)}
    assert sprint13.later_pairs(old, SMALL, [entry("low", "low", "1 2")], gold) == {}


def test_a_theorem_counts_when_its_source_speaks_of_a_removed_definition() -> None:
    table = Table()
    table.add("low", "M", "definition", False, 1, "low", ())
    table.add("uses", "M", "theorem", False, 1, "uses", (0,))
    table.add("free", "M", "theorem", False, 1, "free", ())
    pairs = [("uses", "a"), ("free", "b")]
    assert sprint13.touched(table, pairs, {"low"}) == [("uses", "a")]


def test_holes_are_new_by_statement() -> None:
    now = [{"statement": "s", "source": "a"}, {"statement": "t", "source": "b"}]
    assert sprint13.new_holes(now, [{"statement": "s", "source": "c"}]) == now[1:]


def test_the_tables_can_be_written() -> None:
    meta = {"mathlib": "new", "lean": "l", "revision": "r" * 40, "seed": 0, "older": "old"}
    step = {"name": "learn", "seconds": 1.0, "peak_bytes": 1}
    check = {"declarations": 1, "refused": [], "filled": 1, "more_axioms": [], "sorry": 0}
    links = sprint13.score_links({("a", "b"): (), ("c", "d"): ()}, {("a", "b"): (), ("e", "f"): (2, 1)}, {("a", "b"): (), ("e", "f"): (2, 1)}, {"a", "b", "e", "f"})
    links |= {"lost": {"blocked / blocked": 1}, "rows": sprint13.lost_at(links["missed"], {}), "rounds": 1, "steps": [step]}
    run = {"pairs": 2, "found": 1, "found_share": 0.5, "filled": 1, "filled_share": 1.0, "misses": {}, "blockers": [["x", 1]], "check": check, "steps": [step]}
    holes = {"with": run, "without": run, "definitions": 1, "entries_removed": 2, "population": 2, "links": links, "learner": step}
    twins = {"listed": 3, "filled": 2, "check": check, "steps": [step], "before": {key: {"twins": 4, "listed": 1, "filled": 1} for key in ("to_additive", "to_dual")}}
    data = {"links": links, "holes": holes, "twins": twins, "held": {"recall": True, "precision": True, "found": False}, "all_held": False}
    files = render13.tests(data, meta)
    assert "**H11 missed**" in files["sprint13-tests.md"]
    assert "| `to_additive` | 4 | 1 | 1 | 1 |" in files["sprint13-tests.md"] and "| `to_dual` | 4 | 1 | 3 | 2 |" in files["sprint13-tests.md"]
    assert "| `e` | `f` | stays, stays |" in files["sprint13-links.md"]
    exact = {"tried": 1, "answers": {"closed": 1}, "sheet": [], "links": [{"pair": ["a", "b"], "order": "", "signatures": ["x", "y"]}], "steps": []}
    part = {"pairs": [["a", "b", ""]], "turned": [], "outcomes": {"linked": 2}, "statements": 1, "filled": 1, "open": 0, "sources": ["t"], "check": check, "exact": exact, "steps": [step]}
    assert set(render13.library({"to_dual": part}, meta)) == {"sprint13-library.md", "sprint13-links-dual.md", "sprint13-review-dual.md"}


def test_a_chain_of_blocked_definitions_is_followed_to_its_end() -> None:
    fate = {
        "a": {"outcome": "blocked", "detail": "no counterpart b"}, "b": {"outcome": "blocked", "detail": "no counterpart c"},
        "c": {"outcome": "no equal", "detail": "1"}, "x": {"outcome": "blocked", "detail": "no counterpart y"}, "y": {"outcome": "blocked", "detail": "no counterpart x"},
    }
    assert sprint13.root_of("a", fate) == ("c", "no equal")
    assert sprint13.root_of("x", fate) == ("y", "blocked")
    assert sprint13.root_of("z", fate) == ("z", "stays")


def test_the_table_of_missed_links_can_be_written() -> None:
    meta = {"mathlib": "new", "lean": "l", "revision": "r" * 40, "seed": 0, "older": "old"}
    wrong = [{"pair": ["a", "b"], "same_dual": True, "changed": ["a"]}, {"pair": ["c", "d"], "same_dual": False, "changed": []}]
    text = render13.missed({"wrong": wrong, "blocked": 1, "roots": [["r", "no equal", 1]], "reach": {k: {"pairs": 10, "found": 4, "source_hidden": 2} for k in ("with", "without")}}, meta)
    assert "2 links. In 1 the learner" in text and "| `r` | no equal | 1 |" in text and "| without | 10 | 2 | 4 | 0.5000 |" in text
