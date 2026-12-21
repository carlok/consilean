"""The plan of H15 and the comparison of two libraries."""

from consilean.anonhash import sprint15
from consilean.anonhash.inplace import IN, OUT, REPLACE, Change, Place

TEXT = {
    "Mathlib.A": "theorem a : True := trivial\ntheorem b : True :=\n  trivial\n@[simps] def c : Nat := 0\ntheorem a2 : True := trivial",
    "Mathlib.B": "import Mathlib.A\ntheorem d : True := trivial",
    "Mathlib.C": "theorem e : True := trivial",
}
PLACES = {
    "a": Place("Mathlib.A", 1, 0, 1, 27), "b": Place("Mathlib.A", 2, 0, 3, 9), "c": Place("Mathlib.A", 4, 0, 4, 25), "c.eq": Place("Mathlib.A", 4, 2, 4, 7),
    "a2": Place("Mathlib.A", 5, 0, 5, 28), "d": Place("Mathlib.B", 2, 0, 2, 27), "e": Place("Mathlib.C", 1, 0, 1, 27),
}


def row(source: str, target: str, same: str = "same") -> dict[str, str]:
    return {"source": source, "target": target, "same": same, "found": target}


def source() -> sprint15.Source:
    return sprint15.Source(TEXT, PLACES)


def test_only_plain_pairs_in_one_file_are_replaced() -> None:
    rows = [row("b", "a"), row("a", "a2"), row("a2", "d"), row("a2", "c.eq"), row("a", "e"), row("a", "gone"), row("a2", "b", "")]
    changes, why = sprint15.theorem_changes(rows, source())
    assert changes[0] == Change("theorem", "a", "b", "", "Mathlib.A", REPLACE)
    assert [(c.kind, c.source, c.target, c.module, c.state) for c in changes[1:]] == [
        ("link", "a", "a2", "Mathlib.A", IN), ("link", "a2", "d", "Mathlib.B", IN), ("link", "a2", "c.eq", "Mathlib.A", IN), ("link", "a2", "b", "Mathlib.A", IN),
    ]
    assert why == {"private, in an earlier pair, or not a plain theorem": 1, "in two files": 1, "not both by hand": 1, "no place, or neither file imports the other": 2}


def test_tags_stand_at_the_later_name() -> None:
    found = {"groups": {"clean": [("d", "a"), ("a", "e")]}, "orders": {("d", "a"): (2, 1), ("a", "e"): ()}, "support": {"clean": {"c": "1 2", "b": "1 2"}}}
    changes, why = sprint15.tag_changes(found, "clean", source(), {"b"})
    assert changes == [Change("tag", "d", "a", "1 2", "Mathlib.B"), Change("self", "c", "c", "1 2", "Mathlib.A")]
    assert why == {"neither file imports the other": 1}


def test_lines_saved() -> None:
    changes = [Change("theorem", "a", "b", "", "Mathlib.A", REPLACE), Change("tag", "d", "a", "", "Mathlib.B")]
    # One line for two, two lines for the tag, and one line for the import that `to_dual` needs in each file that has imports.
    saved = sprint15.lines_saved(changes[:1], Seen(TEXT, PLACES))
    assert saved == {"deleted": 2, "added": 1, "net": 1}
    assert sprint15.lines_saved(changes, Seen(TEXT, PLACES)) == {"deleted": 2, "added": 3, "net": -1}


class Seen(sprint15.Source):
    def __init__(self, *args) -> None:
        super().__init__(*args)
        self.files.sees = lambda module, other: True


def test_uses_climb_to_a_declaration_with_a_place(tmp_path) -> None:
    (tmp_path / "u").write_text("a._proof_1\t\tx y\na\tz\t\nnowhere\tx\t\n", encoding="utf-8")
    assert sprint15.read_uses(tmp_path / "u", PLACES)["a"] == {"x", "y", "z"}


def test_the_comparison() -> None:
    old = {"a": ("theorem", "1", "x", {"propext"}), "b": ("theorem", "2", "x", set()), "c": ("theorem", "3", "x", set()), "d": ("theorem", "4", "", set())}
    new = {"a": ("theorem", "1", "y", {"propext", "bad"}), "b": ("theorem", "9", "x", {"propext"}), "c": ("theorem", "8", "x", set()), "new": ("theorem", "4", "", set())}
    found = sprint15.compare(old, new, {"a", "b"})
    assert (found["lost"], found["other_types"], found["another_type"]) == (["d"], ["c"], ["b"])
    assert (found["replaced"], found["same_type"], found["same_variables"]) == (2, 1, 0)
    assert found["bad_axioms"] == {"a": ["bad"]} and found["more_axioms"] == {"a": ["bad"], "b": ["propext"]}


def test_a_later_run_keeps_what_survived() -> None:
    before = [Change("link", "a", "b", "", "Mathlib.A"), Change("tag", "c", "d", "", "Mathlib.A", OUT), Change("theorem", "a", "a2", "", "Mathlib.A", REPLACE)]
    start, stages = sprint15.on_top(before, [[Change("tag", "c", "d", "", "Mathlib.A")], [Change("link", "b", "a", "", "Mathlib.A"), Change("link", "a", "e", "", "Mathlib.A")]])
    assert start == [before[0], before[2]]
    assert stages == [[Change("tag", "c", "d", "", "Mathlib.A")], [Change("link", "a", "e", "", "Mathlib.A")]]


def test_a_patch_gets_the_usual_paths() -> None:
    found = "diff -ruN /pinned/Mathlib/A.lean /mathlib/Mathlib/A.lean\n--- /pinned/Mathlib/A.lean\t2026-01-01 00:00:00\n+++ /mathlib/Mathlib/A.lean\t2026-01-02 00:00:00\n@@ -1 +1 @@\n--- a comment\n"
    assert sprint15.relabel(found, "/pinned", "/mathlib") == "diff -ruN a/Mathlib/A.lean b/Mathlib/A.lean\n--- a/Mathlib/A.lean\n+++ b/Mathlib/A.lean\n@@ -1 +1 @@\n--- a comment\n"
