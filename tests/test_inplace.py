"""Changes to a source file, and which one a failed build blames."""

import pytest

from consilean.anonhash import inplace
from consilean.anonhash.inplace import IN, OUT, REPLACE, Change, Files, Place

TEXT = """\
module

public import Mathlib.Order.Basic
import Mathlib.Other

def low : Nat := 0
def high : Nat := 0 -- note
theorem low_le : True := trivial
/-- Doc with @[fake]. -/
@[simp, to_additive (attr := foo "]") /-- a ] b -/]
protected lemma high_le : True := by
  trivial
omit [X] in theorem high_lt : True := trivial
theorem user : True := high_le"""
M = "Mathlib.A"
PLACES = {
    "low": Place(M, 6, 0, 6, 18), "high": Place(M, 7, 0, 7, 19), "low_le": Place(M, 8, 0, 8, 32),
    "high_le": Place(M, 9, 0, 12, 9), "high_lt": Place(M, 13, 12, 13, 45), "user": Place(M, 14, 0, 14, 30),
}
AROUND = inplace.blocks(list(PLACES.values()))


def files(**texts: str) -> Files:
    return Files({f"Mathlib.{name}": text for name, text in texts.items()})


def test_attributes_are_read_past_comments_and_strings() -> None:
    found = inplace.plain_theorem(inplace.cut(TEXT.split("\n"), PLACES["high_le"]))
    assert found == (['simp, to_additive (attr := foo "]") /-- a ] b -/'], "high_le")
    assert inplace.plain_theorem("private theorem x : True := trivial") is None
    assert inplace.plain_theorem("@[simps] def x : Nat := 0") is None


def test_changes_are_written_in_place() -> None:
    changes = {
        0: Change("tag", "low", "high", "1 2", M), 1: Change("theorem", "low_le", "high_le", "", M, REPLACE),
        2: Change("theorem", "low_le", "high_lt", "", M, REPLACE), 3: Change("self", "high", "high", "3 4", M), 4: Change("tag", "low", "high", "", M, OUT),
    }
    new = inplace.write(TEXT, changes, PLACES, AROUND, True)
    assert new.text.split("\n") == [
        "module", "", "public import Mathlib.Order.Basic", "import Mathlib.Other", "public meta import Mathlib.Tactic.ToDual", "",
        "def low : Nat := 0", "def high : Nat := 0 -- note", "",
        "attribute [to_dual self (reorder := 3 4)] _root_.high", "attribute [to_dual existing (reorder := 1 2) _root_.high] _root_.low",
        "theorem low_le : True := trivial",
        "attribute [to_dual _root_.high_le] _root_.low_le", 'attribute [simp, to_additive (attr := foo "]") /-- a ] b -/] _root_.high_le',
        "omit [X] in attribute [to_dual _root_.high_lt] _root_.low_le", "theorem user : True := high_le",
    ]
    assert [row[1:] for row in new.lines[9:13]] == [(None, 3), (None, 0), (8, None), (9, 1)]
    assert new.lines[-1][1] == 14


def test_nothing_changes_without_changes() -> None:
    assert inplace.write(TEXT, {}, PLACES, AROUND, False).text == TEXT


def test_a_taken_back_replacement_leaves_a_link() -> None:
    change = Change("theorem", "low_le", "high_le", "", M, REPLACE)
    inplace.take_back(change, "rule 2")
    new = inplace.write(TEXT, {0: change}, PLACES, AROUND, False).text.split("\n")
    assert new[11:14] == ["  trivial", "", "attribute [to_dual existing _root_.high_le] _root_.low_le"]
    inplace.take_back(change, "rule 1")
    assert change.state == OUT and change.causes == ["rule 2", "rule 1"]


def test_overlapping_declarations_are_one_block() -> None:
    assert inplace.blocks([Place(M, 1, 0, 4, 0), Place(M, 2, 2, 2, 9), Place(M, 4, 1, 6, 0), Place(M, 8, 0, 8, 1)]) == [(1, 6), (8, 8)]


def test_files_see_each_other_through_public_imports() -> None:
    found = files(A="module\npublic import Mathlib.B\nimport Mathlib.C", B="module\npublic import Mathlib.D\nimport Mathlib.E", C="import Mathlib.F", D="", E="", F="")
    assert found.above("Mathlib.A") == {f"Mathlib.{x}" for x in "BCDEF"} and found.below("Mathlib.F") == {"Mathlib.C", "Mathlib.A"}
    assert [found.sees("Mathlib.A", f"Mathlib.{x}") for x in "BCDEF"] == [True, True, True, False, True]
    places = {"x": Place("Mathlib.B", 5, 0, 5, 1), "y": Place("Mathlib.A", 1, 0, 1, 1), "z": Place("Mathlib.F", 1, 0, 1, 1), "w": Place("Mathlib.B", 2, 0, 2, 1)}
    assert [inplace.later(*pair, places, found) for pair in (("x", "y"), ("y", "x"), ("x", "z"), ("x", "w"))] == ["y", "y", None, "x"]


def test_errors_are_read_from_the_log() -> None:
    log = "✖ [3/4] Building Mathlib.A (1s)\nerror: Mathlib/A.lean:12:3: Type mismatch\n  has type\nerror: Lean exited with code 1\nwarning: Mathlib/B.lean:1:2: x"
    assert inplace.errors(log) == {"Mathlib.A": [(12, "Type mismatch")]}


def test_blame_follows_the_rules() -> None:
    seen = files(A="import Mathlib.B", B="", C="")
    changes = {0: Change("tag", "low", "high", "", M), 1: Change("theorem", "low_le", "high_le", "", M, REPLACE), 2: Change("theorem", "b", "c", "", "Mathlib.B", REPLACE)}
    new = inplace.write(TEXT, {k: changes[k] for k in (0, 1)}, PLACES, AROUND, False)
    number = {text: k for k, (text, _, _) in enumerate(new.lines, start=1)}
    declared = [(14, 14, {"high_le", "low"}), (6, 6, {"high"}), (8, 8, set())]
    tag, user = number["attribute [to_dual existing _root_.high] _root_.low"], number["theorem user : True := high_le"]
    assert inplace.blame(M, [user, tag], new, changes, declared, seen) == (1, {0})
    assert inplace.blame(M, [user], new, changes, declared, seen) == (2, {1})
    assert inplace.blame(M, [number["def low : Nat := 0"]], new, changes, declared, seen) == (3, {0})
    assert inplace.blame(M, [number["theorem low_le : True := trivial"]], new, changes, declared, seen) == (4, {1})
    inplace.take_back(changes[1], "")
    assert inplace.blame(M, [number["theorem low_le : True := trivial"]], new, changes, declared, seen) == (4, {2})
    with pytest.raises(RuntimeError):
        inplace.blame("Mathlib.C", [1], None, changes, [], seen)
