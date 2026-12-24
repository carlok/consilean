"""The list of open pairs, from a small diff."""

import io
import json
import urllib.error

import pytest

from consilean.anonhash import openpairs
from consilean.anonhash.sprint13 import order_of
from consilean.ingest.corpus import repo_root

DIFF = """\
diff --git a/Mathlib/Order/A.lean b/Mathlib/Order/A.lean
index 1..2 100644
--- a/Mathlib/Order/A.lean
+++ b/Mathlib/Order/A.lean
@@ -1,9 +1,9 @@
 @[to_dual]
 theorem already : True := trivial
-/-- Lower. -/
-def lower : Nat := 0
+@[to_dual (attr := simp)
+/-- Upper. The definition of to_dual is elsewhere. -/]
+def upper : Nat := 0
 def untouched : Nat := 0
+attribute [to_dual existing (reorder := 1 2) bot] top
-def renamed : Nat := 0
+def newName : Nat := 0
-theorem moved : True := trivial
diff --git a/Mathlib/Order/B.lean b/Mathlib/Order/B.lean
index 1..2 100644
--- a/Mathlib/Order/B.lean
+++ b/Mathlib/Order/B.lean
@@ -1,1 +1,2 @@
+theorem moved : True := trivial
 def sup : Nat := 0
"""


def row(first: str, second: str, module: str = "Mathlib.Order.A", order: str = "") -> dict:
    return {"pair": [first, second], "order": order, "module": module, "modules": [module, module]}


def test_a_tag_belongs_to_the_declaration_after_it() -> None:
    assert openpairs.tagged(openpairs.files_of(DIFF)["Mathlib/Order/A.lean"]) == {"upper", "top", "bot"}


def added(*lines: str) -> list[str]:
    return ["@@ -1 +1 @@", *("+" + line for line in lines)]


def test_words_in_comments_declare_nothing() -> None:
    lines = added("@[to_dual (attr := instance_reducible)", "/-- Any structure with", "class infima is a def of one. -/]", "def ofInf : Nat := 0", "-- to_dual is not used here", "def plain : Nat := 0")
    assert openpairs.tagged(lines) == {"ofInf"}


def test_a_tag_can_share_the_line_of_its_declaration() -> None:
    assert openpairs.tagged(added("@[to_dual (attr := simp)] protected lemma a : True := trivial", "@[to_dual /-- A theorem of b. -/] theorem c : True := trivial")) == {"a", "c"}


def test_an_attribute_can_list_names_over_several_lines() -> None:
    assert openpairs.tagged(added("attribute [to_dual existing] a b", "  c", "def d : Nat := 0", "  e")) == {"a", "b", "c"}


def test_other_commands_and_the_end_of_a_hunk_stop_a_tag() -> None:
    assert openpairs.tagged([*added("to_dual_for X.mk := {", "def a : Nat := 0", "@[to_dual]"), *added("def b : Nat := 0")]) == set()


def test_a_written_name_must_fit_the_whole_name() -> None:
    diff = DIFF.replace("+def upper", "+def Other.upper")
    assert openpairs.pairs_tagged(diff, [row("N.lower", "N.upper"), row("N.lower", "Other.upper")]) == [["N.lower", "Other.upper"]]
    assert openpairs.fits("N.upper", "_root_.N.upper") and not openpairs.fits("N.supper", "upper")


def test_only_pairs_of_that_file_are_tagged() -> None:
    rows = [row("N.lower", "N.upper"), row("X.bot", "X.top"), row("N.untouched", "N.already"), row("N.upper", "N.lower", "Mathlib.Order.B")]
    assert openpairs.pairs_tagged(DIFF, rows) == [["N.lower", "N.upper"], ["X.bot", "X.top"]]


def test_a_name_is_removed_if_nothing_declares_it_again() -> None:
    assert openpairs.names_removed(DIFF, [row("N.renamed", "N.untouched"), row("N.moved", "N.upper")]) == ["N.renamed"]


@pytest.mark.parametrize("order", ["", "1 2 4 3", "3 4 1 2 6 5", "3 2 1 6 5 4 8 7", "2 3 1"])
def test_cycles_give_back_the_order(order: str) -> None:
    assert order_of(openpairs.cycles(order)) == tuple(map(int, order.split()))


def test_sections() -> None:
    assert [openpairs.section(m) for m in ("Mathlib.Order.Lattice", "Mathlib.CategoryTheory.Over", "Mathlib.CategoryTheoryOfNothing", "Init.Data.List.Basic")] == [
        "Order theory", "Category theory", "Order theory", "Lean core and Batteries",
    ]


def test_every_clean_pair_is_listed_once_or_counted_as_left_out() -> None:
    generated = repo_root() / "docs" / "generated"
    rows = openpairs.read_clean((generated / openpairs.CLEAN).read_text(encoding="utf-8"))
    record = json.loads((generated / openpairs.RECORD).read_text(encoding="utf-8"))
    text = (generated / openpairs.LIST).read_text(encoding="utf-8")
    out = {tuple(p) for p in record["tagged_on_master"]} | {tuple(r["pair"]) for r in rows if set(r["pair"]) & set(record["removed_on_master"])}
    assert f"{len(rows)} pairs, by the module" in (generated / openpairs.CLEAN).read_text(encoding="utf-8")
    for r in rows:
        assert text.count(f"| `{r['pair'][0]}` | `{r['pair'][1]}` |") == (tuple(r["pair"]) not in out)


def test_the_list_shows_what_was_tried() -> None:
    rows = [{"pair": ["a", "b"], "order": "", "module": "Mathlib.Order.A"}, {"pair": ["c", "d"], "order": "2 1", "module": "Mathlib.Order.B"}]
    record = {"read_on": "", "master": "m", "commits_since": 0, "tagged_on_master": [], "removed_on_master": [], "pulls_read": [], "pulls": {}}
    meta = {"mathlib": "v", "older": "o", "hit": 1, "answers": 2}
    change = {"kind": "tag", "source": "a", "target": "b", "state": "in", "module": "Mathlib.Order.A"}
    theorem = {"kind": "theorem", "source": "x", "target": "y", "state": "replace", "module": "Mathlib.Order.A"}
    tests = {"votes": {"clean": [["a", "b", 3, 1], ["c", "d", 0, 0]], "doubtful": []}, "runs": {"main": {"start": 0, "changes": [change, theorem]}}}
    text = openpairs.render(rows, record, meta, tests)
    assert "| `a` | `b` | 3 – 1 | yes |" in text and "| `c` | `d` |  |  | `1 2` |" in text
    assert "Mathlib/Order/A.lean) | 1 |" in text
    plain = openpairs.render(rows, record, meta)
    assert "| `a` | `b` |\n" in plain and "Where to start" not in plain


def test_a_page_is_asked_for_again_when_github_is_not_available(monkeypatch) -> None:
    answers, waits = [503, 429, None, 404], []

    def urlopen(request, timeout):
        code = answers.pop(0)
        if code:
            raise urllib.error.HTTPError(request.full_url, code, "", {"Retry-After": "7"}, None)
        return io.BytesIO(b"page")

    monkeypatch.setattr(openpairs.urllib.request, "urlopen", urlopen)
    monkeypatch.setattr(openpairs.time, "sleep", waits.append)
    assert openpairs.get("https://example.org") == "page"
    assert waits == [openpairs.PAUSE, 7, openpairs.PAUSE, 7, openpairs.PAUSE]
    with pytest.raises(urllib.error.HTTPError, match="404"):
        openpairs.get("https://example.org")
