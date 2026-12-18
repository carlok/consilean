"""The H7 recipe file and rule O: renaming, twins in opposite orders, and the bookkeeping."""

import pytest

from consilean.anonhash import lean, render9
from consilean.anonhash.score import GoldEntry, build, load_table
from consilean.anonhash.sprint9 import (
    draw_sheet,
    named,
    operation_groups,
    recipe,
    reported,
    rules,
    score,
    sound,
    split_theorems,
    summarize_both,
    without_named,
)
from tests.test_anonhash import FIXTURE, GOLD, ROOT, _table, container, own_rows, rename

FIXTURES = ROOT / "tests" / "fixtures"
OPERATIONS = FIXTURES / "sprint9" / "Operations.lean"
TWINS = ("apply", "partial", "captured", "given", "law")


def _compile(tmp_path, texts: dict[str, str]) -> None:
    for module, body in texts.items():
        path = tmp_path / "src" / f"{module}.lean"
        path.parent.mkdir(exist_ok=True)
        path.write_text(body, encoding="utf-8")
        lean.compile_module(path, module, tmp_path / "lib")


def _hash(tmp_path, module: str, text: str):
    out = tmp_path / f"{module}.tsv"
    lean.hash_modules(ROOT, [module], out, recipe=text, extra=(tmp_path / "lib",))
    return load_table(out)


@container
@pytest.mark.parametrize(
    "source", [FIXTURE, FIXTURES / "sprint8" / "Hierarchy.lean", OPERATIONS], ids=["named", "hierarchy", "operations"]
)
def test_renaming_keeps_every_hash_with_rule_o(source, tmp_path) -> None:
    text = source.read_text(encoding="utf-8")
    modules = {"Plain": text, "CodedA": rename(text, 3)[0], "CodedB": rename(text, 4)[0]}
    _compile(tmp_path, modules)
    seen = []
    for module in modules:
        table = _hash(tmp_path, module, recipe("h7"))
        seen.append(sorted((table.hash[r], table.kind[r], table.size[r], table.auxiliary[r]) for r in own_rows(table, module)))
    assert len(seen[0]) > 40
    assert seen[0] == seen[1] == seen[2]


@container
def test_operations_in_opposite_orders_meet(tmp_path) -> None:
    _compile(tmp_path, {"Plain": OPERATIONS.read_text(encoding="utf-8")})
    before = _hash(tmp_path, "Plain", "unfold instances\n")
    after = _hash(tmp_path, "Plain", recipe("h7"))
    orders = dict(line.split("\t", 2)[:2] for line in (tmp_path / "Plain.tsv.orders").read_text(encoding="utf-8").splitlines()[1:])

    def same(table, a: str, b: str) -> bool:
        return table.hash[table.index[f"Outer.{a}"]] == table.hash[table.index[f"Outer.{b}"]]

    for a, b in (("Act", "Power"), ("Act.act", "Power.power"), ("Act.mk", "Power.mk"), *((f"{t}One", f"{t}Two") for t in TWINS)):
        assert same(after, a, b), (a, b)
        assert not same(before, a, b), (a, b)
    assert not same(after, "selfOne", "selfTwo")
    assert not same(after, "Act", "Combine")
    assert sorted((orders["Outer.Act"], orders["Outer.Power"])) == ["0", "1"]
    # `Assoc`-like classes with a parent, and classes of proofs, are not operations.
    assert "Outer.Pick" in orders and "LawfulBEq" not in orders


@container
def test_undoing_the_order_gives_the_terms_back(tmp_path) -> None:
    _compile(tmp_path, {"Plain": OPERATIONS.read_text(encoding="utf-8")})
    table = _hash(tmp_path, "Plain", recipe("h7"))
    names = [table.name[r] for r in own_rows(table, "Plain") if table.counted(r)]
    listed, out = tmp_path / "names.txt", tmp_path / "check.tsv"
    listed.write_text("\n".join(names) + "\n", encoding="utf-8")
    for text in (recipe("h7"), "order Outer.Act params 2 1 args 2 1\norder Outer.Power params 1 2 args 2 1\n"):
        lean.check_rules(ROOT, ["Plain"], listed, out, recipe=text, extra=(tmp_path / "lib",))
        data = summarize_both(out)
        assert sound(data) and data["order"]["restored"] >= 5


@container
def test_a_definition_unfolds_by_name(tmp_path) -> None:
    source = "def Outer.twice (n : Nat) : Nat := n + n\ndef Outer.a (n : Nat) := Outer.twice (n + 1)\ndef Outer.b (n : Nat) := (n + 1) + (n + 1)\n"
    _compile(tmp_path, {"Plain": source})
    for text, expected in (("", False), ("unfold Outer.twice\n", True)):
        table = _hash(tmp_path, "Plain", text)
        assert (table.hash[table.index["Outer.a"]] == table.hash[table.index["Outer.b"]]) is expected


def test_the_main_recipe_names_nothing_and_the_hint_names_one() -> None:
    assert rules(recipe("h7")) == ["unfold instances", "erase hints", "order operations"]
    assert named(recipe("h7")) == named(recipe("h6")) == []
    assert named(recipe("h7-hint")) == ["Pow"]
    assert named("unfold Foo.bar # why\n#order X\n") == ["Foo.bar"]


def test_a_pair_the_recipe_names_is_left_out() -> None:
    gold = [GoldEntry("Pow", "SMul", "1 2", False), GoldEntry("a", "b", "", False)]
    assert without_named(gold, ["Pow"]) == [gold[1]]


def test_a_class_with_one_statement_twice_is_a_restatement() -> None:
    table = _table()
    table.add("third_comm", "M", "theorem", False, 9, "c", (0,))
    statements = {name: name for name in table.name}
    data = split_theorems(table, GOLD, statements)
    assert (data["classes"], len(data["analogy"]), data["pairs"]) == (1, 1, [])
    statements["third_comm"] = statements["mul_comm"]
    data = split_theorems(table, GOLD, statements)
    assert (len(data["restatement"]), data["analogy"], data["pairs"]) == (1, [], [("mul_comm", "third_comm")])
    assert reported(data["pairs"], [["x", "mul_comm"], ["mul_comm", "third_comm"]]) == 1
    assert reported(data["pairs"], [["x", "mul_comm"]]) == 0


def test_only_groups_that_rule_o_merges_are_listed() -> None:
    after = {"Mul": "s", "Add": "s", "Inv": "i"}
    assert operation_groups({**after, "Add": "other"}, after) == [["Add", "Mul"]]
    assert operation_groups(after, after) == []


def test_the_sheet_does_not_depend_on_the_order_of_the_classes() -> None:
    classes = [[f"a{i}", f"b{i}"] for i in range(300)]
    assert draw_sheet(classes) == draw_sheet(classes[::-1])
    assert len(draw_sheet(classes)) == 100


def test_the_check_file_has_two_verdicts(tmp_path) -> None:
    path = tmp_path / "check.tsv"
    path.write_text("name\tverdict\torder\na\tequal\trestored\nb\tunchanged\tdifferent\nc\tnot equal\tunchanged\n", encoding="utf-8")
    data = summarize_both(path)
    assert (data["kernel"]["rejected"], data["order_failed"]) == (["c"], ["b"])
    assert not sound(data)


def test_only_unfiltered_and_unreported_pairs_are_listed() -> None:
    row = {"left": "a", "right": "b", "statements": "identical", "reason": "none", "signature": "a : p", "reported": False}
    rows = [row, {**row, "left": "seen", "reported": True}, {**row, "left": "old", "reason": "deprecated"}]
    rows.append({**row, "left": "A.fun_mul", "right": "A.mul"})
    text = render9.restatements(rows, {"mathlib": "v0", "lean": "v0", "revision": "r", "seed": 0})
    assert "Pairs: 2. Of these, 1 are" in text and "Left: 1. Shown: 1" in text
    assert "| `a` | `b` | `a : p` |" in text and "`seen`" not in text and "`old`" not in text


def test_tables_state_the_verdict_and_print_the_recipes() -> None:
    table = _table()
    row = score(table, GOLD, "")
    for key in ("non_reorder_hits", "reorder_hits"):
        row.pop(key)
    kernel = {"checked": 1, "verdicts": {"equal": 1}, "rejected": [], "undecided": []}
    data = {
        "held": False,
        "recipes": {"h5": row, "h7": row},
        "texts": {"h5": "", "h7": recipe("h7")},
        "gained": 1,
        "lost": [],
        "hint": {"added": 2, "again": 1, "share": 0.5, "held": False},
        "soundness": {"kernel": kernel, "order": {"restored": 1}, "order_failed": []},
        "report": build(table, GOLD),
        "operations": {"classes": 2, "moved": 1, "recursors": 0, "over": [], "groups": [["Act", "Power"]]},
        "theorems": {"classes": 1, "restatement": 0, "analogy": 1, "pairs": 0, "reported": 0, "groups": 0},
        "sheet": [{"size": 2, "members": [{"name": "a", "signature": "a : x | y"}]}],
        "steps": [lean.Step("hash", 1.0, 2**30)],
    }
    files = render9.tables(data, {"mathlib": "v0", "lean": "v0", "revision": "r", "seed": 0})
    control = files["sprint9-control.md"]
    assert "**The prediction missed.**" in control and "order operations" in control
    assert "| 1 | | 2 | `a : x \\| y` |" in files["sprint9-review.md"]
    assert all(text.startswith("# Sprint 9") for text in files.values())
