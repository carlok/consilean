"""The H6 rules: renaming with every recipe, and the bookkeeping around the kernel check."""


import re

import pytest

from consilean.anonhash import lean
from consilean.anonhash.score import GoldEntry, load_table
from consilean.anonhash.sprint8 import RECIPE, RECIPES, recipe_text, summarize, unordered
from tests.test_anonhash import FIXTURE, ROOT, container, own_rows, rename

FIXTURES = ROOT / "tests" / "fixtures"


@container
@pytest.mark.parametrize("source", [FIXTURE, FIXTURES / "sprint8" / "Hierarchy.lean"], ids=["named", "hierarchy"])
def test_renaming_keeps_every_hash_with_a_recipe(source, tmp_path) -> None:
    text = source.read_text(encoding="utf-8")
    for module, body in {"Plain": text, "Coded": rename(text, 3)[0]}.items():
        path = tmp_path / "src" / f"{module}.lean"
        path.parent.mkdir(exist_ok=True)
        path.write_text(body, encoding="utf-8")
        lean.compile_module(path, module, tmp_path / "lib")
    digests = {}
    for recipe in ("", "P", RECIPE):
        seen = []
        for module in ("Plain", "Coded"):
            out = tmp_path / f"{module}.tsv"
            lean.hash_modules(ROOT, [module], out, recipe=recipe_text(recipe), extra=(tmp_path / "lib",))
            table = load_table(out)
            seen.append(sorted((table.hash[r], table.kind[r], table.size[r], table.auxiliary[r]) for r in own_rows(table, module)))
        assert len(seen[0]) > 50
        assert seen[0] == seen[1]
        digests[recipe] = seen[0]
    if source.stem == "Hierarchy":
        assert digests[""] != digests["P"] != digests[RECIPE]


def test_no_rule_names_a_declaration() -> None:
    """Between the rules header and the constants, only these names may be quoted."""
    text = (ROOT / "lean" / "AnonymousHash.lean").read_text(encoding="utf-8")
    rules = text[text.index("/-! ## The rewrite rules of H6") : text.index("/-! ## Constants -/")]
    assert set(re.findall(r"``([\w.]+)", rules)) == {"optParam", "autoParam", "Nat.zero", "Nat.succ"}
    assert not re.findall(r"(?<![`\w])`[\w.]+(?!`)\b(?!`)", re.sub(r"/-.*?-/|--.*", "", rules, flags=re.S).replace("``", ""))


def test_recipes_are_every_subset() -> None:
    assert RECIPES == ["", "U", "P", "E", "U,P", "U,E", "P,E", "U,P,E"]


def test_a_rejected_rewriting_is_not_undecided() -> None:
    found = {"a": "equal", "b": "unchanged", "c": "not equal", "d": "undecided", "e": "ill-typed: other", "f": "error: timeout"}
    data = summarize(found)
    assert (data["rejected"], data["undecided"]) == (["c", "e"], ["d", "f"])


def test_a_dual_pair_counts_once() -> None:
    gold = [GoldEntry("a", "b", "", False), GoldEntry("b", "a", "", False), GoldEntry("c", "c", "", False)]
    assert unordered(gold) == [gold[0], gold[2]]


def test_tables_render_and_state_the_verdict() -> None:
    from consilean.anonhash import render8
    from consilean.anonhash.score import build, score_gold
    from tests.test_anonhash import GOLD, _table

    table = _table()
    scored = score_gold(table, GOLD)
    dual = {group: scored[group] for group in ("non_reorder", "reorder")}
    report = build(table, GOLD)
    row = {"pairs": 3, "recovered": 2, "reorder_pairs": 1, "reorder_recovered": 0, "chance": 0.0, "over": 0}
    data = {
        "recipes": [{**row, "recipe": recipe, "recall": 0.2} for recipe in RECIPES],
        "held": False,
        "gained": 1,
        "lost": [("a", "b|c")],
        "soundness": summarize({"a": "equal", "b": "original rejected too"}),
        "dual_h5": dual,
        "dual_h6": dual,
        "report": report,
        "h5_classes": report["classes"],
        "over": ["x"],
    }
    meta = {"mathlib": "v0", "lean": "v0", "revision": "r", "seed": 0}
    files = render8.tables(data, [lean.Step("hash", 1.0, 2**30)], meta)
    control = files["sprint8-control.md"]
    assert "**The prediction missed.**" in control
    assert render8.MEASURE_COMMAND in control and "H6 amendments" in control
    assert all(text.startswith("# Sprint 8") for text in files.values())
