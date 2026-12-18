"""The anonymous hash: renaming, the negative case, and the scoring on small tables."""

import random
import re
from pathlib import Path

import pytest

from consilean.anonhash import lean
from consilean.anonhash.ceiling import ceilings
from consilean.anonhash.cli import SMOKE_MODULE
from consilean.anonhash.score import (
    GoldEntry,
    Table,
    build,
    chance_baseline,
    collision_classes,
    load_table,
    missing_twins,
    score_gold,
    split_explained,
)
from consilean.ingest.corpus import load_spec, repo_root

ROOT = repo_root()
FIXTURE = ROOT / "tests" / "fixtures" / "sprint7" / "Named.lean"

container = pytest.mark.skipif(not lean.in_container(), reason="run through container/sprint7.sh test")

# Everything in the fixture that it does not declare itself.
KEEP = set(
    "universe namespace end class structure inductive mutual def theorem axiom opaque instance private unsafe partial "
    "extends where fun if then else rfl Type Nat List trans symm congrArg".split()
)


def rename(source: str, seed: int) -> tuple[str, dict[str, str]]:
    """Replace every name the file declares or binds by a random code."""
    body = re.sub(r"/-!.*?-/", "", source, flags=re.S)
    rng = random.Random(seed)
    codes: dict[str, str] = {}

    def code(match: re.Match) -> str:
        word = match.group(0)
        if word in KEEP or word == "_":
            return word
        if word not in codes:
            codes[word] = "x" + "".join(rng.choices("abcdefghijklmnopqrstuvwxyz0123456789", k=12))
        return codes[word]

    return re.sub(r"[A-Za-z_][A-Za-z0-9_]*", code, body), codes


@pytest.fixture(scope="module")
def hashed(tmp_path_factory) -> dict[str, Table]:
    """The fixture and two renamed copies, hashed over `Init`."""
    work = tmp_path_factory.mktemp("anonhash")
    source = FIXTURE.read_text(encoding="utf-8")
    texts = {"Named": source, "CodedA": rename(source, 1)[0], "CodedB": rename(source, 2)[0]}
    tables = {}
    for module, text in texts.items():
        path = work / "src" / f"{module}.lean"
        path.parent.mkdir(exist_ok=True)
        path.write_text(text, encoding="utf-8")
        lean.compile_module(path, module, work / "lib")
        out = work / f"{module}.tsv"
        lean.hash_modules(ROOT, [module], out, extra=(work / "lib",))
        tables[module] = load_table(out)
    return tables


def own_rows(table: Table, module: str) -> list[int]:
    return [row for row in range(len(table.name)) if table.module[row] == module]


@container
def test_renaming_every_declaration_keeps_every_hash(hashed) -> None:
    named = hashed["Named"]
    rows = own_rows(named, "Named")
    assert len(rows) > 50
    expected = sorted((named.hash[r], named.kind[r], named.size[r], named.auxiliary[r]) for r in rows)
    _, codes = rename(FIXTURE.read_text(encoding="utf-8"), 1)
    for module in ("CodedA", "CodedB"):
        table = hashed[module]
        coded = own_rows(table, module)
        got = sorted((table.hash[r], table.kind[r], table.size[r], table.auxiliary[r]) for r in coded)
        assert got == expected
        # The copy really is renamed: no declared name of the original is left.
        left = {table.name[r] for r in coded} & {named.name[r] for r in rows}
        assert left == set()
        words = {word for r in coded if not table.auxiliary[r] for word in re.split(r"[.]", table.name[r])}
        assert not words & set(codes)


@container
def test_hash_sees_binder_kinds_and_literals(hashed) -> None:
    table = hashed["Named"]

    def digest(name: str) -> str:
        return table.hash[table.index[f"Outer.{name}"]]

    assert digest("explicitId") != digest("implicitId")
    assert digest("three") != digest("four")
    assert digest("Packed.fst") != digest("Packed.snd")


@container
def test_nat_addition_and_multiplication_do_not_collide(hashed) -> None:
    table = hashed["Named"]
    assert table.hash[table.index["instAddNat"]] != table.hash[table.index["instMulNat"]]
    assert table.hash[table.index["Nat.add"]] != table.hash[table.index["Nat.mul"]]
    assert table.hash[table.index["Add"]] == table.hash[table.index["Mul"]]


AUTO_DECLS = """import {module}
import Batteries.Tactic.Lint.Basic
open Lean
run_cmd do
  let env ← getEnv
  let auto := env.constants.fold (init := #[]) fun acc n _ => if env.isAutoDecl n then acc.push n.toString else acc
  IO.FS.writeFile "{out}" ("\\n".intercalate auto.toList)
"""


@container
def test_auxiliary_flag_is_the_batteries_rule(tmp_path: Path) -> None:
    """`lean/AnonymousHash.lean` restates `isAutoDecl` without importing Batteries."""
    modules = [SMOKE_MODULE, "Batteries.Tactic.Lint.Basic"]
    expected = tmp_path / "auto.txt"
    (tmp_path / "Auto.lean").write_text(AUTO_DECLS.format(module=SMOKE_MODULE, out=expected), encoding="utf-8")
    lean.run("auto-decls", ["lean", str(tmp_path / "Auto.lean")], env={"LEAN_PATH": lean.lean_path()})
    out = tmp_path / "table.tsv"
    lean.hash_modules(ROOT, modules, out)
    table = load_table(out)
    uncounted = {"constructor", "recursor", "quotient"}
    rows = [row for row in range(len(table.name)) if table.kind[row] not in uncounted]
    auto = set(expected.read_text(encoding="utf-8").split("\n"))
    assert {table.name[r] for r in rows if table.auxiliary[r]} == {table.name[r] for r in rows} & auto


@container
def test_volume_is_at_the_pin() -> None:
    lean.require_pin(load_spec(ROOT / "corpora" / "mathlib-sprint7.toml"))


def _table() -> Table:
    table = Table()
    rows = [
        ("Mul", "structure", False, 5, "s", ()),
        ("Add", "structure", False, 5, "s", ()),
        ("mul_comm", "theorem", False, 9, "c", (0,)),
        ("add_comm", "theorem", False, 9, "c", (1,)),
        ("one_mul", "theorem", False, 9, "om", (0,)),
        ("zero_add", "theorem", False, 9, "za", (1,)),
        ("uses_one_mul", "theorem", False, 7, "u1", (4,)),
        ("uses_zero_add", "theorem", False, 7, "u2", (5,)),
        ("Mul.mk", "constructor", True, 3, "k", (0,)),
        ("Add.mk", "constructor", True, 3, "k", (1,)),
        ("other_comm", "theorem", False, 9, "c", (0,)),
    ]
    for name, kind, auxiliary, size, digest, deps in rows:
        table.add(name, "M", kind, auxiliary, size, digest, deps)
    return table


GOLD = [
    GoldEntry("Mul", "Add", "", False),
    GoldEntry("Mul.mk", "Add.mk", "", False),
    GoldEntry("Unit", "Unit", "", False),
    GoldEntry("gone", "add_comm", "", False),
    GoldEntry("mul_comm", "add_comm", "", True),
    GoldEntry("one_mul", "zero_add", "", False),
    GoldEntry("uses_one_mul", "uses_zero_add", "1 2", False),
]


def test_gold_recall_and_exclusions() -> None:
    scored = score_gold(_table(), GOLD)
    main = scored["non_reorder"]
    assert (main["pairs"], main["recovered"]) == (3, 2)
    assert main["misses"] == {"local": 1, "inherited": 0}
    assert main["excluded"] == {
        "a side is a constructor": 1,
        "a side is not a constant of the environment": 1,
        "maps a name to itself": 1,
    }
    assert (scored["reorder"]["pairs"], scored["reorder"]["recovered"]) == (1, 0)
    assert scored["reorder"]["misses"] == {"local": 0, "inherited": 1}
    assert scored["universe_only_reorder"] == 1


def test_a_class_is_explained_only_when_gold_connects_all_members() -> None:
    table = _table()
    classes = collision_classes(table)
    assert [[table.name[r] for r in rows] for rows in classes] == [["add_comm", "mul_comm", "other_comm"], ["Add", "Mul"]]
    explained, unexplained = split_explained(table, classes, GOLD)
    assert [table.name[r] for r in explained[0]] == ["Add", "Mul"]
    assert len(unexplained) == 1


def test_missing_twins_need_a_partner_for_every_dependency() -> None:
    table = _table()
    assert [table.name[r] for r in missing_twins(table)] == ["one_mul", "zero_add"]


def test_chance_pairs_match_kind_and_are_never_gold() -> None:
    table = _table()
    pairs = [(table.index["Mul"], table.index["Add"]), (table.index["mul_comm"], table.index["add_comm"])]
    first = chance_baseline(table, pairs, GOLD)
    assert first == chance_baseline(table, pairs, GOLD)
    # The only pool of structures is the gold pair itself, so nothing is drawn for it.
    assert first["pairs"] == 1


def test_report_states_a_miss() -> None:
    report = build(_table(), GOLD)
    assert report["control"]["held"] is False
    assert report["classes"]["explained"] == 1
    assert report["missing_twins_total"] == 2


def test_ceiling_needs_every_difference_on_the_path_removed() -> None:
    table = Table()
    rows = [
        ("One.toOfNat1", "definition", 4, "one", ()),
        ("Zero.toOfNat0", "definition", 4, "zero", ()),
        ("Pow", "structure", 5, "pow", ()),
        ("SMul", "structure", 5, "smul", ()),
        ("one_mul", "theorem", 9, "a", (0,)),
        ("zero_add", "theorem", 9, "b", (1,)),
        ("pow_zero", "theorem", 9, "c", (0, 2)),
        ("zero_nsmul", "theorem", 9, "d", (1, 3)),
        ("longer", "theorem", 9, "e", (0,)),
        ("shorter", "theorem", 8, "f", (1,)),
    ]
    for name, kind, size, digest, deps in rows:
        table.add(name, "M", kind, False, size, digest, deps)
    gold = [
        GoldEntry("One.toOfNat1", "Zero.toOfNat0", "", False),
        GoldEntry("Pow", "SMul", "1 2", False),
        GoldEntry("one_mul", "zero_add", "", False),
        GoldEntry("pow_zero", "zero_nsmul", "", False),
        GoldEntry("longer", "shorter", "", False),
    ]
    kept = {tuple(row["removed"]): row["kept"] for row in ceilings(table, gold)["rows"]}
    assert kept[()] == 0
    assert kept[("numerals",)] == 2
    assert kept[("argument order",)] == 0
    assert kept[("numerals", "argument order")] == 3
