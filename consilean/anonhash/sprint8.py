"""H6: the anonymous hash after unfolding. Gates first, then one measurement. No model calls.

Definitions are the H6 amendments in `docs/PREREGISTRATION.md`. From the host:
`sh container/sprint7.sh gates8`, then `sh container/sprint7.sh measure8`.
"""

from __future__ import annotations

import filecmp
import json
import random
from collections import Counter
from itertools import combinations
from pathlib import Path

from consilean.anonhash import lean
from consilean.anonhash.cli import SMOKE_MODULE, SMOKE_PAIRS
from consilean.anonhash.score import SEED, GoldEntry, Table, build, chance_baseline, load_gold, load_table, score_gold
from consilean.ingest.corpus import repo_root

RULES = ("U", "P", "E")
RECIPE = "U,P,E"
RECIPES = [",".join(rules) for size in range(len(RULES) + 1) for rules in combinations(RULES, size)]
LINES = {"U": "unfold instances", "P": "prefer parent paths", "E": "erase hints"}
SAMPLE = 10_000
RECALL = 0.70
CHANCE = 0.005
MUST_COLLIDE = (("Monoid", "AddMonoid", True), ("MulOneClass", "AddZeroClass", True), *SMOKE_PAIRS)
MUST_DIFFER = ("sub", "op", "unit", "nat", "le")
# The kernel rejects the rewriting. Anything else that is not a pass is undecided.
REJECTED = ("not equal", "ill-typed")


def recipe_text(letters: str) -> str:
    """The recipe file for a list of H6 rules."""
    return "".join(LINES[letter] + "\n" for letter in letters.split(",") if letter)


def verdicts(path: Path) -> dict[str, str]:
    lines = path.read_text(encoding="utf-8").splitlines()[1:]
    return dict(line.rsplit("\t", 1) for line in lines)


def summarize(found: dict[str, str]) -> dict:
    passed = {"equal", "unchanged"}
    return {
        "checked": len(found),
        "verdicts": dict(sorted(Counter(found.values()).items())),
        "rejected": sorted(name for name, verdict in found.items() if verdict.startswith(REJECTED)),
        "undecided": sorted(
            name for name, verdict in found.items() if verdict not in passed and not verdict.startswith(REJECTED)
        ),
    }


def sample_names(table: Table) -> list[str]:
    """Non-auxiliary declarations, uniform without replacement."""
    names = sorted(table.name[row] for row in range(len(table.name)) if table.counted(row))
    return sorted(random.Random(SEED).sample(names, SAMPLE))


def check(names: list[str], label: str, modules: list[str]) -> dict:
    cache = lean.cache_dir()
    listed, out = cache / f"check-{label}.txt", cache / f"check-{label}.tsv"
    listed.write_text("\n".join(names) + "\n", encoding="utf-8")
    lean.check_rules(repo_root(), modules, listed, out, recipe=recipe_text(RECIPE))
    found = verdicts(out)
    if set(found) != set(names):
        raise RuntimeError("the kernel check did not answer for every name")
    return summarize(found)


def gates(namespace: str) -> dict:
    """Every gate that needs Mathlib. The renaming gate is in `tests/test_sprint8.py`."""
    root, cache = repo_root(), lean.cache_dir()
    recorded = cache / "mathlib.tsv"
    empty = cache / "h6-empty.tsv"
    lean.hash_modules(root, [namespace], empty)
    identical = filecmp.cmp(recorded, empty, shallow=False)
    empty.unlink()

    smoke = cache / "h6-smoke.tsv"
    lean.hash_modules(root, [SMOKE_MODULE], smoke, recipe=recipe_text(RECIPE))
    table = load_table(smoke)
    pairs = [
        {"left": a, "right": b, "expected": expected, "collide": table.hash[table.index[a]] == table.hash[table.index[b]]}
        for a, b, expected in MUST_COLLIDE
    ]

    source = root / "tests" / "fixtures" / "sprint8" / "Rules.lean"
    lean.compile_module(source, "Rules", cache / "lib")
    rules = cache / "h6-rules.tsv"
    lean.hash_modules(root, ["Rules"], rules, recipe=recipe_text(RECIPE), extra=(cache / "lib",))
    table = load_table(rules)
    for stem in MUST_DIFFER:
        a, b = f"Differ.{stem}₁", f"Differ.{stem}₂"
        pairs.append(
            {"left": a, "right": b, "expected": False, "collide": table.hash[table.index[a]] == table.hash[table.index[b]]}
        )

    soundness = check(sample_names(load_table(recorded)), "sample", [namespace])
    return {
        "empty_recipe_identical": identical,
        "pairs": pairs,
        "soundness": soundness,
        "passed": identical and all(p["expected"] == p["collide"] for p in pairs) and not soundness["rejected"],
    }


def unordered(gold: list[GoldEntry]) -> list[GoldEntry]:
    """One entry for a pair stored in both directions: the first by source name."""
    seen: set[frozenset[str]] = set()
    out = []
    for entry in gold:
        key = frozenset((entry.source, entry.target))
        if key not in seen:
            seen.add(key)
            out.append(entry)
    return out


def recovered(table: Table, pairs: list[tuple[int, int]]) -> set[tuple[str, str]]:
    return {(table.name[a], table.name[b]) for a, b in pairs if table.hash[a] == table.hash[b]}


def measure(namespace: str) -> dict:
    root, cache = repo_root(), lean.cache_dir()
    gold = load_gold(cache / "gold.tsv")
    dual_path = cache / "gold-dual.tsv"
    steps = [lean.gold_key(root, dual_path, source="ToDualKey")]
    dual = unordered(load_gold(dual_path))
    rows, hits = [], {}
    result: dict = {}
    for recipe in RECIPES:
        out = cache / "h6-recipe.tsv"
        step = lean.hash_modules(root, [namespace], out, recipe=recipe_text(recipe))
        steps.append(lean.Step(f"hash, recipe {recipe or 'empty'}", step.seconds, step.peak_bytes))
        over = [line for line in Path(f"{out}.over").read_text(encoding="utf-8").splitlines() if line]
        table = load_table(out)
        scored = score_gold(table, gold)
        chance = chance_baseline(table, scored["pairs"]["non_reorder"], gold)
        rows.append(
            {
                "recipe": recipe,
                "pairs": scored["non_reorder"]["pairs"],
                "recovered": scored["non_reorder"]["recovered"],
                "recall": scored["non_reorder"]["recall"],
                "reorder_pairs": scored["reorder"]["pairs"],
                "reorder_recovered": scored["reorder"]["recovered"],
                "chance": chance["rate"],
                "over": len(over),
            }
        )
        if recipe in ("", RECIPE):
            pairs = scored["pairs"]
            hits[recipe] = recovered(table, pairs["non_reorder"]) | recovered(table, pairs["reorder"])
            against_dual = score_gold(table, dual)
            label = "h6" if recipe else "h5"
            result[f"dual_{label}"] = {group: against_dual[group] for group in ("non_reorder", "reorder")}
            for group in result[f"dual_{label}"].values():
                group.pop("local_rows")
            if recipe:
                result["report"] = build(table, gold)
                result["over"] = over
                out.rename(cache / "h6.tsv")
            else:
                result["h5_classes"] = build(table, gold)["classes"]
        del table, scored
    gained, lost = hits[RECIPE] - hits[""], hits[""] - hits[RECIPE]
    result["gained"] = len(gained)
    result["lost"] = sorted(lost)
    result["soundness"] = check(sorted({name for pair in gained for name in pair}), "gained", [namespace])
    result["recipes"] = rows
    main = rows[-1]
    result["held"] = main["recall"] >= RECALL and main["chance"] <= CHANCE and not result["soundness"]["rejected"]
    result["steps"] = steps
    return result


def write(command: str, spec) -> None:
    from consilean.anonhash import render8

    meta = {"mathlib": spec.mathlib, "lean": spec.lean, "revision": spec.revision, "seed": SEED}
    out = repo_root() / "docs" / "generated"
    if command == "gates8":
        result = gates(spec.namespace)
        files = {"sprint8-gates.md": render8.gates(result, meta)}
    else:
        result = measure(spec.namespace)
        steps = result.pop("steps")
        files = render8.tables(result, steps, meta)
        files["sprint8-control.json"] = (
            json.dumps({"config": meta, **{k: v for k, v in result.items() if k != "report"}}, indent=2) + "\n"
        )
    for name, text in files.items():
        (out / name).write_text(text, encoding="utf-8")
        print(f"wrote docs/generated/{name}")
    if command == "gates8" and not result["passed"]:
        raise SystemExit("a gate failed")
