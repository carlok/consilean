"""H7: recipes in a file, and one order for operations. Gates first, then one measurement. No model calls.

Definitions are the H7 amendments in `docs/PREREGISTRATION.md`. From the host:
`sh container/sprint7.sh gates9`, then `sh container/sprint7.sh measure9`.
"""

from __future__ import annotations

import filecmp
import json
import random
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

from consilean.anonhash import lean
from consilean.anonhash.cli import SMOKE_MODULE
from consilean.anonhash.score import (
    SEED,
    GoldEntry,
    Table,
    build,
    chance_baseline,
    collision_classes,
    load_gold,
    load_table,
    score_gold,
    split_explained,
)
from consilean.anonhash.sprint8 import MUST_COLLIDE, MUST_DIFFER, recovered, sample_names, summarize
from consilean.ingest.corpus import repo_root

RECALL = 0.95
CHANCE = 0.005
HINT_SHARE = 0.95
SHEET = 100
SHEET_MEMBERS = 6
ORDER_COLLIDE = (("Pow", "SMul", True), ("Pow.pow", "SMul.smul", True))
ORDER_DIFFER = ("pow", "smul")
# Each must be refused, with this in the message, and nothing hashed.
BAD_RECIPES = (
    ("a misspelled rule", "unfold all instances\n", "unknown rule"),
    ("an unknown declaration to unfold", "unfold No.Such.Definition\n", "unknown declaration"),
    ("an unknown class to order", "order No.Such.Class params 1 args 1\n", "unknown declaration"),
    ("a class that is not an operation", "order Monoid params 1 args 1\n", "not an operation class"),
    ("a repeated position", "order Pow params 1 1 args 2 1\n", "not a permutation"),
    ("too many positions", "order Pow params 2 1 args 1 2 3\n", "not a permutation"),
    ("two orders for one class", "order Pow params 2 1 args 2 1\norder Pow params 1 2 args 2 1\n", "two orders"),
)


def recipe(name: str) -> str:
    return (repo_root() / "recipes" / f"{name}.recipe").read_text(encoding="utf-8")


def rules(text: str) -> list[str]:
    """The lines of a recipe without comments."""
    lines = (" ".join(line.split("#")[0].split()) for line in text.splitlines())
    return [line for line in lines if line]


def named(text: str) -> list[str]:
    """The declarations a recipe names, one per line that names one."""
    found = []
    for line in rules(text):
        words = line.split()
        if (words[0] == "order" and words[1] != "operations") or (words[0] == "unfold" and words[1] != "instances"):
            found.append(words[1])
    return found


def without_named(gold: list[GoldEntry], names: list[str]) -> list[GoldEntry]:
    return [entry for entry in gold if entry.source not in names and entry.target not in names]


def summarize_both(path: Path) -> dict:
    """The kernel's verdicts, and those on undoing the order."""
    rows = [line.rsplit("\t", 2) for line in path.read_text(encoding="utf-8").splitlines()[1:]]
    order = {name: verdict for name, _, verdict in rows}
    return {
        "names": set(order),
        "kernel": summarize({name: verdict for name, verdict, _ in rows}),
        "order": dict(sorted(Counter(order.values()).items())),
        "order_failed": sorted(name for name, verdict in order.items() if verdict == "different"),
    }


def sound(data: dict) -> bool:
    return not data["kernel"]["rejected"] and not data["order_failed"]


def check(names: list[str], label: str, modules: list[str], text: str) -> dict:
    cache = lean.cache_dir()
    listed, out = cache / f"check-{label}.txt", cache / f"check-{label}.tsv"
    listed.write_text("\n".join(names) + "\n", encoding="utf-8")
    lean.check_rules(repo_root(), modules, listed, out, recipe=text)
    data = summarize_both(out)
    if data.pop("names") != set(names):
        raise RuntimeError("the check did not answer for every name")
    return data


def refused(text: str, message: str) -> bool:
    out = lean.cache_dir() / "h7-bad.tsv"
    out.unlink(missing_ok=True)
    try:
        lean.hash_modules(repo_root(), [SMOKE_MODULE], out, recipe=text)
    except RuntimeError as error:
        return message in str(error) and not out.exists()
    return False


def gates(namespace: str) -> dict:
    """Every gate that needs Mathlib. The renaming gate is in `tests/test_sprint9.py`."""
    root, cache = repo_root(), lean.cache_dir()
    text = recipe("h7")
    bad = [{"case": case, "refused": refused(body, message)} for case, body, message in BAD_RECIPES]

    def collide(table: Table, a: str, b: str, expected: bool) -> dict:
        return {"left": a, "right": b, "expected": expected, "collide": table.hash[table.index[a]] == table.hash[table.index[b]]}

    smoke = cache / "h7-smoke.tsv"
    lean.hash_modules(root, [SMOKE_MODULE], smoke, recipe=text)
    table = load_table(smoke)
    pairs = [collide(table, *pair) for pair in (*MUST_COLLIDE, *ORDER_COLLIDE)]
    for module, sprint, stems in (("Rules", "sprint8", MUST_DIFFER), ("Orders", "sprint9", ORDER_DIFFER)):
        lean.compile_module(root / "tests" / "fixtures" / sprint / f"{module}.lean", module, cache / "lib")
        out = cache / "h7-rules.tsv"
        lean.hash_modules(root, [module], out, recipe=text, extra=(cache / "lib",))
        table = load_table(out)
        pairs += [collide(table, f"Differ.{stem}₁", f"Differ.{stem}₂", False) for stem in stems]

    same = []
    for label, body, recorded in (("empty", "", "mathlib.tsv"), ("H6", recipe("h6"), "h6.tsv")):
        out = cache / "h7-same.tsv"
        lean.hash_modules(root, [namespace], out, recipe=body)
        same.append({"recipe": label, "identical": filecmp.cmp(cache / recorded, out, shallow=False)})
        out.unlink()

    soundness = check(sample_names(load_table(cache / "mathlib.tsv")), "sample", [namespace], text)
    return {
        "recipe": text,
        "same": same,
        "pairs": pairs,
        "bad": bad,
        "soundness": soundness,
        "passed": all(row["identical"] for row in same)
        and all(p["expected"] == p["collide"] for p in pairs)
        and all(row["refused"] for row in bad)
        and sound(soundness),
    }


def score(table: Table, gold: list[GoldEntry], text: str) -> dict:
    """Recall and chance for one recipe, without the gold pairs it names a side of."""
    kept = without_named(gold, named(text))
    scored = score_gold(table, kept)
    chance = chance_baseline(table, scored["pairs"]["non_reorder"], gold)
    row = {"named": named(text), "left_out": len(gold) - len(kept), "chance": chance["rate"]}
    for group in ("non_reorder", "reorder"):
        row[group] = {key: scored[group][key] for key in ("pairs", "recovered", "recall")}
        row[f"{group}_hits"] = recovered(table, scored["pairs"][group])
    return row


def operation_groups(before: dict[str, str], after: dict[str, str]) -> list[list[str]]:
    """Operation classes with one hash after rule O that had two or more before it."""
    groups: dict[str, list[str]] = defaultdict(list)
    for name, digest in after.items():
        groups[digest].append(name)
    merged = [sorted(names) for names in groups.values() if len({before[n] for n in names}) > 1]
    return sorted(merged, key=lambda names: (-len(names), names[0]))


def split_theorems(table: Table, gold: list[GoldEntry], statements: dict[str, str]) -> dict:
    """Unexplained classes of theorems: restatements, and the rest."""
    _, unexplained = split_explained(table, collision_classes(table), gold)
    classes = [rows for rows in unexplained if table.kind[rows[0]] == "theorem"]
    restatement, analogy, pairs = [], [], []
    for rows in classes:
        same: dict[str, list[str]] = defaultdict(list)
        for row in rows:
            same[statements[table.name[row]]].append(table.name[row])
        found = [pair for names in same.values() for pair in combinations(sorted(names), 2)]
        pairs += found
        (restatement if found else analogy).append([table.name[row] for row in rows])
    return {"classes": len(classes), "restatement": restatement, "analogy": analogy, "pairs": sorted(pairs)}


def reported(pairs: list[tuple[str, str]], groups: list[list[str]]) -> int:
    """Pairs that the other tool also puts in one group."""
    member: dict[str, set[int]] = defaultdict(set)
    for number, names in enumerate(groups):
        for name in names:
            member[name].add(number)
    return sum(bool(member[a] & member[b]) for a, b in pairs)


def draw_sheet(analogy: list[list[str]]) -> list[list[str]]:
    classes = sorted(analogy)
    return random.Random(SEED).sample(classes, min(SHEET, len(classes)))


def _pairs_file(path: Path) -> dict[str, str]:
    return dict(line.split("\t", 1) for line in path.read_text(encoding="utf-8").splitlines() if line)


def measure(namespace: str) -> dict:
    root, cache = repo_root(), lean.cache_dir()
    gold = load_gold(cache / "gold.tsv")
    texts = {name: recipe(name) for name in ("h7", "h7-hint")}
    out = {name: cache / f"{name}.tsv" for name in texts}
    steps = []
    for name, text in texts.items():
        step = lean.hash_modules(root, [namespace], out[name], recipe=text, statements=name == "h7")
        steps.append(lean.Step(f"hash, recipe {name}", step.seconds, step.peak_bytes))

    orders = [line.split("\t") for line in Path(f"{out['h7']}.orders").read_text(encoding="utf-8").splitlines()[1:]]
    texts = {"h5": "", "h6": recipe("h6"), **texts}
    paths = {"h5": cache / "mathlib.tsv", "h6": cache / "h6.tsv", **out}
    rows, operations = {}, {}
    for name in ("h5", "h6", "h7-hint", "h7"):
        # One table at a time, and none while the kernel check runs.
        table = load_table(paths[name])
        rows[name] = score(table, gold, texts[name])
        operations[name] = {row[0]: table.hash[table.index[row[0]]] for row in orders}
        del table

    hits = {name: row["non_reorder_hits"] | row["reorder_hits"] for name, row in rows.items()}
    gained, lost = hits["h7"] - hits["h6"], hits["h6"] - hits["h7"]
    result: dict = {"gained": len(gained), "lost": sorted(lost)}
    result["soundness"] = check(sorted({name for pair in gained for name in pair}), "gained", [namespace], texts["h7"])

    names = rows["h7-hint"]["named"]
    added = {pair for pair in rows["h7"]["non_reorder_hits"] - rows["h6"]["non_reorder_hits"] if not set(pair) & set(names)}
    again = added & rows["h7-hint"]["non_reorder_hits"]
    result["hint"] = {
        "added": len(added),
        "again": len(again),
        "share": len(again) / len(added) if added else None,
        "held": bool(added) and len(again) / len(added) >= HINT_SHARE,
    }
    for row in rows.values():
        row.pop("non_reorder_hits")
        row.pop("reorder_hits")
    result["recipes"] = rows
    main = rows["h7"]
    result["held"] = main["non_reorder"]["recall"] >= RECALL and main["chance"] <= CHANCE and sound(result["soundness"])

    result["operations"] = {
        "classes": len(orders),
        "moved": sum(row[1] == "1" for row in orders),
        "groups": operation_groups(operations["h6"], operations["h7"]),
        "recursors": len(Path(f"{out['h7']}.recursors").read_text(encoding="utf-8").splitlines()),
        "over": Path(f"{out['h7']}.over").read_text(encoding="utf-8").splitlines(),
    }
    table = load_table(out["h7"])
    result["report"] = build(table, gold)

    theorems = split_theorems(table, gold, _pairs_file(Path(f"{out['h7']}.statements")))
    del table
    duplicates = cache / "duplicate-theorems.txt"
    steps.append(lean.script(root, "DuplicateTheorems", duplicates))
    groups = [line.split("\t") for line in duplicates.read_text(encoding="utf-8").splitlines() if line]
    result["theorems"] = {
        "classes": theorems["classes"],
        "restatement": len(theorems["restatement"]),
        "analogy": len(theorems["analogy"]),
        "pairs": len(theorems["pairs"]),
        "reported": reported(theorems["pairs"], groups),
        "groups": len(groups),
    }
    sheet = draw_sheet(theorems["analogy"])
    listed, signatures = cache / "sheet.txt", cache / "sheet.tsv"
    shown = [(len(names), names[:SHEET_MEMBERS]) for names in sheet]
    listed.write_text("\n".join(sorted({n for _, names in shown for n in names})) + "\n", encoding="utf-8")
    steps.append(lean.script(root, "Statements", signatures, names=listed))
    signature = _pairs_file(signatures)
    result["sheet"] = [{"size": size, "members": [{"name": n, "signature": signature[n]} for n in names]} for size, names in shown]
    result["steps"] = steps
    result["texts"] = texts
    return result


def restatements() -> list[dict]:
    """Exploratory, after scoring: why each restatement pair has one statement. Hashes nothing."""
    root, cache = repo_root(), lean.cache_dir()
    table = load_table(cache / "h7.tsv")
    pairs = split_theorems(table, load_gold(cache / "gold.tsv"), _pairs_file(cache / "h7.tsv.statements"))["pairs"]
    del table
    groups = [line.split("\t") for line in (cache / "duplicate-theorems.txt").read_text(encoding="utf-8").splitlines() if line]
    listed, out = cache / "restatements.txt", cache / "restatements.tsv"
    listed.write_text("".join(f"{a}\t{b}\n" for a, b in pairs), encoding="utf-8")
    lean.script(root, "Restatements", out, names=listed)
    rows = [line.split("\t") for line in out.read_text(encoding="utf-8").splitlines() if line]
    if [tuple(row[:2]) for row in rows] != pairs:
        raise RuntimeError("the script did not answer for every pair")
    return [
        {"left": a, "right": b, "statements": same, "reason": reason, "signature": text, "reported": reported([(a, b)], groups) == 1}
        for a, b, same, reason, text in rows
    ]


def write(command: str, spec) -> None:
    from consilean.anonhash import render9

    meta = {"mathlib": spec.mathlib, "lean": spec.lean, "revision": spec.revision, "seed": SEED}
    out = repo_root() / "docs" / "generated"
    if command == "gates9":
        result = gates(spec.namespace)
        files = {"sprint9-gates.md": render9.gates(result, meta)}
    elif command == "explore9":
        files = {"sprint9-restatements.md": render9.restatements(restatements(), meta)}
    else:
        result = measure(spec.namespace)
        files = render9.tables(result, meta)
        kept = {key: value for key, value in result.items() if key not in ("report", "steps", "sheet")}
        files["sprint9-control.json"] = json.dumps({"config": meta, **kept}, indent=2) + "\n"
    for name, text in files.items():
        (out / name).write_text(text, encoding="utf-8")
        print(f"wrote docs/generated/{name}")
    if command == "gates9" and not result["passed"]:
        raise SystemExit("a gate failed")
