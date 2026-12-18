"""H9: holes of an older Mathlib that a newer one filled. No model calls.

Definitions are the H9 amendment in `docs/PREREGISTRATION.md`. From the host:
`sh container/sprint11.sh prepare`, then `gates`, then `measure`. Steps on the older library and
steps on the newer one run in containers of their own, since each needs its own Lean.
"""

from __future__ import annotations

import argparse
import filecmp
import json
import os
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict
from pathlib import Path

from consilean.anonhash import lean, sprint10
from consilean.anonhash.score import SEED, GoldEntry, Table, load_gold, load_table
from consilean.anonhash.sprint9 import recipe
from consilean.ingest.corpus import load_spec, repo_root

OLDER_ENV = "CONSILEAN_SPRINT11_OLDER"
LISTED = 0.30
LIFT = 5
KEYS = {"to_additive": "gold.tsv", "to_dual": "gold-dual.tsv"}
NO_PAIR = "no theory pair fits its source"


def older_dir() -> Path:
    return Path(os.environ[OLDER_ENV])


def statement_rows(path: Path) -> dict[str, tuple[str, str, str]]:
    """Name to the other three cells. Both files of a comparison start with a name."""
    rows = {}
    with path.open(encoding="utf-8", newline="\n") as handle:
        handle.readline()
        for line in handle:
            name, *cells = line.rstrip("\n").split("\t")
            rows[name] = tuple(cells)
    return rows


def is_theorem(table: Table, name: str) -> bool:
    row = table.index.get(name)
    return row is not None and table.kind[row] == "theorem" and not table.auxiliary[row]


def later_twins(
    old: Table, new: Table, old_gold: list[GoldEntry], new_gold: list[GoldEntry], given: dict[str, tuple], here: dict[str, tuple]
) -> tuple[list[tuple[str, str]], dict[str, int]]:
    """Twins that the newer key adds and the older library could state. Also counts why the others are out.

    `given` has outcome, statement and detail of every older theorem, read in the newer library. It
    also has those of the holes. They are not theorems of the older library and must not count as such.
    `here` has the statement of every newer theorem and the first constant the older one lacks.
    """
    had = {entry.source for entry in old_gold if entry.source != entry.target}
    stated = {statement for name, (_, statement, _) in given.items() if statement and name in old.index}
    twins, dropped = [], Counter()
    for entry in new_gold:
        s, t = entry.source, entry.target
        if s == t or entry.reorder or not (is_theorem(new, s) and is_theorem(new, t)):
            continue
        if not is_theorem(old, s):
            dropped["the source is new"] += 1
        elif s in had or t in old.index:
            dropped["the twin is older"] += 1
        elif here[t][0] in stated:
            dropped["an older theorem has the statement"] += 1
        elif given[s][1] != here[s][0]:
            dropped["the source changed"] += 1
        elif here[t][1]:
            dropped["the statement needs a newer constant"] += 1
        else:
            twins.append((s, t))
    return sorted(twins), dict(dropped)


def hole_keys(hole: dict[str, str], given: dict[str, tuple]) -> set[str]:
    """The statement of a hole in the newer library, from either way of writing it."""
    names = (hole["name"], hole["name"].replace("Consilean.Statement.", "Consilean.Shown."))
    return {given[name][1] for name in names if name in given and given[name][1]}


def score_twins(twins: list[tuple[str, str]], here: dict[str, tuple], holes: list[dict], given: dict, attempts: dict) -> dict:
    verdict: dict[str, bool] = defaultdict(bool)
    for hole in holes:
        for key in hole_keys(hole, given):
            verdict[key] |= hole["verdict"] == "filled"
    rows, misses = [], Counter()
    for source, target in twins:
        key = here[target][0]
        if key in verdict:
            rows.append({"source": source, "target": target, "found": "filled" if verdict[key] else "open"})
            continue
        step = sprint10.STEPS[sprint10.last_step(attempts[source])] if source in attempts else NO_PAIR
        misses[step] += 1
        rows.append({"source": source, "target": target, "found": step})
    listed = sum(row["found"] in ("filled", "open") for row in rows)
    return {
        "twins": len(twins),
        "listed": listed,
        "filled": sum(row["found"] == "filled" for row in rows),
        "share": listed / len(twins) if twins else 0.0,
        "misses": dict(sorted(misses.items(), key=lambda item: (-item[1], item[0]))),
        "rows": rows,
    }


def pointing(attempts: list[tuple[str, str, str, str, str]], holes: list[dict], linked: set[frozenset[str]], gained: set[str]) -> dict:
    """Whether theorems with a filled hole gain a twin more often than the others that were tried.

    `attempts` has source, from, to, outcome, detail. The detail of a hole is its statement.
    """
    filled = {h["statement"] for h in holes if h["verdict"] == "filled" and frozenset((h["from"], h["to"])) in linked}
    tried, known, flagged = set(), set(), set()
    for source, start, end, outcome, detail in attempts:
        if frozenset((start, end)) not in linked:
            continue
        tried.add(source)
        if outcome == "known":
            known.add(source)
        elif outcome == "hole" and detail in filled:
            flagged.add(source)
    flagged -= known
    others = tried - known - flagged
    result = {
        "tried": len(tried),
        "already_there": len(known),
        "flagged": len(flagged),
        "flagged_gained": len(flagged & gained),
        "others": len(others),
        "others_gained": len(others & gained),
    }
    a = result["flagged_gained"] / len(flagged) if flagged else 0.0
    b = result["others_gained"] / len(others) if others else 0.0
    return {**result, "flagged_share": a, "others_share": b, "ratio": a / b if b else None}


def came_true(holes: list[dict], given: dict, linked: set[frozenset[str]], old: Table) -> dict:
    """Filled holes of the older library that state a theorem of the newer one."""
    counts = {"linked": Counter(), "other": Counter()}
    rows = []
    for group in sprint10.by_statement(holes):
        first = group[0]
        if first["verdict"] != "filled":
            continue
        side = "linked" if any(frozenset((row["from"], row["to"])) in linked for row in group) else "other"
        counts[side]["filled"] += 1
        names = (first["name"], first["name"].replace("Consilean.Statement.", "Consilean.Shown."))
        read = [given[name] for name in names if name in given]
        found = next((detail for outcome, _, detail in read if outcome == "there"), None)
        if found is not None:
            counts[side]["there"] += 1
            counts[side]["there, under a new name"] += found not in old.index
            rows.append({"source": first["source"], "from": first["from"], "to": first["to"], "theorem": found, "new": found not in old.index})
        elif all(outcome == "missing constant" for outcome, _, _ in read):
            counts[side]["cannot be compared"] += 1
    rows.sort(key=lambda row: (not row["new"], row["theorem"]))
    return {"counts": {side: dict(c) for side, c in counts.items()}, "rows": rows}


def interval(k: int, n: int) -> tuple[float, float]:
    """Wilson's 95% interval for a share."""
    if n == 0:
        return 0.0, 1.0
    z, p = 1.959964, k / n
    middle, half = p + z * z / (2 * n), z * ((p * (1 - p) + z * z / (4 * n)) / n) ** 0.5
    return max(0.0, (middle - half) / (1 + z * z / n)), min(1.0, (middle + half) / (1 + z * z / n))


def all_attempts(path: Path) -> list[tuple[str, str, str, str, str]]:
    with path.open(encoding="utf-8", newline="\n") as handle:
        handle.readline()
        return [tuple(line.rstrip("\n").split("\t", 4)) for line in handle]


def save(path: Path, data) -> None:
    path.write_text(json.dumps(data, indent=2, default=asdict) + "\n", encoding="utf-8")


def prepare(namespace: str) -> None:
    """On the older library: its hash table and its two keys, kept if they exist, and its statements."""
    root, cache = repo_root(), lean.cache_dir()
    jobs = [
        lambda: lean.hash_modules(root, [namespace], cache / "h7.tsv", recipe=recipe("h7")),
        lambda: lean.gold_key(root, cache / "gold.tsv"),
        lambda: lean.gold_key(root, cache / "gold-dual.tsv", source="ToDualKey"),
    ]
    if not all((cache / name).is_file() for name in ("h7.tsv", *KEYS.values())):
        with ThreadPoolExecutor(len(jobs)) as pool:
            for job in [pool.submit(job) for job in jobs]:
                print(job.result())
    print(lean.export_statements(root, [namespace], cache / "h7.tsv", cache / "statements.txt"))


def gates_older(namespace: str) -> None:
    """On the older library: the planted theories, and its own statements read back."""
    root, cache = repo_root(), lean.cache_dir()
    planted = sprint10.gates(namespace)
    out = cache / "back"
    lean.compare_versions(
        root, [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv", older=cache / "h7.tsv", files=[cache / "statements.txt"]
    )
    outcomes = Counter(outcome for outcome, _, _ in statement_rows(Path(f"{out}.old")).values())
    save(cache / "gates-older.json", {"planted": planted["rows"], "planted_passed": planted["passed"], "read_back": dict(outcomes)})


def gates_newer(namespace: str) -> None:
    """On the newer library: the finder of this sprint against the recorded Sprint 10 run."""
    root, cache = repo_root(), lean.cache_dir()
    out = cache / "h9-again"
    lean.find_holes(root, [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv")
    same = {end: filecmp.cmp(f"{out}.{end}", cache / f"h8-library.{end}", shallow=False) for end in ("holes", "attempts", "theories", "olean")}
    save(older_dir() / "gates-newer.json", {"same": same})


def gates() -> dict:
    a, b = (json.loads((older_dir() / f"gates-{side}.json").read_text(encoding="utf-8")) for side in ("older", "newer"))
    return {**a, **b, "passed": a["planted_passed"] and set(a["read_back"]) == {"there"} and all(b["same"].values())}


def measure_older(namespace: str) -> None:
    """On the older library: the finder, the second kernel check, and the holes as text."""
    root, cache = repo_root(), lean.cache_dir()
    out = cache / "holes"
    steps = [lean.find_holes(root, [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv")]
    check = sprint10.verify(out, [namespace])
    steps.append(check.pop("step"))
    steps.append(lean.export_holes(root, Path(f"{out}.olean"), cache / "holes.txt"))
    save(cache / "measure-older.json", {"check": check, "steps": steps})


def measure(namespace: str) -> dict:
    """On the newer library: which holes it filled."""
    root, cache, older = repo_root(), lean.cache_dir(), older_dir()
    out = older / "compared"
    files = [older / "statements.txt", older / "holes.txt"]
    step = lean.compare_versions(root, [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv", older=older / "h7.tsv", files=files)
    given, here = statement_rows(Path(f"{out}.old")), statement_rows(Path(f"{out}.new"))
    old, new = load_table(older / "h7.tsv"), load_table(cache / "h7.tsv")
    holes = sprint10.load_holes(older / "holes")
    attempts = all_attempts(older / "holes.attempts")
    by_source: dict[str, list[tuple[str, str]]] = defaultdict(list)
    for source, _, _, outcome, detail in attempts:
        by_source[source].append((outcome, detail))
    linked: set[frozenset[str]] = set()
    parts, dropped, twins = {}, {}, set()
    for title, file in KEYS.items():
        old_gold = load_gold(older / file)
        linked |= sprint10.links(old_gold)
        found, dropped[title] = later_twins(old, new, old_gold, load_gold(cache / file), given, here)
        parts[title] = score_twins(found, here, holes, given, by_source)
        twins |= set(found)
    whole = score_twins(sorted(twins), here, holes, given, by_source)
    point = pointing(attempts, holes, linked, {source for source, _ in twins})
    first = json.loads((older / "measure-older.json").read_text(encoding="utf-8"))
    return {
        "all": whole,
        "parts": parts,
        "dropped": dropped,
        "interval": interval(whole["listed"], whole["twins"]),
        "pointing": point,
        "held_listed": whole["share"] >= LISTED,
        "held_pointing": None if point["ratio"] is None else point["ratio"] >= LIFT,
        "came_true": came_true(holes, given, linked, old),
        "check": first["check"],
        "steps": [*(lean.Step(**s) for s in first["steps"]), step],
    }


def require_older(revision: str) -> None:
    head = lean.mathlib_dir() / ".lake" / "packages" / "mathlib" / ".git" / "HEAD"
    if not head.is_file() or head.read_text(encoding="utf-8").strip() != revision:
        raise SystemExit(f"the older Mathlib is not at {revision}")


def main() -> None:
    from consilean.anonhash import render11

    parser = argparse.ArgumentParser(description=__doc__)
    older_steps = {"prepare": prepare, "gates-older": gates_older, "measure-older": measure_older}
    parser.add_argument("command", choices=(*older_steps, "gates-newer", "gates", "measure"))
    command = parser.parse_args().command
    if not lean.in_container():
        raise SystemExit("run this through container/sprint11.sh")
    older, newer = (load_spec(repo_root() / "corpora" / f"{name}.toml") for name in ("mathlib", "mathlib-sprint7"))
    if command in older_steps:
        require_older(older.revision)
        older_steps[command](older.namespace)
        return
    lean.require_pin(newer)
    if command == "gates-newer":
        gates_newer(newer.namespace)
        return
    meta = {"mathlib": newer.mathlib, "lean": newer.lean, "revision": newer.revision, "seed": SEED, "older": older.mathlib}
    out = repo_root() / "docs" / "generated"
    if command == "gates":
        result = gates()
        files = {"sprint11-gates.md": render11.gates(result, meta)}
    else:
        result = measure(newer.namespace)
        kept = {key: value for key, value in result.items() if key != "steps"}
        files = {"sprint11-foresight.md": render11.foresight(result, meta), "sprint11-came-true.md": render11.came_true(result, meta)}
        files["sprint11-foresight.json"] = json.dumps({"config": meta, **kept}, indent=2) + "\n"
    for name, text in files.items():
        (out / name).write_text(text, encoding="utf-8")
        print(f"wrote docs/generated/{name}")
    if command == "gates" and not result["passed"]:
        raise SystemExit("a gate failed")


if __name__ == "__main__":
    main()
