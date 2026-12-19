"""H8: holes between theories. Gates first, then the hidden twins once, then the whole library. No model calls.

Definitions are the H8 amendments in `docs/PREREGISTRATION.md`. From the host:
`sh container/sprint7.sh gates10`, then `measure10`, then `holes10`.
"""

from __future__ import annotations

import json
import random
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from consilean.anonhash import lean
from consilean.anonhash.score import SEED, GoldEntry, Table, load_gold, load_table, score_gold
from consilean.anonhash.sprint9 import recipe
from consilean.ingest.corpus import repo_root

HIDDEN = 1000
FOUND = 0.50
FILLED = 0.80
TRIED = 1000
SHEET = 100
SEARCHERS = 4
HOLE_COLUMNS = ["statement", "source", "from", "to", "name", "verdict", "reason", "constant"]
PLANTED = "Planted"
# The fixture: what a run must say about each hole it may list.
EXPECTED = {"Planted.alphaLost": "filled", "Planted.alphaChain": "filled", "Planted.alphaFixed": "open"}
HIDE = ("Planted.betaLate", "Planted.betaEcho")
EXPECTED_HIDDEN = {"Planted.alphaLate": "filled", "Planted.alphaEcho": "rests on the hidden theorem"}
# The steps a source can reach, the last one first.
STEPS = {
    "hole": "its translation is another statement the library does not have",
    "known": "its translation is another theorem of the library",
    "not a statement": "the kernel refused its translation",
    "unchanged": "its translation is the source itself",
    "no entry": "a constant has no entry",
}


def rows_of(path: Path) -> list[dict[str, str]]:
    lines = path.read_text(encoding="utf-8").splitlines()
    head = lines[0].split("\t")
    rows = [line.split("\t") for line in lines[1:]]
    for row in rows:
        if len(row) != len(head):
            raise ValueError(f"{path} has a row with {len(row)} cells: {row}")
    return [dict(zip(head, row, strict=True)) for row in rows]


def load_holes(out: Path) -> list[dict[str, str]]:
    rows = rows_of(Path(f"{out}.holes"))
    if rows and list(rows[0]) != HOLE_COLUMNS:
        raise ValueError(f"{out}.holes has columns {list(rows[0])}")
    return rows


def by_statement(holes: list[dict]) -> list[list[dict]]:
    """Holes with one statement count once. The first filled one, if any, speaks for the group."""
    groups: dict[str, list[dict]] = defaultdict(list)
    for hole in holes:
        groups[hole["statement"]].append(hole)
    return [sorted(rows, key=lambda row: row["verdict"] != "filled") for rows in groups.values()]


def verify(out: Path, modules: list[str], extra: tuple[Path, ...] = ()) -> dict:
    """A fresh process gives every proof to the kernel and compares axioms with the source."""
    report = Path(f"{out}.verified")
    step = lean.verify_holes(repo_root(), modules, out, report, extra=extra)
    rows = rows_of(report)
    filled = {hole["reason"] for hole in load_holes(out) if hole["verdict"] == "filled"}
    bad = [row for row in rows if row["verdict"] != "accepted" or (row["name"] in filled and row["extra"])]
    if not filled <= {row["name"] for row in rows}:
        raise RuntimeError("a filled hole has no proof in the file")
    return {
        "declarations": len(rows),
        "filled": len(filled),
        "refused": [row["name"] for row in rows if row["verdict"] != "accepted"],
        "more_axioms": [row["name"] for row in rows if row["name"] in filled and row["extra"]],
        "sorry": sum("sorryAx" in row["axioms"].split() for row in rows),
        "passed": not bad,
        "step": step,
    }


def verdicts(out: Path, prefix: str) -> dict[str, str]:
    """For every hole of the fixture, whether it is filled, or why not when the reason matters."""
    found = {}
    for hole in load_holes(out):
        if hole["from"].startswith(prefix):
            reason = hole["reason"]
            found[hole["source"]] = reason if reason in ("rests on the hidden theorem", "not tried") else hole["verdict"]
    return found


def planted(source: str, module: str, work: Path, hide: tuple[str, ...] = (), key: Path | None = None) -> Path:
    """Compile, hash and search one fixture. Returns the prefix of the result files."""
    root = repo_root()
    path = work / "src" / f"{module}.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(source, encoding="utf-8")
    library = work / "lib"
    lean.compile_module(path, module, library)
    table = work / f"{module}.tsv"
    if not hide:
        lean.hash_modules(root, [module], table, recipe=recipe("h7"), extra=(library,))
    out = work / (f"{module}-hidden" if hide else module)
    listed = None
    if hide:
        listed = work / f"{module}-hidden.txt"
        listed.write_text("\n".join(hide) + "\n", encoding="utf-8")
    lean.find_holes(root, [module], out, recipe=recipe("h7"), table=table, hide=listed, key=key, extra=(library,))
    return out


def gates(_namespace: str) -> dict:
    """The renaming gate is in `tests/test_sprint10.py`."""
    work = lean.cache_dir() / "sprint10"
    source = (repo_root() / "tests" / "fixtures" / "sprint10" / "Planted.lean").read_text(encoding="utf-8")
    plain = planted(source, PLANTED, work)
    hidden = planted(source, PLANTED, work, HIDE)
    rows = [
        {"run": "nothing hidden", "source": name, "expected": EXPECTED.get(name, "not listed"), "found": found}
        for name, found in verdicts(plain, f"{PLANTED}.").items()
    ]
    listed = {row["source"] for row in rows}
    rows += [{"run": "nothing hidden", "source": n, "expected": e, "found": "not listed"} for n, e in EXPECTED.items() if n not in listed]
    seen = verdicts(hidden, f"{PLANTED}.")
    rows += [{"run": "twin hidden", "source": n, "expected": e, "found": seen.get(n, "not listed")} for n, e in EXPECTED_HIDDEN.items()]
    checks = [{"run": name, **verify(out, [PLANTED], (work / "lib",))} for name, out in (("nothing hidden", plain), ("twin hidden", hidden))]
    return {
        "rows": rows,
        "checks": checks,
        "passed": all(row["expected"] == row["found"] for row in rows) and all(check["passed"] for check in checks),
    }


def theorem_pairs(table: Table, gold: list[GoldEntry]) -> list[tuple[str, str]]:
    """Non-reorder gold pairs of the H5 denominator whose sides are both theorems, by name."""
    pairs = score_gold(table, gold)["pairs"]["non_reorder"]
    kept = [(a, b) for a, b in pairs if table.kind[a] == table.kind[b] == "theorem"]
    return sorted((table.name[a], table.name[b]) for a, b in kept)


def draw(pairs: list[tuple[str, str]], count: int = HIDDEN) -> list[tuple[str, str]]:
    return sorted(random.Random(SEED).sample(pairs, min(count, len(pairs))))


def last_step(attempts: list[tuple[str, str]]) -> str:
    """The furthest step any attempt on a source reached."""
    reached = {outcome for outcome, _ in attempts}
    return next(step for step in STEPS if step in reached)


def score_hidden(pairs: list[tuple[str, str]], hidden: dict[str, str], holes: list[dict], attempts: dict[str, list[tuple[str, str]]]) -> dict:
    """`hidden` gives the statement of every hidden theorem, `attempts` the outcome and detail per source."""
    groups = {rows[0]["statement"]: rows for rows in by_statement(holes)}
    found, filled, reasons, misses, blockers = [], [], Counter(), Counter(), Counter()
    for source, target in pairs:
        rows = groups.get(hidden[target])
        if rows is not None:
            found.append((source, target))
            if rows[0]["verdict"] == "filled":
                filled.append((source, target))
            else:
                reasons[rows[0]["reason"]] += 1
            continue
        if source in hidden:
            misses["its source is hidden too"] += 1
        elif source not in attempts:
            misses["no theory pair fits its source"] += 1
        else:
            step = last_step(attempts[source])
            misses[STEPS[step]] += 1
            if step == "no entry":
                blockers.update({detail for outcome, detail in attempts[source] if outcome == "no entry"})
    share = len(found) / len(pairs) if pairs else 0.0
    proved = len(filled) / len(found) if found else 0.0
    return {
        "pairs": len(pairs),
        "found": len(found),
        "found_share": share,
        "filled": len(filled),
        "filled_share": proved,
        "held_found": share >= FOUND,
        "held_filled": proved >= FILLED,
        "reasons": dict(sorted(reasons.items(), key=lambda item: (-item[1], item[0]))),
        "misses": dict(sorted(misses.items(), key=lambda item: (-item[1], item[0]))),
        "blockers": sorted(blockers.items(), key=lambda item: (-item[1], item[0]))[:20],
        "found_pairs": found,
    }


def read_attempts(path: Path, wanted: set[str]) -> dict[str, list[tuple[str, str]]]:
    found: dict[str, list[tuple[str, str]]] = defaultdict(list)
    with path.open(encoding="utf-8", newline="\n") as handle:
        handle.readline()
        for line in handle:
            source, _, _, outcome, detail = line.rstrip("\n").split("\t", 4)
            if source in wanted:
                found[source].append((outcome, detail))
    return dict(found)


def count_attempts(path: Path) -> dict[str, int]:
    with path.open(encoding="utf-8", newline="\n") as handle:
        handle.readline()
        return dict(Counter(line.split("\t", 4)[3] for line in handle).most_common())


def measure(namespace: str) -> dict:
    root, cache = repo_root(), lean.cache_dir()
    table = load_table(cache / "h7.tsv")
    everything = theorem_pairs(table, load_gold(cache / "gold.tsv"))
    pairs = draw(everything)
    recovered = {(a, b) for a, b in pairs if table.hash[table.index[a]] == table.hash[table.index[b]]}
    del table
    listed, out = cache / "h8-hide.txt", cache / "h8-hidden"
    listed.write_text("\n".join(sorted({target for _, target in pairs})) + "\n", encoding="utf-8")
    step = lean.find_holes(root, [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv", hide=listed)
    hidden = {row["name"]: row["statement"] for row in rows_of(Path(f"{out}.hidden"))}
    attempts = read_attempts(Path(f"{out}.attempts"), {source for source, _ in pairs})
    result = score_hidden(pairs, hidden, load_holes(out), attempts)
    found = result.pop("found_pairs")
    result["population"] = len(everything)
    result["hidden"] = len(hidden)
    result["recovered"] = {
        "pairs": len(recovered),
        "found": sum(pair in recovered for pair in found),
        "other_pairs": len(pairs) - len(recovered),
        "other_found": sum(pair not in recovered for pair in found),
    }
    check = verify(out, [namespace])
    result["steps"] = [lean.Step("find holes, twins hidden", step.seconds, step.peak_bytes), check.pop("step")]
    result["check"] = check
    result["held"] = result["held_found"] and result["held_filled"] and check["passed"]
    return result


def links(entries: list[GoldEntry]) -> set[frozenset[str]]:
    return {frozenset((entry.source, entry.target)) for entry in entries if entry.source != entry.target}


def summarize_library(holes: list[dict], theories: list[dict], linked: set[frozenset[str]]) -> dict:
    """Counts over statements. A statement is linked when a gold key links one of its theory pairs."""
    groups = by_statement(holes)
    counts = {side: Counter() for side in ("linked", "other")}
    pairs: dict[tuple[str, str], Counter] = defaultdict(Counter)
    for rows in groups:
        side = "linked" if any(frozenset((row["from"], row["to"])) in linked for row in rows) else "other"
        counts[side][rows[0]["verdict"]] += 1
        for row in rows:
            pairs[row["from"], row["to"]][row["verdict"]] += 1
    listed = [
        {
            "from": t["from"],
            "to": t["to"],
            "linked": frozenset((t["from"], t["to"])) in linked,
            "read": int(t["pairs"]),
            "sources": int(t["sources"]),
            "filled": pairs[t["from"], t["to"]]["filled"],
            "open": pairs[t["from"], t["to"]]["open"],
        }
        for t in theories
    ]
    listed.sort(key=lambda row: (-row["filled"], -row["open"], row["from"], row["to"]))
    reasons = Counter(rows[0]["reason"] for rows in groups if rows[0]["verdict"] == "open")
    blockers = Counter((rows[0]["reason"], rows[0]["constant"]) for rows in groups if rows[0]["verdict"] == "open")
    return {
        "statements": len(groups),
        "counts": {side: {"filled": c["filled"], "open": c["open"]} for side, c in counts.items()},
        "theories": listed,
        "reasons": dict(reasons.most_common()),
        "blockers": [[*key, n] for key, n in sorted(blockers.items(), key=lambda item: (-item[1], item[0]))[:30]],
        "open": [rows[0] for rows in sorted(groups, key=lambda rows: (rows[0]["source"], rows[0]["from"], rows[0]["to"])) if rows[0]["verdict"] == "open"],
    }


def filled_in_order(holes: list[dict]) -> list[dict]:
    """The filled statements in the order in which `exact?` and the review sheet take them."""
    first = [rows[0] for rows in by_statement(holes) if rows[0]["verdict"] == "filled"]
    first.sort(key=lambda row: (row["source"], row["from"], row["to"]))
    random.Random(SEED).shuffle(first)
    return first


def ask_exact(out: Path, tried: list[dict], prefix: str) -> tuple[dict[str, dict[str, str]], list[lean.Step]]:
    """The answer of `exact?` for each filled hole, by the name of its statement."""
    root, cache = repo_root(), lean.cache_dir()

    def search(part: int) -> tuple[lean.Step, Path]:
        names, answers = cache / f"{prefix}-exact-{part}.txt", cache / f"{prefix}-exact-{part}.tsv"
        names.write_text("".join(f"{row['name']}\n" for row in tried[part::SEARCHERS]), encoding="utf-8")
        env = {"CONSILEAN_PROOFS": f"{out}.olean"}
        return lean.script(root, "ExactHoles", answers, names=names, label=f"exact-{part}", env=env), answers

    with ThreadPoolExecutor(SEARCHERS) as pool:
        found = list(pool.map(search, range(SEARCHERS)))
    answers = {row["name"]: row for _, path in found for row in rows_of(path)}
    if set(answers) != {row["name"] for row in tried}:
        raise RuntimeError("`exact?` did not answer for every hole")
    return answers, [step for step, _ in found]


def review_rows(tried: list[dict], answers: dict[str, dict[str, str]], prefix: str) -> tuple[list[dict], lean.Step]:
    """The first filled holes that `exact?` did not close, with the theorem each comes from."""
    cache = lean.cache_dir()
    sheet = [row for row in tried if answers[row["name"]]["answer"] != "closed"][:SHEET]
    listed, signatures = cache / f"{prefix}-sheet.txt", cache / f"{prefix}-sheet.tsv"
    listed.write_text("\n".join(sorted({row["source"] for row in sheet})) + "\n", encoding="utf-8")
    step = lean.script(repo_root(), "Statements", signatures, names=listed)
    signature = dict(line.split("\t", 1) for line in signatures.read_text(encoding="utf-8").splitlines() if line)
    rows = [
        {**{k: row[k] for k in ("source", "from", "to")}, "signature": signature[row["source"]], "statement": answers[row["name"]]["statement"]}
        for row in sheet
    ]
    return rows, step


def library(namespace: str) -> dict:
    root, cache = repo_root(), lean.cache_dir()
    out = cache / "h8-library"
    steps = [lean.find_holes(root, [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv")]
    check = verify(out, [namespace])
    steps.append(check.pop("step"))
    holes = load_holes(out)
    linked = links(load_gold(cache / "gold.tsv")) | links(load_gold(cache / "gold-dual.tsv"))
    result = summarize_library(holes, rows_of(Path(f"{out}.theories")), linked)
    result["attempts"] = count_attempts(Path(f"{out}.attempts"))
    result["check"] = check

    tried = filled_in_order(holes)[:TRIED]

    answers, found = ask_exact(out, tried, "h8")
    steps += found
    result["exact"] = {
        "filled": sum(c["filled"] for c in result["counts"].values()),
        "tried": len(tried),
        "answers": dict(Counter(answers[row["name"]]["answer"] for row in tried).most_common()),
    }
    result["sheet"], step = review_rows(tried, answers, "h8")
    steps.append(step)
    result["steps"] = steps
    return result


def split_answers(holes: list[dict], answers: dict[str, str], linked: set[frozenset[str]]) -> dict[str, dict[str, int]]:
    """The answers of `exact?` for linked and other statements. A statement is linked as in `summarize_library`."""
    counts = {"linked": Counter(), "other": Counter()}
    for rows in by_statement(holes):
        if rows[0]["verdict"] == "filled":
            side = "linked" if any(frozenset((row["from"], row["to"])) in linked for row in rows) else "other"
            counts[side][answers.get(rows[0]["name"], "not tried")] += 1
    return {side: dict(count) for side, count in counts.items()}


def explore() -> dict[str, dict[str, int]]:
    """Made after the library run, from its recorded files."""
    cache = lean.cache_dir()
    linked = links(load_gold(cache / "gold.tsv")) | links(load_gold(cache / "gold-dual.tsv"))
    answers = {row["name"]: row["answer"] for part in range(SEARCHERS) for row in rows_of(cache / f"h8-exact-{part}.tsv")}
    return split_answers(load_holes(cache / "h8-library"), answers, linked)


def write(command: str, spec) -> None:
    from consilean.anonhash import render10

    meta = {"mathlib": spec.mathlib, "lean": spec.lean, "revision": spec.revision, "seed": SEED}
    out = repo_root() / "docs" / "generated"
    if command == "gates10":
        result = gates(spec.namespace)
        files = {"sprint10-gates.md": render10.gates(result, meta)}
    elif command == "measure10":
        result = measure(spec.namespace)
        files = {"sprint10-hidden.md": render10.hidden(result, meta)}
        kept = {key: value for key, value in result.items() if key != "steps"}
        files["sprint10-hidden.json"] = json.dumps({"config": meta, **kept}, indent=2) + "\n"
    elif command == "explore10":
        result = explore()
        files = {"sprint10-exact.md": render10.exact(result, meta)}
    else:
        result = library(spec.namespace)
        files = render10.library(result, meta)
        kept = {key: value for key, value in result.items() if key not in ("steps", "sheet", "open", "theories")}
        files["sprint10-library.json"] = json.dumps({"config": meta, **kept}, indent=2) + "\n"
    for name, text in files.items():
        (out / name).write_text(text, encoding="utf-8")
        print(f"wrote docs/generated/{name}")
    if command == "gates10" and not result["passed"]:
        raise SystemExit("a gate failed")
