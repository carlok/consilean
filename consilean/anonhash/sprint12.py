"""H10: holes by Mathlib's own dictionary. No model calls.

Definitions are the H10 amendments in `docs/PREREGISTRATION.md`. From the host:
`sh container/sprint12.sh gates`, then `trial` as often as needed,
then `hidden` and `later`, then `library`.
"""

from __future__ import annotations

import argparse
import filecmp
import json
import random
from collections import Counter
from pathlib import Path

from consilean.anonhash import lean, sprint10, sprint11
from consilean.anonhash.score import SEED, load_gold, load_table
from consilean.anonhash.sprint9 import recipe
from consilean.ingest.corpus import load_spec, repo_root

KEYS = {"to_additive": "gold.tsv", "to_dual": "gold-dual.tsv"}
# For each key, the least share found, and the least share filled of those.
THRESHOLDS = {"to_additive": (0.80, 0.80), "to_dual": (0.70, 0.70)}
LATER = 0.50
UNCHANGED = "the older key changes nothing in its source"
TRIAL = 200
TRIAL_SEED = 1
SWAPPED = "Swapped"
EXPECTED = {"Swapped.topLost": "filled", "Swapped.topChain": "filled", "Swapped.topTrap": "open", "Swapped.topTrapped": "open"}
MIXED = {f"Swapped.{name}": "filled" for name in ("numbersMixed", "topWrapped", "topPointed")}
HIDE = ("Swapped.bottomLate",)
EXPECTED_HIDDEN = {"Swapped.topLate": "filled"}


def key_path(key: str) -> Path:
    return lean.cache_dir() / KEYS[key]


def extras_path(key: str) -> Path:
    """What the key file leaves out. Both files are written by one run, from the library itself."""
    base = lean.cache_dir() / "key-extras"
    if not Path(f"{base}.{key}").is_file():
        raise SystemExit("run `extras` first")
    return Path(f"{base}.{key}")


def without_theorems(key: Path, kinds: dict[str, str], out: Path) -> int:
    """Copies a key without the entries whose source is a theorem. Returns how many were dropped."""
    lines = key.read_text(encoding="utf-8").splitlines()
    kept = [line for line in lines[1:] if kinds.get(line.split("\t", 1)[0]) != "theorem"]
    out.write_text("\n".join([lines[0], *kept]) + "\n", encoding="utf-8")
    return len(lines) - 1 - len(kept)


def same_files(a: Path, b: Path, ends: tuple[str, ...] = ("holes", "attempts", "theories", "olean")) -> dict[str, bool]:
    return {end: filecmp.cmp(f"{a}.{end}", f"{b}.{end}", shallow=False) for end in ends}


def planted() -> dict:
    work = lean.cache_dir() / "sprint12"
    fixtures = repo_root() / "tests" / "fixtures" / "sprint12"
    source, key = (fixtures / "Swapped.lean").read_text(encoding="utf-8"), fixtures / "key.tsv"
    plain = sprint10.planted(source, SWAPPED, work, key=key)
    hidden = sprint10.planted(source, SWAPPED, work, HIDE, key=key)
    rows = []
    for run, out, expected in (("nothing hidden", plain, EXPECTED | MIXED), ("twin hidden", hidden, EXPECTED_HIDDEN)):
        found = {h["source"]: h["verdict"] for h in sprint10.load_holes(out)}
        # With a twin hidden, the finder does not try the other holes.
        names = expected if run == "twin hidden" else {**dict.fromkeys(found, "not listed"), **expected}
        rows += [{"run": run, "source": n, "expected": e, "found": found.get(n, "not listed")} for n, e in names.items() for e in [expected.get(n, e)]]
    table = load_table(work / f"{SWAPPED}.tsv")
    bare = work / "key-bare.tsv"
    dropped = without_theorems(key, dict(zip(table.name, table.kind, strict=True)), bare)
    again = work / "again"
    lean.find_holes(repo_root(), [SWAPPED], again, recipe=recipe("h7"), table=work / f"{SWAPPED}.tsv", key=bare, extra=(work / "lib",))
    checks = [{"run": r, **sprint10.verify(o, [SWAPPED], (work / "lib",))} for r, o in (("nothing hidden", plain), ("twin hidden", hidden))]
    same = same_files(plain, again)
    return {
        "rows": rows, "checks": checks, "dropped": dropped, "same": same,
        "passed": all(r["expected"] == r["found"] for r in rows) and all(c["passed"] for c in checks) and all(same.values()),
    }


def pairs_of(key: str) -> tuple[list[tuple[str, str]], list[tuple[str, str]], int]:
    """The pairs that are scored, the pairs for trials, and the size of the population."""
    cache = lean.cache_dir()
    everything = sprint10.theorem_pairs(load_table(cache / "h7.tsv"), load_gold(key_path(key)))
    scored = sprint10.draw(everything)
    # A pair and its mirror image share both theorems, so neither side may be in the real draw.
    used = {name for pair in scored for name in pair}
    rest = [pair for pair in everything if not used & set(pair)]
    trial = sorted(random.Random(TRIAL_SEED).sample(rest, min(TRIAL, len(rest))))
    return scored, trial, len(everything)


def hidden_twins(namespace: str, key: str, pairs: list[tuple[str, str]], out: Path, given: tuple[Path, Path] | None = None) -> dict:
    """Hides the targets and looks for them. `given` is a key and its extras to use in place of Mathlib's own."""
    root, cache = repo_root(), lean.cache_dir()
    entries, extras = given or (key_path(key), extras_path(key))
    listed = Path(f"{out}-hide.txt")
    listed.write_text("\n".join(sorted({target for _, target in pairs})) + "\n", encoding="utf-8")
    step = lean.find_holes(root, [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv", hide=listed, key=entries, extras=extras)
    hidden = {row["name"]: row["statement"] for row in sprint10.rows_of(Path(f"{out}.hidden"))}
    attempts = sprint10.read_attempts(Path(f"{out}.attempts"), {source for source, _ in pairs})
    result = sprint10.score_hidden(pairs, hidden, sprint10.load_holes(out), attempts)
    found = set(map(tuple, result.pop("found_pairs")))
    result["missed"] = [
        [source, target, *(attempts.get(source) or [("hidden or unchanged", "")])[0]] for source, target in pairs if (source, target) not in found
    ]
    for name in ("held_found", "held_filled"):
        result.pop(name)
    return {**result, "hidden": len(hidden), "step": step}


def trial(namespace: str, key: str) -> None:
    """Looks for faults on pairs that are not scored. Prints what went wrong and records the shares."""
    cache = lean.cache_dir()
    _, pairs, _ = pairs_of(key)
    out = cache / f"h10-trial-{key}"
    result = hidden_twins(namespace, key, pairs, out)
    result["step"] = str(result["step"])
    (cache / f"h10-trial-{key}.json").write_text(json.dumps(result, indent=1) + "\n", encoding="utf-8")
    with (cache / "h10-trials.jsonl").open("a", encoding="utf-8") as log:
        log.write(json.dumps({"key": key, **{k: result[k] for k in ("pairs", "found", "filled", "reasons", "misses")}}) + "\n")
    print(json.dumps({k: result[k] for k in ("pairs", "found", "filled", "reasons", "misses", "step")}, indent=1))
    print(Counter(row[2] for row in result["missed"]))


def gate_swapped(namespace: str) -> None:
    """The planted theories, and the trial pairs of both keys without the theorem entries."""
    result = planted()
    for check in result["checks"]:
        check["step"] = None
    cache = lean.cache_dir()
    table = load_table(cache / "h7.tsv")
    kinds = dict(zip(table.name, table.kind, strict=True))
    del table
    result["bare"] = {}
    for key in KEYS:
        _, pairs, _ = pairs_of(key)
        trial_out, bare, again = cache / f"h10-trial-{key}", cache / f"h10-bare-{key}.tsv", cache / f"h10-trial-{key}-bare"
        hidden_twins(namespace, key, pairs, trial_out)
        dropped = without_theorems(key_path(key), kinds, bare)
        lean.find_holes(
            repo_root(), [namespace], again, recipe=recipe("h7"), table=cache / "h7.tsv", hide=Path(f"{trial_out}-hide.txt"), key=bare, extras=extras_path(key)
        )
        result["bare"][key] = {"dropped": dropped, "same": same_files(trial_out, again)}
    result["passed"] = result["passed"] and all(all(part["same"].values()) for part in result["bare"].values())
    sprint11.save(cache / "h10-gate-swapped.json", result)


def gate_learned(namespace: str) -> None:
    """Without a key, the finder against the recorded Sprint 10 run."""
    cache = lean.cache_dir()
    out = cache / "h10-again"
    lean.find_holes(repo_root(), [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv")
    sprint11.save(cache / "h10-gate-learned.json", {"learned": same_files(out, cache / "h8-library")})


def gates() -> dict:
    cache = lean.cache_dir()
    a, b = (json.loads((cache / f"h10-gate-{name}.json").read_text(encoding="utf-8")) for name in ("swapped", "learned"))
    trials = [json.loads(line) for line in (cache / "h10-trials.jsonl").read_text(encoding="utf-8").splitlines()]
    return {**a, **b, "trials": trials, "passed": a["passed"] and all(b["learned"].values())}


def measure_key(namespace: str, key: str) -> None:
    """Test 1 for one key. It runs once."""
    cache = lean.cache_dir()
    done = cache / f"h10-hidden-{key}.json"
    if done.exists():
        raise SystemExit(f"{done.name} is there: this test is scored once")
    scored, _, population = pairs_of(key)
    out = cache / f"h10-hidden-{key}"
    result = hidden_twins(namespace, key, scored, out)
    check = sprint10.verify(out, [namespace])
    steps = [lean.Step(f"find holes, `{key}`, twins hidden", result["step"].seconds, result["step"].peak_bytes), check.pop("step")]
    sprint11.save(done, {**result, "population": population, "check": check, "step": None, "steps": steps})


def later_older(namespace: str, key: str) -> None:
    """Test 2 on the older library, for one key: the finder, the second kernel check, the holes as text."""
    root, cache = repo_root(), lean.cache_dir()
    out = cache / f"h10-{key}"
    steps = [lean.find_holes(root, [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv", key=key_path(key), extras=extras_path(key))]
    check = sprint10.verify(out, [namespace])
    steps += [check.pop("step"), lean.export_holes(root, Path(f"{out}.olean"), cache / f"h10-{key}.txt")]
    sprint11.save(cache / f"h10-{key}.json", {"check": check, "steps": steps})


def later_newer(namespace: str) -> None:
    """Test 2 on the newer library: which later twins the older holes state."""
    root, cache, older = repo_root(), lean.cache_dir(), sprint11.older_dir()
    old, new = load_table(older / "h7.tsv"), load_table(cache / "h7.tsv")
    parts, dropped, checks, steps = {}, {}, {}, []
    for key, file in KEYS.items():
        out = older / f"h10-compared-{key}"
        files = [older / "statements.txt", older / f"h10-{key}.txt"]
        step = lean.compare_versions(root, [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv", older=older / "h7.tsv", files=files)
        given, here = sprint11.statement_rows(Path(f"{out}.old")), sprint11.statement_rows(Path(f"{out}.new"))
        twins, dropped[key] = sprint11.later_twins(old, new, load_gold(older / file), load_gold(cache / file), given, here)
        attempts = sprint10.read_attempts(older / f"h10-{key}.attempts", {source for source, _ in twins})
        parts[key] = sprint11.score_twins(twins, here, sprint10.load_holes(older / f"h10-{key}"), given, attempts)
        first = json.loads((older / f"h10-{key}.json").read_text(encoding="utf-8"))
        checks[key] = first["check"]
        steps += [*(lean.Step(**s) for s in first["steps"]), step]
    sprint11.save(cache / "h10-later.json", {"parts": parts, "dropped": dropped, "checks": checks, "steps": steps})


def why_missed(rows: list[dict], attempts: dict[str, list[tuple[str, str]]], had: set[str], has: set[str]) -> list[dict]:
    """For every later twin that was not listed, what stopped it, and whether the newer key has an entry for that."""
    out = []
    for row in rows:
        if row["found"] in ("filled", "open"):
            continue
        outcome, detail = attempts.get(row["source"], [("unchanged", "")])[0]
        constant = detail if outcome == "no entry" else ""
        out.append({**row, "outcome": outcome, "detail": detail, "later_entry": bool(constant) and constant not in had and constant in has})
    return out


def explain() -> dict[str, list[dict]]:
    """Made after the second test, from its recorded files."""
    cache, older = lean.cache_dir(), sprint11.older_dir()
    later = json.loads((cache / "h10-later.json").read_text(encoding="utf-8"))
    result = {}
    for key, part in later["parts"].items():
        attempts = sprint10.read_attempts(older / f"h10-{key}.attempts", {row["source"] for row in part["rows"]})
        had, has = ({entry.source for entry in load_gold(folder / KEYS[key])} for folder in (older, cache))
        result[key] = why_missed(part["rows"], attempts, had, has)
    return result


def measure() -> dict:
    """Puts the recorded results of both tests together. Runs nothing."""
    cache = lean.cache_dir()
    hidden = {key: json.loads((cache / f"h10-hidden-{key}.json").read_text(encoding="utf-8")) for key in KEYS}
    later = json.loads((cache / "h10-later.json").read_text(encoding="utf-8"))
    for key, data in hidden.items():
        found, filled = THRESHOLDS[key]
        data["held"] = {"found": data["found_share"] >= found, "filled": data["filled_share"] >= filled}
    for part in later["parts"].values():
        # Sprint 11 learned its dictionaries from theory pairs. Here this means something else.
        part["rows"] = [{**row, "found": UNCHANGED if row["found"] == sprint11.NO_PAIR else row["found"]} for row in part["rows"]]
    twins, listed = (sum(part[name] for part in later["parts"].values()) for name in ("twins", "listed"))
    later |= {"twins": twins, "listed": listed, "share": listed / twins if twins else 0.0}
    later["held"] = later["share"] >= LATER
    held = [value for data in hidden.values() for value in data["held"].values()] + [later["held"]]
    return {"hidden": hidden, "later": later, "held": all(held)}


def library_key(namespace: str, key: str) -> None:
    """The holes of the whole library under one key, and what `exact?` says of some."""
    root, cache = repo_root(), lean.cache_dir()
    out = cache / f"h10-library-{key}"
    steps = [lean.find_holes(root, [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv", key=key_path(key), extras=extras_path(key))]
    check = sprint10.verify(out, [namespace])
    steps.append(check.pop("step"))
    sprint11.save(cache / f"h10-library-{key}.json", {"check": check, "steps": steps})


def library_exact(key: str) -> None:
    """`exact?` on some filled holes of the recorded library run, and the review sheet."""
    cache = lean.cache_dir()
    out = cache / f"h10-library-{key}"
    tried = sprint10.filled_in_order(sprint10.load_holes(out))[: sprint10.TRIED]
    answers, steps = sprint10.ask_exact(out, tried, f"h10-{key}")
    sheet, step = sprint10.review_rows(tried, answers, f"h10-{key}")
    counts = dict(Counter(answers[row["name"]]["answer"] for row in tried).most_common())
    sprint11.save(cache / f"h10-exact-{key}.json", {"tried": len(tried), "answers": counts, "sheet": sheet, "steps": [*steps, step]})


def by_module(sources: list[str], module: dict[str, str]) -> list[tuple[str, list[str]]]:
    """Sources of filled holes under the module each is in. Modules with the most come first."""
    found: dict[str, list[str]] = {}
    for source in sorted(sources):
        found.setdefault(module[source], []).append(source)
    return sorted(found.items(), key=lambda item: (-len(item[1]), item[0]))


def library() -> dict[str, dict]:
    """Puts the recorded library runs together. Runs nothing."""
    cache = lean.cache_dir()
    table = load_table(cache / "h7.tsv")
    module = dict(zip(table.name, table.module, strict=True))
    result = {}
    for key in KEYS:
        out = cache / f"h10-library-{key}"
        groups = [rows[0] for rows in sprint10.by_statement(sprint10.load_holes(out))]
        filled = [row for row in groups if row["verdict"] == "filled"]
        still = [row for row in groups if row["verdict"] != "filled"]
        blockers = Counter((row["reason"], row["constant"]) for row in still)
        run, exact = (json.loads((cache / f"h10-{part}-{key}.json").read_text(encoding="utf-8")) for part in ("library", "exact"))
        result[key] = {
            "statements": len(groups),
            "filled": len(filled),
            "open": len(still),
            "attempts": sprint10.count_attempts(Path(f"{out}.attempts")),
            "reasons": dict(Counter(row["reason"] for row in still).most_common()),
            "blockers": [[*pair, n] for pair, n in sorted(blockers.items(), key=lambda item: (-item[1], item[0]))[:20]],
            "modules": by_module([row["source"] for row in filled], module),
            "check": run["check"],
            "exact": {name: exact[name] for name in ("tried", "answers")},
            "sheet": exact["sheet"],
            "steps": [*run["steps"], *exact["steps"]],
        }
    return result


def main() -> None:
    from consilean.anonhash import render12

    on_newer = {"gate-swapped": gate_swapped, "gate-learned": gate_learned, "later-newer": later_newer}
    with_key = {"trial": trial, "measure-key": measure_key, "library-key": library_key}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("extras", "extras-older", "planted", *on_newer, *with_key, "library-exact", "later-older", "gates", "measure", "explain", "library"))
    parser.add_argument("key", nargs="?", choices=tuple(KEYS))
    options = parser.parse_args()
    if not lean.in_container():
        raise SystemExit("run this through container/sprint12.sh")
    older, spec = (load_spec(repo_root() / "corpora" / f"{name}.toml") for name in ("mathlib", "mathlib-sprint7"))
    if options.command in ("later-older", "extras-older"):
        sprint11.require_older(older.revision)
        if options.command == "extras-older":
            print(lean.script(repo_root(), "KeyExtras", lean.cache_dir() / "key-extras"))
            return
        later_older(older.namespace, options.key)
        return
    lean.require_pin(spec)
    if options.command == "extras":
        print(lean.script(repo_root(), "KeyExtras", lean.cache_dir() / "key-extras"))
        return
    if options.command in on_newer:
        on_newer[options.command](spec.namespace)
        return
    if options.command in with_key:
        with_key[options.command](spec.namespace, options.key)
        return
    if options.command == "library-exact":
        library_exact(options.key)
        return
    if options.command == "planted":
        result = planted()
        print(json.dumps(result, indent=1, default=str))
        if not result["passed"]:
            raise SystemExit("a gate failed")
        return
    meta = {"mathlib": spec.mathlib, "lean": spec.lean, "revision": spec.revision, "seed": SEED, "older": older.mathlib}
    if options.command == "gates":
        result = gates()
        files = {"sprint12-gates.md": render12.gates(result, meta)}
    elif options.command == "explain":
        files = {"sprint12-later-missed.md": render12.missed(explain(), meta)}
    elif options.command == "library":
        files = render12.library(library(), meta)
    else:
        result = measure()
        files = {"sprint12-tests.md": render12.tests(result, meta), "sprint12-tests.json": json.dumps({"config": meta, **result}, indent=1) + "\n"}
    for name, text in files.items():
        (repo_root() / "docs" / "generated" / name).write_text(text, encoding="utf-8")
        print(f"wrote docs/generated/{name}")
    if options.command == "gates" and not result["passed"]:
        raise SystemExit("a gate failed")


if __name__ == "__main__":
    main()
