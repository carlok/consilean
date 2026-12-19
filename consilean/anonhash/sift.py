"""Sifts the links that H11 proposes. Exploratory, and later than the H11 tests. No model calls.

The learner takes a definition for its own dual when it cannot decide. That is often harmless. It is
not when the definition gives a structure, such as the order on the ideals of a ring: a link that
rests on it exchanges `<` and `>` of one fixed order, and theorems do not follow.

The rule: start from both sides of a link and follow the constants of types, constructors and
values. Stop at a constant with an entry in the given key. If the walk meets an instance that the
learner left as it was without finding it equal to its own dual, the link is *doubtful*. Otherwise
it is *clean*. A clean link can still be unwanted.

From the host: `sh container/sprint13.sh sift`.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter, deque
from dataclasses import dataclass
from pathlib import Path

from consilean.anonhash import lean, sprint11, sprint12, sprint13
from consilean.anonhash.score import load_gold
from consilean.ingest.corpus import load_spec, repo_root

# What a person has checked, by key. Written by hand after the fact.
READ = {"to_dual": "The author of the project looked at 20 of them on 19 December 2026, and all looked right. No person has reviewed the rest."}
SETTLED = ("stays", "fixed", "linked")


@dataclass(frozen=True)
class Definition:
    kind: str
    below: tuple[str, ...]


def load_rests(path: Path) -> dict[str, Definition]:
    """What `lean/Rests.lean` wrote."""
    found = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        name, kind, types, values = line.split("\t")
        found[name] = Definition(kind, (*types.split(" "), *values.split(" ")) if types or values else ())
    return found


def assumed(pair: tuple[str, str], rests: dict[str, Definition], outcome: dict[str, str], known: set[str]) -> list[str]:
    """The instances below a link that were taken for their own duals without proof."""
    seen, todo, found = set(pair), deque(pair), []
    while todo:
        name = todo.popleft()
        row = rests.get(name)
        if row is None:
            continue
        if name not in pair and row.kind == "instance" and outcome.get(name, "stays") not in SETTLED:
            found.append(name)
            continue
        for below in row.below:
            if below not in seen and below not in known:
                seen.add(below)
                todo.append(below)
    return sorted(found)


def sift(library: sprint13.Library, learned: Path, key: Path, rests: dict[str, Definition]) -> dict[tuple[str, str], list[str]]:
    """Every learned pair with the instances that make it doubtful."""
    outcome = {name: row["outcome"] for name, row in sprint13.fates(learned).items()}
    known = {name for entry in load_gold(key) for name in (entry.source, entry.target)}
    return {pair: assumed(pair, rests, outcome, known) for pair in sprint13.learned_pairs(library, learned)}


RUNS_OLDER = {"trial 5, September library": ("h11-trial-5", "h11-trial-5.tsv"), "later links, September library": ("h11-links", None)}
RUN_NEWER = ("hidden links, December library", "h11-holes-learned", "h11-holes-key.tsv")


def write_rests(cache: Path, outs: list[Path]) -> None:
    library = sprint13.load_library(cache / "h7.tsv")
    names = sorted({name for out in outs for pair in sprint13.learned_pairs(library, out) for name in pair})
    listed = cache / "sift-names.txt"
    listed.write_text("\n".join(names) + "\n", encoding="utf-8")
    lean.script(repo_root(), "Rests", cache / "sift-rests.tsv", names=listed)


def table() -> dict:
    """Both checks and the sifted lists. Runs nothing in Lean."""
    cache, older = lean.cache_dir(), sprint11.older_dir()
    new, old = sprint13.load_library(cache / "h7.tsv"), sprint13.load_library(older / "h7.tsv")
    new_rests, old_rests = load_rests(cache / "sift-rests.tsv"), load_rests(older / "sift-rests.tsv")
    gold = sprint12.KEYS[sprint13.KEY]
    truth = sprint13.linked_pairs(new, load_gold(cache / gold))
    old_truth = sprint13.linked_pairs(old, load_gold(older / gold))
    checks = []
    for label, (name, key) in RUNS_OLDER.items():
        pairs = sift(old, older / name, older / (key or gold), old_rests)
        right = truth if key is None else old_truth
        checks.append({"run": label, "right": [pair for pair in pairs if pair in right], "doubtful": [[*pair, why] for pair, why in pairs.items() if why and pair in right]})
    label, name, key = RUN_NEWER
    pairs = sift(new, cache / name, cache / key, new_rests)
    checks.append({"run": label, "right": [pair for pair in pairs if pair in truth], "doubtful": [[*pair, why] for pair, why in pairs.items() if why and pair in truth]})
    lists = {}
    for what, file in sprint12.KEYS.items():
        out = cache / f"h11-library-links-{what}"
        orders = sprint13.learned_pairs(new, out)
        module = dict(zip(new.table.name, new.table.module, strict=True))
        lists[what] = [{"pair": list(pair), "order": " ".join(map(str, orders[pair])), "module": module[pair[0]], "why": why} for pair, why in sorted(sift(new, out, cache / file, new_rests).items())]
    return {"checks": checks, "lists": lists}


def render(data: dict, meta: dict) -> dict[str, str]:
    head = lambda title: [  # noqa: E731
        f"# {title}", "", "Generated by `sh container/sprint13.sh sift`.", "",
        f"Mathlib `{meta['mathlib']}` at `{meta['revision']}`. The older library is `{meta['older']}`.", "",
        "Exploratory: the rule was written after the H11 tests and changes none of their results. It is stated in `consilean/anonhash/sift.py`.", "",
    ]
    main = head("Sprint 13 links, sifted")
    main += [
        "A link is *doubtful* when it rests on an instance, such as a fixed order, that the learner took for its own dual without proof. "
        "The others are *clean*. Clean does not mean wanted: Mathlib may leave a link out on purpose.", "",
        "| key | proposed | clean | doubtful |", "|---|---:|---:|---:|",
        *(f"| `{key}` | {len(rows)} | {sum(not r['why'] for r in rows)} | {sum(bool(r['why']) for r in rows)} |" for key, rows in data["lists"].items()), "",
        "## False alarms", "", "Links that the learner found and Mathlib records. The rule should call none of them doubtful.", "",
        "| run | links that Mathlib records | called doubtful |", "|---|---:|---:|",
        *(f"| {c['run']} | {len(c['right'])} | {len(c['doubtful'])} |" for c in data["checks"]), "",
    ]
    alarms = [(c["run"], *row) for c in data["checks"] for row in c["doubtful"]]
    if alarms:
        main += ["| run | definition | dual | rests on |", "|---|---|---|---|", *(f"| {run} | `{a}` | `{b}` | {', '.join(f'`{w}`' for w in why)} |" for run, a, b, why in alarms), ""]
    files = {}
    for key, rows in data["lists"].items():
        short = key.removeprefix("to_")
        reasons = Counter(name for r in rows for name in r["why"])
        if reasons:
            main += [f"## What the doubtful `{key}` links rest on", "", "| instance | links |", "|---|---:|", *(f"| `{n}` | {k} |" for n, k in sorted(reasons.items(), key=lambda x: (-x[1], x[0]))), ""]
        clean = [r for r in rows if not r["why"]]
        listed = head(f"Clean links that Mathlib does not record, {key}")
        listed += [f"{len(clean)} pairs, by the module of the first name. {READ.get(key, 'No person has reviewed them.')}", ""]
        for module in sorted({r["module"] for r in clean}):
            listed += [f"## `{module}`", "", "| definition | proposed dual | order |", "|---|---|---|", *(f"| `{r['pair'][0]}` | `{r['pair'][1]}` | {r['order']} |" for r in clean if r["module"] == module), ""]
        files[f"sprint13-clean-{short}.md"] = listed
        doubtful = head(f"Doubtful links, {key}")
        doubtful += ["| definition | proposed dual | rests on |", "|---|---|---|", *(f"| `{r['pair'][0]}` | `{r['pair'][1]}` | {', '.join(f'`{w}`' for w in r['why'])} |" for r in rows if r["why"]), ""]
        files[f"sprint13-doubtful-{short}.md"] = doubtful
    files["sprint13-sift.md"] = main
    return {name: "\n".join(lines).rstrip() + "\n" for name, lines in files.items()}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("rests-older", "rests", "table"))
    command = parser.parse_args().command
    if not lean.in_container():
        raise SystemExit("run this through container/sprint13.sh")
    cache = lean.cache_dir()
    older, spec = (load_spec(repo_root() / "corpora" / f"{name}.toml") for name in ("mathlib", "mathlib-sprint7"))
    if command == "rests-older":
        sprint11.require_older(older.revision)
        write_rests(cache, [cache / name for name, _ in RUNS_OLDER.values()])
        return
    lean.require_pin(spec)
    if command == "rests":
        write_rests(cache, [cache / RUN_NEWER[1], *(cache / f"h11-library-links-{key}" for key in sprint12.KEYS)])
        return
    data = table()
    for name, text in render(data, {"mathlib": spec.mathlib, "revision": spec.revision, "older": older.mathlib}).items():
        (repo_root() / "docs" / "generated" / name).write_text(text, encoding="utf-8")
    print(json.dumps({"lists": {k: [len(r), sum(not x["why"] for x in r)] for k, r in data["lists"].items()}, "checks": [[c["run"], len(c["right"]), len(c["doubtful"])] for c in data["checks"]]}))


if __name__ == "__main__":
    main()
