"""H12: Mathlib's own `to_dual` on the links of Sprint 13. No model calls.

Definitions are the H12 amendment in `docs/PREREGISTRATION.md`. From the host:
`sh container/sprint14.sh gates`, then `search` and `score`, once each, then `tables`.
"""

from __future__ import annotations

import argparse
import json
import random
import re
import shutil
from collections import Counter, deque
from pathlib import Path

from consilean.anonhash import lean, sift, sprint10, sprint11, sprint12, sprint13
from consilean.anonhash.score import load_gold
from consilean.anonhash.sprint9 import recipe
from consilean.ingest.corpus import load_spec, repo_root

KEY = sprint13.KEY
DEVELOPMENT = ("Mathlib.Combinatorics.Quiver.Covering", "Mathlib.CategoryTheory.Endofunctor.Algebra")
ACCEPTED, REGENERATED = 0.80, 0.50
SEED, RANDOM = 0, 340
SUPPORT, CLEAN, MORE_SUPPORT, DOUBTFUL, THEOREMS = range(5)  # Stages of work.
MODULE = "Dualized"  # The planted cases.

Pair = tuple[str, str]
Task = tuple[int, str, str, str, str]


# The links


def cycles(order: tuple[int, ...]) -> str:
    """An order of arguments as `to_dual` reads it."""
    left, found = {k: v for k, v in enumerate(order, 1) if v != k}, []
    while left:
        start = k = min(left)
        cycle = []
        while k in left:
            cycle.append(k)
            k = left.pop(k)
        if k != start:
            raise ValueError(f"{order} is no permutation")
        found.append(" ".join(map(str, cycle)))
    return ", ".join(found)


def rests_on(pairs: list[Pair], rests: dict[str, sift.Definition], known: set[str]) -> set[str]:
    """Everything below some links, down to names that have an entry."""
    seen = {name for pair in pairs for name in pair}
    todo = deque(seen)
    while todo:
        row = rests.get(todo.popleft())
        for below in row.below if row else ():
            if below not in seen and below not in known:
                seen.add(below)
                todo.append(below)
    return seen


def populations() -> dict:
    """The clean and the doubtful links, the links left out, and what each group is helped by."""
    cache = lean.cache_dir()
    library, learned = sprint13.load_library(cache / "h7.tsv"), cache / f"h11-library-links-{KEY}"
    module = dict(zip(library.table.name, library.table.module, strict=True))
    rests = sift.load_rests(cache / "sift-rests.tsv")
    key = sprint12.key_path(KEY)
    orders = sprint13.learned_pairs(library, learned)
    why = sift.sift(library, learned, key, rests)
    groups: dict[str, list[Pair]] = {"clean": [], "doubtful": [], "development": [], "outside": []}
    for pair in sorted(orders):
        if module[pair[0]] in DEVELOPMENT:
            group = "development"
        elif not all(module[name].startswith("Mathlib.") for name in pair):
            group = "outside"
        else:
            group = "doubtful" if why[pair] else "clean"
        groups[group].append(pair)
    known = {name for entry in load_gold(key) for name in (entry.source, entry.target)}
    moved = {e.source: e.reorder for e in load_gold(Path(f"{learned}.links")) if e.source == e.target}
    support = {group: {name: moved[name] for name in sorted(rests_on(groups[group], rests, known) & set(moved))} for group in ("clean", "doubtful")}
    return {"library": library, "orders": orders, "groups": groups, "support": support}


def link_tasks(found: dict, group: str, stage: int, skip: set[str] = frozenset()) -> list[Task]:
    """The support of a group in the stage before its links."""
    helped = [(stage - 1, "self", name, name, order) for name, order in found["support"][group].items() if name not in skip]
    return helped + [(stage, "link", a, b, cycles(found["orders"][a, b])) for a, b in found["groups"][group]]


# The theorems


def chosen_entries(library: sprint13.Library, learned: Path, owners: set[str], out: Path) -> None:
    """Copies the learned entries of some definitions, and of what is made from them."""
    for end, column in (("links", 0), ("levels", 1)):
        lines = Path(f"{learned}.{end}").read_text(encoding="utf-8").splitlines()
        kept = [line for line in lines[1:] if (name := line.split("\t")[column]) in owners or (library.is_made(name) and sprint13.belongs(name, owners))]
        Path(f"{out}.{end}").write_text("\n".join([lines[0], *kept]) + "\n", encoding="utf-8")


def search(namespace: str) -> None:
    """The finder with the clean links and nothing else that was learned."""
    root, cache, found = repo_root(), lean.cache_dir(), populations()
    owners = {name for pair in found["groups"]["clean"] for name in pair} | set(found["support"]["clean"])
    some, full = cache / "h12-links", cache / "h12-full"
    chosen_entries(found["library"], cache / f"h11-library-links-{KEY}", owners, some)
    sprint13.complete(sprint12.key_path(KEY), sprint12.extras_path(KEY), some, full)
    step = lean.find_holes(root, [namespace], cache / "h12-holes", recipe=recipe("h7"), table=cache / "h7.tsv", key=Path(f"{full}.tsv"), extras=Path(f"{full}.extras"))
    sprint11.save(cache / "h12-search.json", {"steps": [step]})


def attempts(out: Path) -> dict[str, tuple[str, str]]:
    """What the finder said about each theorem: the outcome, and the theorem it reached."""
    return {row["source"]: (row["outcome"], row["detail"]) for row in sprint10.rows_of(Path(f"{out}.attempts"))}


def theorem_tasks(now: dict[str, tuple[str, str]], before: list[dict[str, tuple[str, str]]], module: dict[str, str], known: set[str]) -> list[Task]:
    """Pairs and holes that `now` reaches and no run of `before` does."""

    def fresh(name: str, outcome: str) -> bool:
        return module.get(name, "").startswith("Mathlib.") and name not in known and all(run.get(name, ("", ""))[0] != outcome for run in before)

    pairs: dict[Pair, str] = {}
    for name, (outcome, other) in sorted(now.items()):
        if outcome == "known" and other != name and fresh(name, "known") and module.get(other, "").startswith("Mathlib.") and other not in known:
            pairs.setdefault(tuple(sorted((name, other))), name)
    taken = {name for pair in pairs for name in pair}
    tasks = [(THEOREMS, "pair", first, next(n for n in pair if n != first), "") for pair, first in sorted(pairs.items())]
    return tasks + [(THEOREMS, "hole", name, "", "") for name, (outcome, _) in sorted(now.items()) if outcome == "hole" and name not in taken and fresh(name, "hole")]


# Random links


def drawn(classes: list[tuple[str, int, int]], seed: int) -> list[Pair]:
    """Every definition in a random order with a random partner whose type is its translated type. No name twice."""
    order = sorted(classes)
    by_type: dict[int, list[str]] = {}
    for name, own, _ in order:
        by_type.setdefault(own, []).append(name)
    rng = random.Random(seed)
    rng.shuffle(order)
    used: set[str] = set()
    pairs = []
    for name, _, turned in order:
        others = [n for n in by_type.get(turned, ()) if n != name and n not in used] if name not in used else []
        if others:
            other = rng.choice(others)
            used |= {name, other}
            pairs.append((name, other))
    return pairs


def random_tasks(found: dict) -> list[Task]:
    cache, library = lean.cache_dir(), found["library"]
    module = dict(zip(library.table.name, library.table.module, strict=True))
    known = {name for entry in load_gold(sprint12.key_path(KEY)) for name in (entry.source, entry.target)} | {name for pair in found["orders"] for name in pair}
    names = [n for n, row in library.table.index.items() if library.table.kind[row] == "definition" and library.is_definition(n) and module[n].startswith("Mathlib.") and n not in known]
    listed, out = cache / "h12-types.txt", cache / "h12-types.tsv"
    listed.write_text("\n".join(sorted(names)) + "\n", encoding="utf-8")
    lean.script(repo_root(), "TypeTwins", out, names=listed)
    rows = [line.split("\t") for line in out.read_text(encoding="utf-8").splitlines()]
    # More than are needed, since some will turn out to have equal values.
    return [(CLEAN, "random", a, b, "") for a, b in drawn([(n, int(a), int(b)) for n, a, b in rows], SEED)[: 3 * RANDOM]]


# Running the attribute


def use_links(tasks: list[Task] | Path, out: Path, *, alone: bool = False, extra: tuple[Path, ...] = (), imports: tuple[str, ...] = ()) -> lean.Step:
    """Runs `lean/UseLinks.lean`, with more modules imported if asked."""
    if not isinstance(tasks, Path):
        path = Path(f"{out}.tasks")
        path.write_text("".join("\t".join(map(str, task)) + "\n" for task in tasks), encoding="utf-8")
        tasks = path
    script = Path(f"{out}.lean")
    head = "".join(f"import {name}\n" for name in imports)
    script.write_text(head + (repo_root() / "lean" / "UseLinks.lean").read_text(encoding="utf-8"), encoding="utf-8")
    env = {"LEAN_PATH": lean.lean_path(*extra), "CONSILEAN_TASKS": str(tasks), "CONSILEAN_OUT": str(out)} | ({"CONSILEAN_ALONE": "1"} if alone else {})
    return lean.run(f"use-{out.name}", ["lean", str(script)], env=env)


def outcomes(out: Path) -> list[dict[str, str]]:
    return sprint10.rows_of(out)


def accepted(row: dict[str, str]) -> bool:
    """Mathlib's dictionary sends the source to the target with the learned order."""
    return row["found"] == row["target"] and sprint13.order_of(row["found_order"]) == sprint13.order_of(row["order"])


REASONS = (
    ("time", r"maximum number of heartbeats|deterministic\) timeout|maximum recursion"),
    ("universe levels", r"universe levels, but|inferred universe parameters"),
    ("other type", r"validation failed"),
    ("value does not translate", r"translated value is not type correct"),
    ("statement does not translate", r"translated type is not type correct"),
    ("kernel", r"failed to add declaration|\(kernel\)"),
)


def reason(row: dict[str, str]) -> str:
    """Why an item failed, in a few words."""
    if row["command"] == "done":
        if row["kind"] != "pair" and row["found"] == row["target"]:
            return "another order of arguments"
        return "another statement" if row["kind"] == "pair" else "another entry"
    detail = row["detail"].split("|| link:")[0]
    return next((name for name, pattern in REASONS if re.search(pattern, detail)), "other")


def accept_table(rows: list[dict[str, str]], stage: int) -> dict:
    rows = [row for row in rows if row["kind"] == "link" and int(row["stage"]) == stage]
    good = [row for row in rows if accepted(row)]
    return {
        "links": len(rows), "accepted": len(good), "by_structure": sum(row["before"] == row["target"] for row in good),
        "refused": [{"source": r["source"], "target": r["target"], "reason": reason(r), "detail": r["detail"]} for r in rows if not accepted(r)],
    }


def use_table(rows: list[dict[str, str]], wanted: set[Pair] | None = None) -> dict:
    rows = [row for row in rows if row["kind"] == "pair" and (wanted is None or (row["source"], row["target"]) in wanted)]
    good = [row for row in rows if row["same"] == "same"]
    return {
        "pairs": len(rows), "regenerated": [[r["source"], r["target"]] for r in good],
        "failed": [{"source": r["source"], "target": r["target"], "reason": reason(r), "detail": r["detail"]} for r in rows if r["same"] != "same"],
    }


def share(part: int, whole: int) -> float | None:
    return round(part / whole, 4) if whole else None


# Gates


PLANTED_LINKS = {"High": True, "Tall": True, "Broad": False}
PLANTED_USES = {"high_le": "same", "high_unique": "same", "high_trans": "other", "tall_le": ""}
PLANTED_ALONE = {**PLANTED_USES, "high_unique": ""}


def gates(namespace: str) -> dict:
    root, work = repo_root(), lean.cache_dir() / "sprint14"
    shutil.rmtree(work, ignore_errors=True)
    work.mkdir(parents=True)
    fixture = root / "tests" / "fixtures" / "sprint14"
    lean.compile_module(fixture / f"{MODULE}.lean", MODULE, work)
    found = populations()
    development = [(CLEAN, "link", a, b, cycles(found["orders"][a, b])) for a, b in found["groups"]["development"]]
    development.append((THEOREMS, "pair", "Prefunctor.costar_apply", "Prefunctor.star_apply", ""))
    runs = {}
    for name, tasks, options in (
        ("planted", fixture / "tasks.tsv", {"imports": (MODULE,), "extra": (work,)}), ("alone", fixture / "tasks.tsv", {"alone": True, "imports": (MODULE,), "extra": (work,)}),
        ("development", development, {}),
    ):
        for again in ("", "-again"):
            use_links(tasks, work / (name + again), **options)
        runs[name] = outcomes(work / name)
    rows = []
    for name, uses in (("planted", PLANTED_USES), ("alone", PLANTED_ALONE)):
        row = {r["source"].removeprefix(f"{MODULE}."): r for r in runs[name]}
        rows += [{"run": name, "case": case, "expected": str(good), "found": str(accepted(row[case]))} for case, good in PLANTED_LINKS.items()]
        rows += [{"run": name, "case": case, "expected": same or "fails", "found": row[case]["same"] or "fails"} for case, same in uses.items()]
        rows.append({"run": name, "case": "high_top", "expected": "made", "found": "made" if row["high_top"]["made"] else "fails"})
    same = {name: (work / name).read_bytes() == (work / f"{name}-again").read_bytes() for name in runs}
    checks = {"planted": sprint10.verify(work / "planted", [namespace, MODULE], (work,)), "development": sprint10.verify(work / "development", [namespace])}
    for check in checks.values():
        check.pop("step")
    passed = all(r["expected"] == r["found"] for r in rows) and all(same.values()) and all(c["passed"] for c in checks.values())
    links = accept_table(runs["development"], CLEAN)
    return {"rows": rows, "same": same, "checks": checks, "development": {**links, "use": use_table(runs["development"])}, "passed": passed}


# The score


RUNS = ("main", "alone", "none", "doubtful", "random")


def score(namespace: str) -> None:
    """Both tests and the controls, once."""
    cache, found = lean.cache_dir(), populations()
    if not json.loads((cache / "h12-gates.json").read_text(encoding="utf-8"))["passed"]:
        raise SystemExit("the gates have not passed")
    sprint13.once(cache / "h12-score.json")
    module = dict(zip(found["library"].table.name, found["library"].table.module, strict=True))
    known = {entry.source for entry in load_gold(sprint12.key_path(KEY))}
    before, now, every = (attempts(cache / name) for name in (f"h10-library-{KEY}", "h12-holes", f"h11-library-holes-{KEY}"))
    clean, theorems = link_tasks(found, "clean", CLEAN), theorem_tasks(now, [before], module, known)
    taken = {name for task in theorems for name in task[2:4] if name}
    rest = [t for t in theorem_tasks(every, [before, now], module, known) if not taken & {t[2], t[3]}]
    doubtful = link_tasks(found, "doubtful", DOUBTFUL, set(found["support"]["clean"]))
    runs = {
        "main": lambda out: use_links([*clean, *theorems], out),
        "alone": lambda out: use_links([*clean, *theorems], out, alone=True),
        "none": lambda out: use_links(theorems, out),
        "doubtful": lambda out: use_links([*clean, *doubtful, *theorems, *rest], out),
        "random": lambda out: use_links(random_tasks(found), out),
    }
    # A run writes its file when it ends. One that has ended is not repeated.
    steps = [run(cache / f"h12-{name}") for name, run in runs.items() if not (cache / f"h12-{name}").is_file()]
    checks = {}
    for name in ("main", "none", "doubtful"):
        check = sprint10.verify(cache / f"h12-{name}", [namespace])
        steps.append(check.pop("step"))
        checks[name] = check
    sprint11.save(cache / "h12-score.json", {"checks": checks, "rest": [[t[2], t[3]] for t in rest if t[1] == "pair"], "steps": steps})


def random_table(rows: list[dict[str, str]]) -> dict:
    """The first pairs whose values the kernel does not find equal."""
    wrong = [row for row in rows if row["same"] != "equal"]
    used = wrong[:RANDOM]
    last = rows.index(used[-1]) if used else -1
    good = [row for row in used if row["found"] == row["target"]]
    return {
        "links": len(used), "accepted": len(good), "values": dict(Counter(row["same"] for row in used)), "equal": sum(row["same"] == "equal" for row in rows[: last + 1]),
        "refused": dict(Counter(reason(row) for row in used if row["found"] != row["target"])),
    }


def measure() -> dict:
    cache, found = lean.cache_dir(), populations()
    rows = {name: outcomes(cache / f"h12-{name}") for name in RUNS}
    recorded = json.loads((cache / "h12-score.json").read_text(encoding="utf-8"))
    rest = {tuple(pair) for pair in recorded["rest"]}
    accept = {"clean": accept_table(rows["main"], CLEAN), "doubtful": accept_table(rows["doubtful"], DOUBTFUL), "random": random_table(rows["random"])}
    use = {"main": use_table(rows["main"]), "alone": use_table(rows["alone"]), "none": use_table(rows["none"]), "doubtful": use_table(rows["doubtful"], rest)}
    holes = [row for row in rows["main"] if row["kind"] == "hole"]
    return {
        "accept": accept, "use": use, "groups": {name: len(pairs) for name, pairs in found["groups"].items()},
        "support": [{"source": r["source"], "order": r["order"], "command": r["command"], "detail": r["detail"]} for r in rows["main"] if r["kind"] == "self"],
        "holes": {"tried": len(holes), "made": [r["source"] for r in holes if r["made"]], "failed": dict(Counter(reason(r) for r in holes if not r["made"]))},
        "shares": {
            "A": share(accept["clean"]["accepted"], accept["clean"]["links"]), "B": share(len(use["main"]["regenerated"]), use["main"]["pairs"]),
            "doubtful A": share(accept["doubtful"]["accepted"], accept["doubtful"]["links"]), "doubtful B": share(len(use["doubtful"]["regenerated"]), use["doubtful"]["pairs"]),
            "random A": share(accept["random"]["accepted"], accept["random"]["links"]), "none B": share(len(use["none"]["regenerated"]), use["none"]["pairs"]),
            "alone B": share(len(use["alone"]["regenerated"]), use["alone"]["pairs"]),
        },
        "checks": recorded["checks"], "steps": [*json.loads((cache / "h12-search.json").read_text(encoding="utf-8"))["steps"], *recorded["steps"]],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("gates", "search", "score", "tables"))
    command = parser.parse_args().command
    if not lean.in_container():
        raise SystemExit("run this through container/sprint14.sh")
    cache, spec = lean.cache_dir(), load_spec(repo_root() / "corpora" / "mathlib-sprint7.toml")
    lean.require_pin(spec)
    if command == "gates":
        result = gates(spec.namespace)
        sprint11.save(cache / "h12-gates.json", result)
        print(json.dumps({"passed": result["passed"], "same": result["same"], "wrong": [r for r in result["rows"] if r["expected"] != r["found"]], "checks": result["checks"], "development": result["development"]}))
        raise SystemExit(0 if result["passed"] else 1)
    if command in ("search", "score"):
        {"search": search, "score": score}[command](spec.namespace)
        return
    from consilean.anonhash import render14

    meta = {"mathlib": spec.mathlib, "lean": spec.lean, "revision": spec.revision}
    files = {"sprint14-gates.md": render14.gates(json.loads((cache / "h12-gates.json").read_text(encoding="utf-8")), meta)}
    if (cache / "h12-score.json").is_file():
        result = measure()
        files |= render14.tests(result, meta) | {"sprint14-tests.json": json.dumps(result, indent=1, default=vars) + "\n"}
        print(json.dumps(result["shares"]))
    for name, text in files.items():
        (repo_root() / "docs" / "generated" / name).write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
