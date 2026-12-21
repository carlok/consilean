"""H14 and H15: theorems as evidence, and links inside Mathlib's own files. No model calls.

Definitions are the amendments of 20 December 2026 in `docs/PREREGISTRATION.md`.
The commands are in `container/sprint15.sh`.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
from collections import Counter, defaultdict
from dataclasses import asdict
from functools import cache as memo
from pathlib import Path

from consilean.anonhash import evidence, explore14, inplace, lean, sprint11, sprint13, sprint14
from consilean.anonhash.inplace import IN, OUT, REPLACE, Change, Files, Place, Written
from consilean.ingest.corpus import load_spec, repo_root

TAGS, THEOREMS = 0.90, 0.60
USUAL = {"propext", "Quot.sound", "Classical.choice"}
PLANTED = "Mathlib.ConsileanPlanted"
DEVELOPMENT_PAIR = ("Prefunctor.costar_apply", "Prefunctor.star_apply")


def pinned() -> Path:
    """The library as it was. `lean.mathlib_dir()` is the copy that is changed."""
    return Path(os.environ["CONSILEAN_SPRINT15_PINNED"])


def path_of(module: str) -> str:
    return module.replace(".", "/") + ".lean"


@memo
def sources(root: Path) -> dict[str, str]:
    files = (root / "Mathlib").rglob("*.lean")
    return {".".join(path.relative_to(root).with_suffix("").parts): path.read_text(encoding="utf-8") for path in files}


# What Lean knows about the source


def table(name: str, root: Path, out: Path, names: set[str] = frozenset(), imports: tuple[str, ...] = ()) -> None:
    """Runs one of the scripts in `lean/` on a copy of the library, with more modules imported if asked."""
    listed, script = Path(f"{out}.names"), Path(f"{out}.lean")
    listed.write_text("".join(f"{n}\n" for n in sorted(names)), encoding="utf-8")
    head = "".join(f"import {module}\n" for module in imports)
    script.write_text(head + (repo_root() / "lean" / f"{name}.lean").read_text(encoding="utf-8"), encoding="utf-8")
    path = lean.lean_path().replace(str(lean.mathlib_dir()), str(root))
    lean.run(out.name, ["lean", str(script)], env={"LEAN_PATH": path, "CONSILEAN_NAMES": str(listed), "CONSILEAN_OUT": str(out)})


def read_places(path: Path) -> dict[str, Place]:
    found = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        name, module, a, b, c, d, private = line.split("\t")
        found[name] = Place(module, int(a), int(b), int(c), int(d), bool(private))
    return found


def read_uses(path: Path, places: dict[str, Place]) -> dict[str, set[str]]:
    """What each declaration with a place uses. Auxiliary constants count for the declaration they belong to."""
    found: dict[str, set[str]] = defaultdict(set)
    for line in path.read_text(encoding="utf-8").splitlines():
        name, *uses = line.split("\t")
        while name not in places and "." in name:
            name = name.rsplit(".", 1)[0]
        found[name] |= {part for use in uses for part in use.split()}
    return found


class Source:
    """The source before any change, and what is known about it."""

    def __init__(self, texts: dict[str, str], places: dict[str, Place]) -> None:
        self.texts, self.places, self.files = texts, places, Files(texts)
        self.names: dict[str, list[str]] = defaultdict(list)
        for name, place in places.items():
            self.names[place.module].append(name)
        self.around = memo(lambda module: inplace.blocks([places[name] for name in self.names[module]]))
        self.hand = memo(lambda module: explore14.declared(texts[module]))

    def write(self, module: str, changes: dict[int, Change]) -> Written:
        here = {n: c for n, c in changes.items() if c.module == module and c.state != OUT}
        return inplace.write(self.texts[module], here, self.places, self.around(module), bool(here) and not self.files.sees(module, inplace.TO_DUAL))

    def declared(self, module: str, uses: dict[str, set[str]]) -> list[tuple[int, int, set[str]]]:
        return [(p.line, p.end_line, uses.get(name, set())) for name in self.names[module] for p in (self.places[name],)]

    def is_hand(self, name: str) -> bool:
        return explore14.size(name, self.hand(self.places[name].module)) is not None

    def is_plain(self, name: str) -> bool:
        place = self.places[name]
        found = inplace.plain_theorem(inplace.cut(self.texts[place.module].split("\n"), place))
        return found is not None and (name == found[1].removeprefix("_root_.") or name.endswith("." + found[1]))


# The plan


def tag_changes(found: dict, group: str, source: Source, skip: set[str] = frozenset(), wide: bool = False) -> tuple[list[Change], Counter]:
    """The links of a group as tags, and why some are left out."""
    out: list[Change] = []
    why: Counter = Counter()
    for first, second in found["groups"][group]:
        if first not in source.places or second not in source.places:
            why["no place in the source"] += 1
        elif (last := inplace.later(first, second, source.places, source.files)) is None:
            why["neither file imports the other"] += 1
        elif not wide and not source.files.in_reach(source.places[last].module):
            why["too many dependent files"] += 1
        else:
            out.append(Change("tag", first, second, sprint14.cycles(found["orders"][first, second]), source.places[last].module))
    for name, order in found["support"].get(group, {}).items():
        if name not in skip:
            if name in source.places and (wide or source.files.in_reach(source.places[name].module)):
                out.append(Change("self", name, name, order, source.places[name].module))
            else:
                why["supporting entry out of reach"] += 1
    return out, why


def theorem_changes(rows: list[dict[str, str]], source: Source, taken: set[str] = frozenset(), wide: bool = False) -> tuple[list[Change], Counter]:
    """Replacements and the links of the other theorem pairs, and why a regenerated pair is not replaced."""
    out: list[Change] = []
    why: Counter = Counter()
    used = set(taken)
    for row in rows:
        pair = (row["source"], row["target"])
        if not all(name in source.places for name in pair) or (last := inplace.later(*pair, source.places, source.files)) is None:
            why["no place, or neither file imports the other"] += row["same"] == "same"
            continue
        first, home = next(name for name in pair if name != last), source.places[last].module
        if not wide and not source.files.in_reach(home):
            why["too many dependent files"] += row["same"] == "same"
            continue
        reason = None
        if row["same"] != "same":
            reason = ""
        elif not all(map(source.is_hand, pair)):
            reason = "not both by hand"
        elif source.places[first].module != home:
            reason = "in two files"
        elif any(source.places[name].private for name in pair) or used & set(pair) or not source.is_plain(last):
            reason = "private, in an earlier pair, or not a plain theorem"
        if reason is None:
            used |= set(pair)
            out.append(Change("theorem", first, last, "", home, REPLACE))
            continue
        if reason:
            why[reason] += 1
        if row["found"] == row["target"]:
            out.append(Change("link", *pair, "", home))
    return out, why


# Building


def lake(target: list[str], log: Path) -> bool:
    """`lake build` in the copy. True if everything was built."""
    env = {**os.environ, "LEAN_NUM_THREADS": lean.threads()}
    with log.open("w", encoding="utf-8") as handle:
        code = subprocess.run(["lake", "build", *target], cwd=lean.mathlib_dir(), stdout=handle, stderr=subprocess.STDOUT, check=False, env=env).returncode
    return code == 0


def settle(source: Source, changes: dict[int, Change], uses: dict[str, set[str]], target: list[str], out: Path, rounds: list[dict]) -> None:
    """Builds, and takes changes back, until everything builds. The state is kept after every round."""
    touched: dict[str, Written] = {}
    while True:
        for module in sorted({c.module for c in changes.values()}):
            new = source.write(module, changes)
            if module not in touched or touched[module].text != new.text:
                (lean.mathlib_dir() / path_of(module)).write_text(new.text, encoding="utf-8")
                touched[module] = new
        log = Path(f"{out}-{len(rounds) + 1}.log")
        done = lake(target, log)
        found = inplace.errors(log.read_text(encoding="utf-8"))
        if done == bool(found):
            raise RuntimeError(f"{log.name}: the build says {done} and has {len(found)} files with errors")
        hits: dict[int, str] = {}
        files = []
        for module, lines in sorted(found.items()):
            rule, blamed = inplace.blame(module, [line for line, _ in lines], touched.get(module), changes, source.declared(module, uses), source.files)
            files.append({"module": module, "rule": rule, "errors": [list(line) for line in lines[:20]], "taken_back": sorted(blamed)})
            for number in blamed:
                hits.setdefault(number, f"rule {rule}, {module}: {lines[0][1][:200]}")
        for number, why in hits.items():
            inplace.take_back(changes[number], why)
        rounds.append({"files": files, "taken_back": len(hits)})
        sprint11.save(Path(f"{out}.json"), {"changes": [asdict(c) for c in changes.values()], "rounds": rounds})
        print(json.dumps({"round": len(rounds), "files": len(files), "rules": dict(Counter(f["rule"] for f in files)), "taken_back": len(hits)}), flush=True)
        if done:
            return


# Comparing


def read_signature(path: Path) -> dict[str, tuple[str, str, str, set[str]]]:
    rows = (line.split("\t") for line in path.read_text(encoding="utf-8").splitlines())
    return {name: (kind, type_, variables, set(axioms.split())) for name, kind, type_, variables, axioms in rows}


def compare(old: dict, new: dict, replaced: set[str]) -> dict:
    """What the changed library lost, and how its generated theorems differ from the ones written by hand."""
    both = sorted(replaced & old.keys() & new.keys())
    return {
        "declarations": len(old), "lost": sorted(old.keys() - new.keys()),
        "other_types": sorted(n for n in old.keys() & new.keys() - replaced if old[n][:2] != new[n][:2]),
        "replaced": len(both), "same_type": sum(old[n][:2] == new[n][:2] for n in both), "same_variables": sum(old[n][:3] == new[n][:3] for n in both),
        "another_type": [n for n in both if old[n][:2] != new[n][:2]],
        "bad_axioms": {n: sorted(new[n][3] - USUAL) for n in both if new[n][3] - USUAL}, "more_axioms": {n: sorted(new[n][3] - old[n][3]) for n in both if new[n][3] - old[n][3]},
    }


# The two runs


def known_source(cache: Path) -> Source:
    out = cache / "h15-places.tsv"
    if not out.is_file():
        table("Ranges", pinned(), out)
    return Source(sources(pinned()), read_places(out))


def lines_saved(changes: list[Change], source: Source) -> dict[str, int]:
    """Lines of the deleted theorems, and lines that all surviving changes add. An empty line before a command counts."""
    gone = sum(source.places[c.target].end_line - source.places[c.target].line + 1 for c in changes if c.state == REPLACE)
    now = sum(
        source.write(module, dict(enumerate(changes))).text.count("\n") - source.texts[module].count("\n") for module in {c.module for c in changes if c.state != OUT}
    )
    return {"deleted": gone, "added": now + gone, "net": -now}


def run_in_place(name: str, source: Source, stages: list[list[Change]], left_out: dict[str, Counter], start: list[Change]) -> None:
    """Builds Mathlib with each stage added to the ones before, and compares it with the pinned one at the end."""
    cache = lean.cache_dir()
    out = cache / f"h15-{name}"
    sprint13.once(Path(f"{out}-result.json"))
    everything = [*start, *(c for stage in stages for c in stage)]
    names = {n for c in everything for n in c.names}
    table("Uses", pinned(), Path(f"{out}-uses.tsv"), names)
    table("Signature", pinned(), Path(f"{out}-old.tsv"), names)
    uses = read_uses(Path(f"{out}-uses.tsv"), source.places)
    changes, rounds, ends = dict(enumerate(start)), [], []
    for stage in stages:
        changes |= dict(enumerate(stage, start=len(changes)))
        settle(source, changes, uses, ["Mathlib"], out, rounds)
        ends.append(len(rounds))
    table("Signature", lean.mathlib_dir(), Path(f"{out}-new.tsv"), names)
    final = list(changes.values())
    compared = compare(read_signature(Path(f"{out}-old.tsv")), read_signature(Path(f"{out}-new.tsv")), {c.target for c in final if c.state == REPLACE})
    sprint11.save(Path(f"{out}-result.json"), {
        "start": len(start), "changes": [asdict(c) for c in final], "left_out": left_out, "rounds": rounds, "stage_ends": ends,
        "compare": compared, "lines": lines_saved(final, source), "void": bool(compared["lost"] or compared["bad_axioms"]),
    })


def first_run() -> None:
    cache, found = lean.cache_dir(), sprint14.populations()
    if not json.loads((cache / "h15-gates.json").read_text(encoding="utf-8"))["passed"]:
        raise SystemExit("the gates have not passed")
    source = known_source(cache)
    tags, why = tag_changes(found, "clean", source)
    rows = [row for row in sprint14.outcomes(cache / "h12-main") if row["kind"] == "pair"]
    theorems, others = theorem_changes(rows, source)
    run_in_place("main", source, [tags, theorems], {"tags": why, "theorems": others}, [])


def on_top(before: list[Change], stages: list[list[Change]]) -> tuple[list[Change], list[list[Change]]]:
    """Everything that survived an earlier run, and the stages without the pairs it has already."""
    start = [c for c in before if c.state != OUT]
    present = {frozenset(c.names) for c in start}
    return start, [[c for c in stage if frozenset(c.names) not in present] for stage in stages]


def second_run() -> None:
    """The doubtful links and what only they regenerate, on top of everything that survived the first run.

    A first version left out the links of the first run whose pairs the doubtful theorems mention, to add them again
    in the second stage. The replacements that needed them failed in the first stage. It is kept as `h15-second-v1`."""
    cache, found = lean.cache_dir(), sprint14.populations()
    source = known_source(cache)
    before = [Change(**c) for c in json.loads((cache / "h15-main-result.json").read_text(encoding="utf-8"))["changes"]]
    tags, why = tag_changes(found, "doubtful", source, {c.source for c in before if c.kind == "self"})
    done = evidence.regenerated(cache / "h12-main")
    rows = [row for row in sprint14.outcomes(cache / "h12-doubtful") if row["kind"] == "pair" and (row["source"], row["target"]) not in done]
    start, _ = on_top(before, [])
    theorems, others = theorem_changes(rows, source, {n for c in start if c.state == REPLACE for n in c.names})
    start, stages = on_top(before, [tags, theorems])
    run_in_place("second", source, stages, {"tags": why, "theorems": others}, start)


def wide_run() -> None:
    """H16: what H15 left out for lack of reach, and the tags it took back, on top of the last state of its first run."""
    cache, found = lean.cache_dir(), sprint14.populations()
    source = known_source(cache)
    before = [Change(**c) for c in json.loads((cache / "h15-main-result.json").read_text(encoding="utf-8"))["changes"]]
    start = [c for c in before if not (c.kind == "tag" and c.state == OUT)]
    present = {frozenset(c.names) for c in start}
    tags, why = tag_changes(found, "clean", source, {c.source for c in start if c.kind == "self"}, wide=True)
    rows = [row for row in sprint14.outcomes(cache / "h12-main") if row["kind"] == "pair"]
    theorems, others = theorem_changes(rows, source, {n for c in start if c.kind == "theorem" for n in c.names}, wide=True)
    stage = [c for c in [*tags, *theorems] if frozenset(c.names) not in present]
    run_in_place("wide", source, [stage], {"tags": why, "theorems": others}, start)


# Statements without a counterpart


def missing() -> None:
    """The duals that Sprint 14 made of theorems without one, compared with all of Mathlib."""
    cache = lean.cache_dir()
    made = {row["source"]: row["made"] for row in sprint14.outcomes(cache / "h12-main") if row["kind"] == "hole" and row["made"]}
    listed = cache / "h15-missing.txt"
    listed.write_text("".join(f"{source}\t{name}\n" for source, name in sorted(made.items())), encoding="utf-8")
    lean.script(repo_root(), "NewDuals", cache / "h15-missing.tsv", names=listed, env={"CONSILEAN_MADE": str(cache / "h12-main.olean")})


def missing_rows() -> list[dict[str, str]]:
    """Those made from theorems that a person wrote."""
    source = known_source(lean.cache_dir())
    rows = (line.split("\t", 3) for line in (lean.cache_dir() / "h15-missing.tsv").read_text(encoding="utf-8").splitlines())
    found = [dict(zip(("source", "verdict", "detail", "statement"), row, strict=True)) for row in rows]
    return [{**row, "module": source.places[row["source"]].module} for row in found if row["source"] in source.places and source.is_hand(row["source"])]


def tables(meta: dict[str, str]) -> None:
    """Writes the tables of whatever has been recorded."""
    from consilean.anonhash import render15

    cache, out = lean.cache_dir(), repo_root() / "docs" / "generated"
    limits, files = (TAGS, THEOREMS), {}
    if (cache / "h15-gates.json").is_file():
        files["sprint15-gates.md"] = render15.gates(json.loads((cache / "h15-gates.json").read_text(encoding="utf-8")), meta)
    runs = {name: json.loads(path.read_text(encoding="utf-8")) for name in ("main", "second", "wide") if (path := cache / f"h15-{name}-result.json").is_file()}
    if runs:
        source = known_source(cache)
        for run in runs.values():
            final = [Change(**c) for c in run["changes"]]
            # Replacements alone: the theorems deleted and the attributes that take their place, in files that had none of them.
            run["lines_replacements"] = lines_saved([c for c in final if c.kind == "theorem"], source)
    high = None
    if (cache / "h14-random.json").is_file():
        votes = evidence.votes()
    elif (cache / "h14b-random.json").is_file():
        votes, high = evidence.bound()
    if (cache / "h14-random.json").is_file() or high is not None:
        files["sprint15-tests.md"] = render15.tests(votes, runs, limits, meta, high)
        files["sprint15-pairs.md"] = render15.pairs(votes, runs, meta)
        scores = render15.scores(votes, runs, limits, high)
        print(json.dumps(scores, indent=1))
        plain = {name: [[*pair, *group["votes"].get(pair, (0, 0))] for pair in group["links"]] for name, group in votes.items()}
        files["sprint15-tests.json"] = json.dumps({"scores": scores, "votes": plain, "runs": runs}, indent=1) + "\n"
    if (cache / "h15-missing.tsv").is_file():
        files["sprint15-missing.md"] = render15.new_statements(missing_rows(), meta)
    for name, text in files.items():
        (out / name).write_text(text, encoding="utf-8")


# Gates


def gate() -> dict:
    """Planted files and the development links, in a copy of their own."""
    cache, root, found = lean.cache_dir(), lean.mathlib_dir(), sprint14.populations()
    planted = {f"{PLANTED}.{name}": (repo_root() / "tests" / "fixtures" / "sprint15" / f"{name}.lean").read_text(encoding="utf-8") for name in "AB"}
    for module, text in planted.items():
        (root / path_of(module)).parent.mkdir(exist_ok=True)
        (root / path_of(module)).write_text(text, encoding="utf-8")
    last = f"{PLANTED}.B"
    target = [last, *sprint14.DEVELOPMENT]
    if not lake(target, cache / "h15-gate-before.log"):
        raise SystemExit("the planted files do not build before any change")
    name = lambda short: f"ConsileanPlanted.{short}"  # noqa: E731
    table("Ranges", root, cache / "h15-gate-places.tsv", imports=(last,))
    places = read_places(cache / "h15-gate-places.tsv")
    source = Source(sources(pinned()) | planted, places)
    tags, _ = tag_changes(found, "development", source)
    home = f"{PLANTED}.A"
    listed = [
        Change("tag", name("High"), name("Low"), "", home), Change("tag", name("Wide"), name("Low"), "", home),
        Change("theorem", name("low_refl"), name("high_refl"), "", home, REPLACE), Change("theorem", name("low_trans"), name("high_trans"), "", home, REPLACE), *tags,
    ]
    more, _ = theorem_changes([{"source": DEVELOPMENT_PAIR[0], "target": DEVELOPMENT_PAIR[1], "same": "same", "found": DEVELOPMENT_PAIR[1]}], source)
    changes = dict(enumerate([*listed, *more]))
    names = {n for c in changes.values() for n in c.names}
    table("Uses", root, cache / "h15-gate-uses.tsv", names, (last,))
    table("Signature", root, cache / "h15-gate-old.tsv", names, (last,))
    rounds: list[dict] = []
    settle(source, changes, read_uses(cache / "h15-gate-uses.tsv", places), target, cache / "h15-gate", rounds)
    old, replaced = read_signature(cache / "h15-gate-old.tsv"), {c.target for c in changes.values() if c.state == REPLACE}
    table("Signature", root, cache / "h15-gate-new.tsv", names, (last,))
    good = compare(old, read_signature(cache / "h15-gate-new.tsv"), replaced)
    # A planted loss, which the comparison has to find.
    text = planted[last].replace("theorem lost [LE α] (a : α) : Low a a := low_refl a\n", "")
    (root / path_of(last)).write_text(text, encoding="utf-8")
    if not lake([last], cache / "h15-gate-loss.log"):
        raise SystemExit("the planted loss does not build")
    table("Signature", root, cache / "h15-gate-loss.tsv", names, (last,))
    loss = compare(old, read_signature(cache / "h15-gate-loss.tsv"), replaced)
    cause = lambda n: changes[n].causes[0].split(",")[0] if changes[n].causes else ""  # noqa: E731
    rows = [
        {"case": "a good tag", "expected": IN, "found": changes[0].state},
        {"case": "a tag with other types", "expected": f"{OUT}, rule 1", "found": f"{changes[1].state}, {cause(1)}"},
        {"case": "a good replacement", "expected": REPLACE, "found": changes[2].state},
        {"case": "a replacement with another order of arguments", "expected": "taken back, rule 2", "found": f"{'still there' if changes[3].state == REPLACE else 'taken back'}, {cause(3)}"},
        {"case": "declarations lost", "expected": "", "found": " ".join(good["lost"])},
        {"case": "declarations lost after one is deleted", "expected": name("lost"), "found": " ".join(loss["lost"])},
    ]
    return {"rows": rows, "development": [asdict(c) for c in list(changes.values())[4:]], "compare": good, "rounds": rounds, "passed": all(r["expected"] == r["found"] for r in rows)}


# The changes as a patch


PATCH_HEAD = """The source of the last state of H16 against the pinned Mathlib, written by `sh container/sprint15.sh patch`.
A program made every change; no person has reviewed them. Applies with `git apply` in a checkout of the pinned revision.

"""


def relabel(found: str, old: str, new: str) -> str:
    """Turns the paths of two directories in the headers of `diff -ruN` into `a/` and `b/`."""
    lines = []
    for line in found.splitlines(keepends=True):
        if line.startswith("diff -ruN "):
            line = line.replace(f" {old}/", " a/").replace(f" {new}/", " b/")
        elif line.startswith("--- ") or line.startswith("+++ "):
            head, rest = line[:4], line[4:].split("\t", 1)[0].rstrip("\n")
            line = head + rest.replace(f"{old}/", "a/", 1).replace(f"{new}/", "b/", 1) + "\n"
        lines.append(line)
    return "".join(lines)


def patch() -> None:
    old, new = os.environ["CONSILEAN_SPRINT15_PINNED"], str(lean.mathlib_dir())
    found = subprocess.run(["diff", "-ruN", f"{old}/Mathlib", f"{new}/Mathlib"], capture_output=True, text=True)
    if found.returncode not in (0, 1):
        raise SystemExit(found.stderr)
    (repo_root() / "docs" / "generated" / "sprint15-wide.patch").write_text(PATCH_HEAD + relabel(found.stdout, old, new), encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("random", "bound", "gate", "first", "second", "wide", "missing", "tables", "patch"))
    command = parser.parse_args().command
    if not lean.in_container():
        raise SystemExit("run this through container/sprint15.sh")
    spec, cache = load_spec(repo_root() / "corpora" / "mathlib-sprint7.toml"), lean.cache_dir()
    lean.require_pin(spec)
    if command == "random":
        evidence.random_run(spec.namespace)
    if command == "bound":
        evidence.random_bound()
    if command in ("first", "second", "wide"):
        {"first": first_run, "second": second_run, "wide": wide_run}[command]()
    if command == "missing":
        missing()
    if command == "patch":
        patch()
    if command == "tables":
        tables({"mathlib": spec.mathlib, "revision": spec.revision})
    if command == "gate":
        result = gate()
        sprint11.save(cache / "h15-gates.json", result)
        print(json.dumps({"passed": result["passed"], "wrong": [r for r in result["rows"] if r["expected"] != r["found"]], "development": [[c["kind"], c["target"], c["state"], c["causes"]] for c in result["development"]]}, indent=1))
        raise SystemExit(0 if result["passed"] else 1)


if __name__ == "__main__":
    main()
