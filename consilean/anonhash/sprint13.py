"""H11: learning the missing entries of the dictionary. No model calls.

Definitions are the H11 amendments in `docs/PREREGISTRATION.md`. From the host:
`sh container/sprint13.sh trial <seed>` as often as needed, then `gates`,
then `tests`, once, then `library`.
"""

from __future__ import annotations

import argparse
import json
import random
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

from consilean.anonhash import lean, sprint10, sprint11, sprint12
from consilean.anonhash.score import SEED, GoldEntry, Table, load_gold, load_table
from consilean.anonhash.sprint9 import recipe
from consilean.ingest.corpus import load_spec, repo_root

KEY = "to_dual"
SHARE = 5  # One part in five of the linked pairs is hidden.
KINDS = ("definition", "structure", "inductive")
RECALL, PRECISION, FOUND = 0.50, 0.90, 0.50
FIXTURE = "Linked"
SOURCE_HIDDEN = "its source is hidden too"  # As `sprint10.score_hidden` words it.

Pair = tuple[str, str]


@dataclass(frozen=True)
class Library:
    table: Table
    projections: frozenset[str]

    def is_definition(self, name: str) -> bool:
        row = self.table.index.get(name)
        return row is not None and self.table.kind[row] in KINDS and name not in self.projections and not self.table.auxiliary[row]

    def is_made(self, name: str) -> bool:
        """Whether a constant comes with another: a field, a constructor, a recursor, or an auxiliary one."""
        row = self.table.index.get(name)
        return row is not None and (name in self.projections or self.table.auxiliary[row] or self.table.kind[row] in ("constructor", "recursor"))


def load_library(path: Path) -> Library:
    table = load_table(path)
    with path.open(encoding="utf-8") as rows:
        projections = frozenset(row[0] for row in (line.split("\t", 4) for line in rows) if row[3] == "1")
    return Library(table, projections)


def order_of(text: str) -> tuple[int, ...]:
    """Where each argument goes, from cycles counted from 1. Trailing arguments that stay are left out.

    An entry that also moves the arguments of an argument ends in -1. A learned entry never does, so
    it agrees with none of those.
    """
    place: dict[int, int] = {}
    depth, flat = 0, ""
    for letter in text:
        depth += letter == "("
        if not depth:
            flat += letter
        depth -= letter == ")"
    for cycle in flat.split(","):
        numbers = [int(word) for word in cycle.split()]
        if len(numbers) > 1:
            place |= {a: b for a, b in zip(numbers, [*numbers[1:], numbers[0]], strict=True) if a != b}
    return tuple(place.get(k, k) for k in range(1, max(place, default=0) + 1)) + ((-1,) if "(" in text else ())


def linked_pairs(library: Library, gold: list[GoldEntry]) -> dict[Pair, tuple[int, ...]]:
    """Pairs of different definitions that a key links, each once, with the order of arguments."""
    found: dict[Pair, tuple[int, ...]] = {}
    for entry in gold:
        if entry.source != entry.target and library.is_definition(entry.source) and library.is_definition(entry.target):
            pair = tuple(sorted((entry.source, entry.target)))
            found.setdefault(pair, order_of(entry.reorder))
    return found


def drawn(pairs: list[Pair], module: dict[str, str], seed: int) -> set[Pair]:
    """Whole modules in a random order, until a fifth of the pairs lie in them. A pair lies in the module of its first name."""
    groups: dict[str, list[Pair]] = {}
    for pair in pairs:
        groups.setdefault(module[pair[0]], []).append(pair)
    modules = sorted(groups)
    random.Random(seed).shuffle(modules)
    chosen: set[Pair] = set()
    for name in modules:
        if len(chosen) * SHARE >= len(pairs):
            break
        chosen |= set(groups[name])
    return chosen


def belongs(name: str, owners: set[str]) -> bool:
    """Whether a constant is one of the owners or is named below one, as constructors and auxiliary definitions are."""
    parts = name.split(".")
    return any(".".join(parts[:k]) in owners for k in range(1, len(parts) + 1))


def hide_entries(library: Library, owners: set[str], key: Path, extras: Path, out: Path) -> int:
    """Copies a key and its extras without the entries of some definitions, and of what is made from them."""

    def gone(name: str) -> bool:
        return name in owners or (library.is_made(name) and belongs(name, owners))

    dropped = 0
    for source, end, column in ((key, "tsv", 0), (extras, "extras", 1)):
        lines = source.read_text(encoding="utf-8").splitlines()
        # A type marked as fixed or free is not an entry, so the mark stays.
        kept = [line for line in lines[1:] if line.split("\t")[0] in ("fixed", "free") or not gone(line.split("\t")[column])]
        dropped += (len(lines) - 1 - len(kept)) if end == "tsv" else 0
        Path(f"{out}.{end}").write_text("\n".join([lines[0], *kept]) + "\n", encoding="utf-8")
    return dropped


def complete(key: Path, extras: Path | None, learned: Path, out: Path) -> None:
    """The key with the learned entries added. No name gets a second entry."""
    for base, end in ((key, "links"), (extras, "levels")):
        if base is None:
            continue
        lines = base.read_text(encoding="utf-8").splitlines()
        more = Path(f"{learned}.{end}").read_text(encoding="utf-8").splitlines()[1:]
        Path(f"{out}.{'tsv' if end == 'links' else 'extras'}").write_text("\n".join([*lines, *more]) + "\n", encoding="utf-8")


def fates(out: Path) -> dict[str, dict]:
    return {row["name"]: row for row in sprint10.rows_of(Path(f"{out}.fates"))}


def learned_pairs(library: Library, out: Path) -> dict[Pair, tuple[int, ...]]:
    return linked_pairs(library, load_gold(Path(f"{out}.links")))


def score_links(learned: dict[Pair, tuple[int, ...]], answers: dict[Pair, tuple[int, ...]], linked: dict[Pair, tuple[int, ...]], said: set[str]) -> dict:
    """`answers` are the pairs to be learned, `linked` all pairs of the full key, `said` every name with an entry there."""
    right = {pair for pair, order in learned.items() if linked.get(pair) == order}
    judged = {pair for pair in learned if said & set(pair)}
    hit = right & set(answers)
    swapped = {pair for pair, order in answers.items() if order}
    return {
        "answers": len(answers), "learned": len(learned), "hit": len(hit), "judged": len(judged), "right": len(right & judged),
        "recall": len(hit) / len(answers) if answers else 0.0, "precision": len(right & judged) / len(judged) if judged else 0.0,
        "swapped": len(swapped), "swapped_hit": len(hit & swapped),
        "wrong": sorted([*pair, " ".join(map(str, learned[pair]))] for pair in judged - right),
        "unjudged": sorted(map(list, set(learned) - judged)), "missed": sorted(map(list, set(answers) - hit)),
    }


def lost_at(missed: list[list[str]], fate: dict[str, dict]) -> list[dict]:
    """What happened to each side of the pairs that were not learned. No row means that it was taken for its own dual."""
    rows = []
    for pair in missed:
        sides = [fate.get(name, {"outcome": "stays", "detail": ""}) for name in pair]
        rows.append({"pair": pair, "outcomes": [s["outcome"] for s in sides], "details": [s["detail"] for s in sides]})
    return rows


def trial(namespace: str, seed: int, strict: bool) -> None:
    """Removes a fifth of the linked pairs of the older key, and learns them back.

    With `strict`, every other definition with an entry in the drawn modules loses it too. Those are
    linked to themselves, with arguments that move. The older key lacks such entries as well.
    """
    cache = lean.cache_dir()
    if seed < 1:
        raise SystemExit("trials take seeds from 1")
    library, gold = load_library(cache / "h7.tsv"), load_gold(sprint12.key_path(KEY))
    pairs = linked_pairs(library, gold)
    chosen = drawn(sorted(pairs), dict(zip(library.table.name, library.table.module, strict=True)), seed)
    out = cache / f"h11-trial-{seed}{'-strict' if strict else ''}"
    owners = {name for pair in chosen for name in pair}
    if strict:
        modules = {library.table.module[library.table.index[name]] for name in owners}
        owners |= {e.source for e in gold if library.is_definition(e.source) and library.table.module[library.table.index[e.source]] in modules}
    dropped = hide_entries(library, owners, sprint12.key_path(KEY), sprint12.extras_path(KEY), out)
    step = lean.learn_links(repo_root(), [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv", key=Path(f"{out}.tsv"), extras=Path(f"{out}.extras"))
    result = score_links(learned_pairs(library, out), {p: pairs[p] for p in chosen}, pairs, {entry.source for entry in gold})
    lost = lost_at(result["missed"], fates(out))
    result |= {"seed": seed, "strict": strict, "dropped": dropped, "lost": dict(Counter(" / ".join(sorted(row["outcomes"])) for row in lost).most_common()), "rows": lost}
    Path(f"{out}.json").write_text(json.dumps(result, indent=1) + "\n", encoding="utf-8")
    short = {k: result[k] for k in ("seed", "strict", "answers", "learned", "hit", "judged", "right", "recall", "precision", "swapped", "swapped_hit", "lost")}
    with (cache / "h11-trials.jsonl").open("a", encoding="utf-8") as log:
        log.write(json.dumps(short) + "\n")
    print(json.dumps({**short, "seconds": step.seconds, "peak": step.peak_bytes}, indent=1))


def links_paths(cache: Path) -> tuple[Path, Path]:
    """Where test 1 keeps what was learned, and the completed key."""
    return cache / "h11-links", cache / "h11-full"


def once(path: Path) -> None:
    if path.exists():
        raise SystemExit(f"{path.name} is there: this test is scored once")


def links_older(namespace: str) -> None:
    """Test 1 on the older library: learn from its own key. The newer library is not mounted here."""
    root, cache = repo_root(), lean.cache_dir()
    out, full = links_paths(cache)
    once(Path(f"{out}.links"))
    key, extras = sprint12.key_path(KEY), sprint12.extras_path(KEY)
    step = lean.learn_links(root, [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv", key=key, extras=extras)
    complete(key, extras, out, full)
    sprint11.save(cache / "h11-links.json", {"steps": [step]})


def twins_older(namespace: str) -> None:
    """The holes of the older library with the completed key, for the later twins of H9."""
    root, cache = repo_root(), lean.cache_dir()
    _, full = links_paths(cache)
    out = cache / "h11-twins"
    steps = [lean.find_holes(root, [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv", key=Path(f"{full}.tsv"), extras=Path(f"{full}.extras"))]
    check = sprint10.verify(out, [namespace])
    steps += [check.pop("step"), lean.export_holes(root, Path(f"{out}.olean"), Path(f"{out}.txt"))]
    sprint11.save(cache / "h11-twins.json", {"check": check, "steps": steps})


def later_pairs(old: Library, new: Library, old_gold: list[GoldEntry], new_gold: list[GoldEntry]) -> dict[Pair, tuple[int, ...]]:
    """Pairs that the newer key links, with both sides in both versions and neither in the older key."""
    had = {name for entry in old_gold for name in (entry.source, entry.target)}
    return {pair: order for pair, order in linked_pairs(new, new_gold).items() if all(old.is_definition(name) and name not in had for name in pair)}


def links_score() -> dict:
    """Test 1: what was learned on the older library against the newer key."""
    cache, older = lean.cache_dir(), sprint11.older_dir()
    old, new = load_library(older / "h7.tsv"), load_library(cache / "h7.tsv")
    old_gold, new_gold = (load_gold(folder / sprint12.KEYS[KEY]) for folder in (older, cache))
    answers = later_pairs(old, new, old_gold, new_gold)
    out, _ = links_paths(older)
    fate = fates(out)
    result = score_links(learned_pairs(old, out), answers, linked_pairs(new, new_gold), {entry.source for entry in new_gold})
    lost = lost_at(result["missed"], fate)
    result |= {
        "lost": dict(Counter(" / ".join(sorted(row["outcomes"])) for row in lost).most_common()), "rows": lost,
        "rounds": max((int(row["round"]) for row in fate.values() if row["outcome"] == "linked"), default=0),
        "layers": sorted(Counter(int(row["layer"]) for row in fate.values() if row["outcome"] == "linked").items()),
        "steps": json.loads((older / "h11-links.json").read_text(encoding="utf-8"))["steps"],
    }
    sprint11.save(cache / "h11-links-score.json", result)
    return result


def twins_score(namespace: str) -> None:
    """The later twins of H9 with the learned entries. No threshold."""
    cache, older = lean.cache_dir(), sprint11.older_dir()
    old, new = load_table(older / "h7.tsv"), load_table(cache / "h7.tsv")
    out, holes = older / "h11-compared", older / "h11-twins"
    files = [older / "statements.txt", Path(f"{holes}.txt")]
    step = lean.compare_versions(repo_root(), [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv", older=older / "h7.tsv", files=files)
    given, here = sprint11.statement_rows(Path(f"{out}.old")), sprint11.statement_rows(Path(f"{out}.new"))
    twins, _ = sprint11.later_twins(old, new, load_gold(older / sprint12.KEYS[KEY]), load_gold(cache / sprint12.KEYS[KEY]), given, here)
    attempts = sprint10.read_attempts(Path(f"{holes}.attempts"), {source for source, _ in twins})
    part = sprint11.score_twins(twins, here, sprint10.load_holes(holes), given, attempts)
    first = json.loads((older / "h11-twins.json").read_text(encoding="utf-8"))
    # The learner read only this key, so the twins of the other one stand as Sprint 12 left them.
    before = json.loads((cache / "h10-later.json").read_text(encoding="utf-8"))["parts"]
    sprint12_counts = {key: {name: row[name] for name in ("twins", "listed", "filled")} for key, row in before.items()}
    sprint11.save(cache / "h11-twins.json", {**part, "before": sprint12_counts, "check": first["check"], "steps": [*(lean.Step(**s) for s in first["steps"]), step]})


def touched(table: Table, pairs: list[Pair], removed: set[str]) -> list[Pair]:
    """Pairs of theorems whose source speaks of a removed definition. The table lists the constants of a statement."""
    rows = {table.index[name] for name in removed}
    return [(source, target) for source, target in pairs if rows & set(table.deps[table.index[source]])]


def holes_test(namespace: str) -> None:
    """Test 2: hidden twins whose statements need entries that were removed. With the learner, and without."""
    root, cache = repo_root(), lean.cache_dir()
    done = cache / "h11-holes.json"
    once(done)
    library, gold = load_library(cache / "h7.tsv"), load_gold(sprint12.key_path(KEY))
    linked = linked_pairs(library, gold)
    chosen = drawn(sorted(linked), dict(zip(library.table.name, library.table.module, strict=True)), SEED)
    bare, out, full = cache / "h11-holes-key", cache / "h11-holes-learned", cache / "h11-holes-full"
    dropped = hide_entries(library, {name for pair in chosen for name in pair}, sprint12.key_path(KEY), sprint12.extras_path(KEY), bare)
    learner = lean.learn_links(root, [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv", key=Path(f"{bare}.tsv"), extras=Path(f"{bare}.extras"))
    complete(Path(f"{bare}.tsv"), Path(f"{bare}.extras"), out, full)
    scored, trials, _ = sprint12.pairs_of(KEY)
    used = {name for pair in (*scored, *trials) for name in pair}
    fresh = [pair for pair in sprint10.theorem_pairs(library.table, gold) if not used & set(pair)]
    population = touched(library.table, fresh, {name for pair in chosen for name in pair})
    pairs = sprint10.draw(population)
    result = {}
    for name, key in (("with", full), ("without", bare)):
        run = sprint12.hidden_twins(namespace, KEY, pairs, cache / f"h11-holes-{name}", given=(Path(f"{key}.tsv"), Path(f"{key}.extras")))
        check = sprint10.verify(cache / f"h11-holes-{name}", [namespace])
        result[name] = {**run, "steps": [run.pop("step"), check.pop("step")], "check": check}
        result[name].pop("step", None)
    links = score_links(learned_pairs(library, out), {p: linked[p] for p in chosen}, linked, {entry.source for entry in gold})
    sprint11.save(done, {"population": len(population), "entries_removed": dropped, "definitions": len(chosen), "links": links, "learner": learner, **result})


def library_links(namespace: str, key: str) -> None:
    """What Mathlib's own key lacks, and the holes that the learned entries open."""
    root, cache = repo_root(), lean.cache_dir()
    out, full, holes = (cache / f"h11-library-{part}-{key}" for part in ("links", "full", "holes"))
    steps = [lean.learn_links(root, [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv", key=sprint12.key_path(key), extras=sprint12.extras_path(key))]
    complete(sprint12.key_path(key), sprint12.extras_path(key), out, full)
    steps.append(lean.find_holes(root, [namespace], holes, recipe=recipe("h7"), table=cache / "h7.tsv", key=Path(f"{full}.tsv"), extras=Path(f"{full}.extras")))
    check = sprint10.verify(holes, [namespace])
    steps.append(check.pop("step"))
    sprint11.save(cache / f"h11-library-{key}.json", {"check": check, "steps": steps})


def new_holes(now: list[dict], before: list[dict]) -> list[dict]:
    """Holes whose statement the Sprint 12 run does not list."""
    seen = {hole["statement"] for hole in before}
    return [hole for hole in now if hole["statement"] not in seen]


def library_exact(key: str) -> None:
    """`exact?` on some of the new filled holes, and both review sheets."""
    cache = lean.cache_dir()
    out = cache / f"h11-library-holes-{key}"
    tried = sprint10.filled_in_order(new_holes(sprint10.load_holes(out), sprint10.load_holes(cache / f"h10-library-{key}")))[: sprint10.TRIED]
    answers, steps = sprint10.ask_exact(out, tried, f"h11-{key}") if tried else ({}, [])
    sheet, more = [], []
    if tried:
        sheet, step = sprint10.review_rows(tried, answers, f"h11-{key}")
        more = [step]
    counts = dict(Counter(answers[row["name"]]["answer"] for row in tried).most_common())
    library = load_library(cache / "h7.tsv")
    links = sorted(learned_pairs(library, cache / f"h11-library-links-{key}").items())
    shown = sorted(random.Random(SEED).sample(links, min(sprint10.SHEET, len(links))))
    names, signatures = cache / f"h11-{key}-links-sheet.txt", cache / f"h11-{key}-links-sheet.tsv"
    signature = {}
    if shown:
        names.write_text("\n".join(sorted({name for pair, _ in shown for name in pair})) + "\n", encoding="utf-8")
        more.append(lean.script(repo_root(), "Statements", signatures, names=names))
        signature = dict(line.split("\t", 1) for line in signatures.read_text(encoding="utf-8").splitlines() if line)
    rows = [{"pair": list(pair), "order": " ".join(map(str, order)), "signatures": [signature.get(name, "") for name in pair]} for pair, order in shown]
    sprint11.save(cache / f"h11-exact-{key}.json", {"tried": len(tried), "answers": counts, "sheet": sheet, "links": rows, "steps": [*steps, *more]})


def gate_trial(namespace: str, seed: int) -> None:
    """The last trial once more without the theorem entries of its key."""
    cache = lean.cache_dir()
    trial_out, bare, again = cache / f"h11-trial-{seed}", cache / "h11-bare.tsv", cache / "h11-bare-again"
    table = load_table(cache / "h7.tsv")
    dropped = sprint12.without_theorems(Path(f"{trial_out}.tsv"), dict(zip(table.name, table.kind, strict=True)), bare)
    lean.learn_links(repo_root(), [namespace], again, recipe=recipe("h7"), table=cache / "h7.tsv", key=bare, extras=Path(f"{trial_out}.extras"))
    sprint11.save(cache / "h11-gate-bare.json", {"seed": seed, "dropped": dropped, "same": sprint12.same_files(trial_out, again, ("links", "levels", "fates"))})


def gate_finder(namespace: str, key: str) -> None:
    """Without learning, the finder against the recorded Sprint 12 run."""
    cache = lean.cache_dir()
    out = cache / f"h11-again-{key}"
    lean.find_holes(repo_root(), [namespace], out, recipe=recipe("h7"), table=cache / "h7.tsv", key=sprint12.key_path(key), extras=sprint12.extras_path(key))
    sprint11.save(cache / f"h11-gate-finder-{key}.json", sprint12.same_files(out, cache / f"h10-library-{key}"))


def gates() -> dict:
    cache, older = lean.cache_dir(), sprint11.older_dir()
    read = lambda path: json.loads(path.read_text(encoding="utf-8"))  # noqa: E731
    finder = {key: read(cache / f"h11-gate-finder-{key}.json") for key in sprint12.KEYS}
    cases, bare = read(cache / "h11-gate-planted.json"), read(older / "h11-gate-bare.json")
    trials = [json.loads(line) for line in (older / "h11-trials.jsonl").read_text(encoding="utf-8").splitlines()]
    passed = cases["passed"] and bare["dropped"] > 0 and all(bare["same"].values()) and all(all(part.values()) for part in finder.values())
    return {"finder": finder, "planted": cases, "bare": bare, "trials": trials, "passed": passed}


def measure() -> dict:
    """Puts the recorded results of both tests together. Runs nothing."""
    cache = lean.cache_dir()
    links, holes, twins = (json.loads((cache / f"h11-{name}.json").read_text(encoding="utf-8")) for name in ("links-score", "holes", "twins"))
    held = {"recall": links["recall"] >= RECALL, "precision": links["precision"] >= PRECISION, "found": holes["with"]["found_share"] >= FOUND}
    return {"links": links, "holes": holes, "twins": twins, "held": held, "all_held": all(held.values())}


def signatures_of(names: list[str], out: Path) -> dict[str, str]:
    """The signature of every definition of a list, in the library at hand."""
    listed = out.with_suffix(".txt")
    listed.write_text("\n".join(names) + "\n", encoding="utf-8")
    lean.script(repo_root(), "Statements", out, names=listed)
    return read_signatures(out)


def read_signatures(path: Path) -> dict[str, str]:
    return dict(line.split("\t", 1) for line in path.read_text(encoding="utf-8").splitlines() if line)


def explain_older(_namespace: str) -> None:
    """Exploratory: how the older library states both sides of every learned pair."""
    cache = lean.cache_dir()
    pairs = learned_pairs(load_library(cache / "h7.tsv"), links_paths(cache)[0])
    signatures_of(sorted({name for pair in pairs for name in pair}), cache / "h11-signatures.tsv")


def root_of(name: str, fate: dict[str, dict]) -> tuple[str, str]:
    """The definition that a chain of missing counterparts ends at, and what happened to it."""
    seen = {name}
    while True:
        row = fate.get(name, {"outcome": "stays", "detail": ""})
        start, _, missing = row["detail"].partition("no counterpart ")
        if row["outcome"] != "blocked" or start or not missing or missing in seen:
            return name, row["outcome"]
        name = missing
        seen.add(name)


def explain() -> dict:
    """Exploratory: the wrong links of test 1 in both versions, and where the blocked pairs end."""
    cache, older = lean.cache_dir(), sprint11.older_dir()
    score = json.loads((cache / "h11-links-score.json").read_text(encoding="utf-8"))
    old = read_signatures(older / "h11-signatures.tsv")
    names = sorted({name for *pair, _ in score["wrong"] for name in pair})
    table = load_table(cache / "h7.tsv")
    new = signatures_of([name for name in names if name in table.index], cache / "h11-signatures.tsv")
    key = {entry.source: entry.target for entry in load_gold(sprint12.key_path(KEY))}
    wrong = [
        {"pair": [a, b], "same_dual": key.get(a) == b or key.get(b) == a, "changed": [name for name in (a, b) if old.get(name) != new.get(name)]}
        for a, b, _ in score["wrong"]
    ]
    fate = fates(links_paths(older)[0])
    blocked = [row["pair"] for row in score["rows"] if "blocked" in row["outcomes"]]
    roots = Counter(root_of(pair[0], fate) for pair in blocked)
    holes = json.loads((cache / "h11-holes.json").read_text(encoding="utf-8"))
    reach = {name: {"pairs": holes[name]["pairs"], "found": holes[name]["found"], "source_hidden": holes[name]["misses"].get(SOURCE_HIDDEN, 0)} for name in ("with", "without")}
    return {"wrong": wrong, "blocked": len(blocked), "roots": [[*root, n] for root, n in roots.most_common()], "reach": reach}


PLANTED = {
    "highest": ("lowest", ""), "highPair": ("lowPair", ""), "stepUp": ("stepDown", "3 4"), "High": ("Low", ""), "highPoint": ("lowPoint", ""),
    "joined": ("parted", ""),
}
PLANTED_FATES = {"peak": "ambiguous", "loop": "stays", "lonely": "stays", "symmetric": "stays", "between": "no equal"}


def planted() -> dict:
    """The planted definitions, once more without the theorem entries, and the finder with what was learned."""
    root, work = repo_root(), lean.cache_dir() / "sprint13"
    fixture = root / "tests" / "fixtures" / "sprint13"
    library, table, key = work / "lib", work / f"{FIXTURE}.tsv", fixture / "key.tsv"
    work.mkdir(parents=True, exist_ok=True)
    lean.compile_module(fixture / f"{FIXTURE}.lean", FIXTURE, library)
    lean.hash_modules(root, [FIXTURE], table, recipe=recipe("h7"), extra=(library,))
    out, again, bare = work / "planted", work / "planted-bare", work / "bare.tsv"
    options = {"recipe": recipe("h7"), "table": table, "extra": (library,)}
    lean.learn_links(root, [FIXTURE], out, key=key, **options)
    constants = load_table(table)
    dropped = sprint12.without_theorems(key, dict(zip(constants.name, constants.kind, strict=True)), bare)
    lean.learn_links(root, [FIXTURE], again, key=bare, **options)
    links = {entry.source: (entry.target, entry.reorder) for entry in load_gold(Path(f"{out}.links"))}
    fate = fates(out)
    rows = []
    for a, (b, order) in PLANTED.items():
        for source, target in ((a, b), (b, a)):
            rows.append({"source": source, "expected": f"{target} {order}".strip(), "found": " ".join(links.get(f"{FIXTURE}.{source}", ("", ""))).strip().removeprefix(f"{FIXTURE}.")})
    for source, expected in PLANTED_FATES.items():
        rows.append({"source": source, "expected": expected, "found": fate.get(f"{FIXTURE}.{source}", {"outcome": "stays"})["outcome"]})
    full, holes = work / "full", work / "holes"
    complete(key, None, out, full)
    lean.find_holes(root, [FIXTURE], holes, key=Path(f"{full}.tsv"), **options)
    verdicts = {row["source"]: row["verdict"] for row in sprint10.load_holes(holes)}
    rows.append({"source": "topLost", "expected": "filled", "found": verdicts.get(f"{FIXTURE}.topLost", "not listed")})
    same = sprint12.same_files(out, again, ("links", "levels", "fates"))
    return {"rows": rows, "dropped": dropped, "same": same, "passed": all(r["expected"] == r["found"] for r in rows) and dropped > 0 and all(same.values())}


def library() -> dict[str, dict]:
    """What the real run recorded, for each key. Runs nothing."""
    cache, data = lean.cache_dir(), {}
    table = load_library(cache / "h7.tsv")
    for key in sprint12.KEYS:
        out = cache / f"h11-library-links-{key}"
        run, exact = (json.loads((cache / f"h11-{name}-{key}.json").read_text(encoding="utf-8")) for name in ("library", "exact"))
        pairs = learned_pairs(table, out)
        before = sprint10.load_holes(cache / f"h10-library-{key}")
        fresh = sprint10.by_statement(new_holes(sprint10.load_holes(cache / f"h11-library-holes-{key}"), before))
        filled = [rows[0] for rows in fresh if rows[0]["verdict"] == "filled"]
        turned = [entry.source for entry in load_gold(Path(f"{out}.links")) if entry.source == entry.target and table.is_definition(entry.source)]
        data[key] = {
            "pairs": [[*pair, " ".join(map(str, order))] for pair, order in sorted(pairs.items())], "turned": sorted(turned),
            "outcomes": dict(Counter(row["outcome"] for row in fates(out).values()).most_common()),
            "statements": len(fresh), "filled": len(filled), "open": len(fresh) - len(filled), "sources": sorted(row["source"] for row in filled),
            "check": run["check"], "exact": exact, "steps": [*run["steps"], *exact["steps"]],
        }
    return data


def main() -> None:
    from consilean.anonhash import render13

    on_older = {"links-older": links_older, "twins-older": twins_older, "explain-older": explain_older}
    on_newer = {"twins-score": twins_score, "holes": holes_test}
    tables = ("gates", "measure", "explain", "library")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("planted", "trial", "gate-trial", "gate-finder", *on_older, "links-score", *on_newer, "library-links", "library-exact", *tables))
    parser.add_argument("what", nargs="?", help="a seed for trials, a key for the library")
    parser.add_argument("--strict", action="store_true")
    options = parser.parse_args()
    if not lean.in_container():
        raise SystemExit("run this through container/sprint13.sh")
    older, spec = (load_spec(repo_root() / "corpora" / f"{name}.toml") for name in ("mathlib", "mathlib-sprint7"))
    if options.command in ("trial", "gate-trial", *on_older):
        sprint11.require_older(older.revision)
        if options.command == "trial":
            trial(older.namespace, int(options.what), options.strict)
        elif options.command == "gate-trial":
            gate_trial(older.namespace, int(options.what))
        else:
            on_older[options.command](older.namespace)
        return
    lean.require_pin(spec)
    if options.command == "planted":
        result = planted()
        sprint11.save(lean.cache_dir() / "h11-gate-planted.json", result)
        print(json.dumps(result, indent=1))
        if not result["passed"]:
            raise SystemExit("a gate failed")
    elif options.command == "links-score":
        links_score()
    elif options.command in on_newer:
        on_newer[options.command](spec.namespace)
    elif options.command in ("gate-finder", "library-links", "library-exact"):
        if options.what not in sprint12.KEYS:
            raise SystemExit(f"name a key: {' or '.join(sprint12.KEYS)}")
        if options.command == "library-exact":
            library_exact(options.what)
        else:
            {"gate-finder": gate_finder, "library-links": library_links}[options.command](spec.namespace, options.what)
    else:
        meta = {"mathlib": spec.mathlib, "lean": spec.lean, "revision": spec.revision, "seed": SEED, "older": older.mathlib}
        result = {"gates": gates, "measure": measure, "explain": explain, "library": library}[options.command]()
        if options.command == "gates":
            files = {"sprint13-gates.md": render13.gates(result, meta)}
        elif options.command == "explain":
            files = {"sprint13-links-missed.md": render13.missed(result, meta)}
        elif options.command == "library":
            files = render13.library(result, meta)
        else:
            files = render13.tests(result, meta) | {"sprint13-tests.json": json.dumps({"config": meta, **result}, indent=1) + "\n"}
        for name, text in files.items():
            (repo_root() / "docs" / "generated" / name).write_text(text, encoding="utf-8")
            print(f"wrote docs/generated/{name}")
        if options.command == "gates" and not result["passed"]:
            raise SystemExit("a gate failed")


if __name__ == "__main__":
    main()
