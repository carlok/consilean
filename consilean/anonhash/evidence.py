"""H14: theorems as evidence for a link. No model calls.

Definitions are the H14 amendment in `docs/PREREGISTRATION.md`. From the host:
`sh container/sprint15.sh random`, once, then `tables`.
"""

from __future__ import annotations

import json
from collections import Counter
from pathlib import Path

from consilean.anonhash import lean, sprint10, sprint11, sprint12, sprint13, sprint14
from consilean.anonhash.sprint9 import recipe
from consilean.ingest.corpus import repo_root

Pair = tuple[str, str]
ENOUGH = 3  # Theorem pairs that must count for a link.
AT_MOST = 0.05  # The prediction for random links.


def supported(good: int, bad: int) -> bool:
    return good >= ENOUGH and good > bad


def random_links(cache: Path) -> list[dict[str, str]]:
    """The random links of Sprint 14 that Mathlib took and whose values the kernel did not find equal."""
    used = [row for row in sprint14.outcomes(cache / "h12-random") if row["same"] != "equal"][: sprint14.RANDOM]
    return [row for row in used if row["found"] == row["target"]]


def write_links(rows: list[dict[str, str]], out: Path) -> None:
    """The links as if they had been learned, in both directions."""
    lines = ["source\ttarget\treorder\tuniverse_reorder"]
    for row in rows:
        lines += [f"{a}\t{b}\t{row['found_order']}\t0" for a, b in ((row["source"], row["target"]), (row["target"], row["source"]))]
    Path(f"{out}.links").write_text("\n".join(lines) + "\n", encoding="utf-8")
    Path(f"{out}.levels").write_text("kind\tname\tvalue\n", encoding="utf-8")


def known_names() -> set[str]:
    return {entry.source for entry in sprint14.load_gold(sprint12.key_path(sprint14.KEY))}


def random_run(namespace: str) -> None:
    """The finder and `to_dual` with the random links, once."""
    cache, root = lean.cache_dir(), repo_root()
    sprint13.once(cache / "h14-random.json")
    library = sprint13.load_library(cache / "h7.tsv")
    module = dict(zip(library.table.name, library.table.module, strict=True))
    rows, some, full = random_links(cache), cache / "h14-links", cache / "h14-full"
    write_links(rows, some)
    sprint13.complete(sprint12.key_path(sprint14.KEY), sprint12.extras_path(sprint14.KEY), some, full)
    steps = [lean.find_holes(root, [namespace], cache / "h14-holes", recipe=recipe("h7"), table=cache / "h7.tsv", key=Path(f"{full}.tsv"), extras=Path(f"{full}.extras"))]
    before, now = sprint14.attempts(cache / f"h10-library-{sprint14.KEY}"), sprint14.attempts(cache / "h14-holes")
    theorems = [task for task in sprint14.theorem_tasks(now, [before], module, known_names()) if task[1] == "pair"]
    links = [(sprint14.CLEAN, "link", row["source"], row["target"], row["found_order"]) for row in rows]
    steps += [sprint14.use_links([*links, *theorems], cache / "h14-random"), sprint14.use_links(theorems, cache / "h14-random-none")]
    steps.append(rest_without_links(cache))
    sprint11.save(cache / "h14-random.json", {"links": len(rows), "pairs": len(theorems), "steps": steps})


SLOW = ("WeierstrassCurve.", "FormalGroup.")  # Theorem pairs that the bound of 21 December 2026 leaves out.


def slow(task: list[str]) -> bool:
    return task[1] == "pair" and any(name.startswith(SLOW) for name in task[2:4])


def random_bound() -> None:
    """The bound for H14: the same steps as `random_run`, without the slow theorem pairs. Its links and holes are reused."""
    cache = lean.cache_dir()
    sprint13.once(cache / "h14b-random.json")
    tasks = [line.split("\t") for line in (cache / "h14-random.tasks").read_text(encoding="utf-8").splitlines() if line]
    kept = [tuple(task) for task in tasks if not slow(task)]
    steps = [sprint14.use_links(kept, cache / "h14b-random"), sprint14.use_links([task for task in kept if task[1] == "pair"], cache / "h14b-random-none")]
    if not (cache / "h14-rest-none").is_file():
        steps.append(rest_without_links(cache))
    left = [{"kind": "pair", "source": task[2], "target": task[3]} for task in tasks if slow(task)]
    sprint11.save(cache / "h14b-random.json", {"left_out": left, "pairs": sum(task[1] == "pair" for task in kept), "steps": steps})


def rest_without_links(cache: Path) -> lean.Step:
    """The theorem pairs that only the doubtful links reach, with no learned link. Sprint 14 did not need this."""
    rest = {tuple(pair) for pair in json.loads((cache / "h12-score.json").read_text(encoding="utf-8"))["rest"]}
    rows = [row for row in sprint14.outcomes(cache / "h12-doubtful") if row["kind"] == "pair" and (row["source"], row["target"]) in rest]
    return sprint14.use_links([(sprint14.THEOREMS, "pair", row["source"], row["target"], "") for row in rows], cache / "h14-rest-none")


def statements(cache: Path, pairs: set[Pair], label: str) -> dict[str, set[str]]:
    """The names near those of some links that each statement contains."""
    names, out = cache / f"h14-{label}-names.txt", cache / f"h14-{label}-uses.tsv"
    text = "\n".join(sorted({name for pair in pairs for name in pair})) + "\n"
    if not out.is_file() or not names.is_file() or names.read_text(encoding="utf-8") != text:
        names.write_text(text, encoding="utf-8")
        lean.script(repo_root(), "Uses", out, names=names, label=f"uses-{label}")
    rows = (line.split("\t") for line in out.read_text(encoding="utf-8").splitlines())
    return {name: set(inside.split()) for name, inside, _ in rows}


def owners(library: sprint13.Library, links: set[Pair], used: set[str]) -> dict[str, list[Pair]]:
    """For each used name, the links it speaks of: its own, or those of the type it was made with."""
    of: dict[str, list[Pair]] = {}
    for pair in sorted(links):
        for name in pair:
            of.setdefault(name, []).append(pair)
    found = {}
    for name in used:
        parts = name.split(".")
        above = [".".join(parts[:k]) for k in range(1, len(parts))] if library.is_made(name) else []
        found[name] = [pair for top in (name, *above) for pair in of.get(top, ())]
    return found


def count(rows: list[dict[str, str]], free: set[Pair], inside: dict[str, set[str]], of: dict[str, list[Pair]]) -> dict[Pair, list[int]]:
    """For each link, the theorem pairs that count for it and against it."""
    votes: dict[Pair, list[int]] = {}
    for row in rows:
        pair = (row["source"], row["target"])
        if row["kind"] != "pair" or (row["same"] == "same" and pair in free):
            continue
        for link in {link for name in pair for used in inside.get(name, ()) for link in of.get(used, ())}:
            votes.setdefault(link, [0, 0])[row["same"] != "same"] += 1
    return votes


def regenerated(path: Path) -> set[Pair]:
    return {(row["source"], row["target"]) for row in sprint14.outcomes(path) if row["kind"] == "pair" and row["same"] == "same"}


def votes(random: str = "h14-random", extra: tuple[dict[str, str], ...] = ()) -> dict[str, dict]:
    """The votes for the clean, the doubtful and the random links. The slow part is kept in the cache.

    `random` names the run of the random links, and `extra` adds made-up outcomes to it, for the bound."""
    cache, found = lean.cache_dir(), sprint14.populations()
    library, groups = found["library"], {name: set(found["groups"][name]) for name in ("clean", "doubtful")}
    groups["random"] = {(row["source"], row["target"]) for row in random_links(cache)}
    runs = {"clean": ("h12-main", ("h12-none",)), "doubtful": ("h12-doubtful", ("h12-none", "h14-rest-none")), "random": (random, (f"{random}-none",))}
    result = {}
    for name, (run, without) in runs.items():
        inside = statements(cache, groups[name], name)
        of = owners(library, groups[name], {used for uses in inside.values() for used in uses})
        free = set().union(*(regenerated(cache / path) for path in without))
        rows = [*sprint14.outcomes(cache / run), *(extra if name == "random" else ())]
        result[name] = {"links": sorted(groups[name]), "votes": count(rows, free, inside, of)}
    return result


def bound() -> tuple[dict, dict]:
    """The votes with the slow pairs counted against every link they mention, and for it."""
    left = json.loads((lean.cache_dir() / "h14b-random.json").read_text(encoding="utf-8"))["left_out"]
    return tuple(votes("h14b-random", tuple({**row, "same": same} for row in left)) for same in ("other", "same"))


def summary(found: dict[str, dict]) -> dict[str, dict]:
    table = {}
    for name, group in found.items():
        got = [tuple(group["votes"].get(pair, (0, 0))) for pair in group["links"]]
        kinds = Counter("supported" if supported(*v) else "unmentioned" if v == (0, 0) else "only against" if not v[0] else "too few or too mixed" for v in got)
        table[name] = {"links": len(got), **{kind: kinds[kind] for kind in ("supported", "too few or too mixed", "only against", "unmentioned")}, "share": round(kinds["supported"] / len(got), 4) if got else None}
    return table
