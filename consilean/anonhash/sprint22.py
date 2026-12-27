"""Sprint 22: which seeds are looked at, which are read, and what the grades say. No Lean and no model calls here.

The plan is `docs/sprint-22.md`. From the host: `sh container/sprint22.sh`.
"""

from __future__ import annotations

import argparse
import json
import os
import random
from collections import Counter
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path

from consilean.anonhash.sprint16 import half, work_dir
from consilean.ingest.corpus import repo_root

SEED = 22
LATER = repo_root() / "corpora" / "cache" / "sprint16" / "later.names"
KEPT_BACK = "a theorem that Sprint 16 keeps back"
LISTED = 40
ORDINARY = 20
SHARE = 2
NEXT = 500
MARGIN = 20
WORTH = 2
ASKED = 8
CONTROL, FOUND = 100, 95
FEWEST, MOST = 5, 59
AGAIN = 3
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SHORT, RANDOM, ALL, MATHLIB = "short", "random", "all", "Mathlib"
KNOWN = (
    ("Subgroup.ascending_central_series_le_upper", "Subgroup.is_ascending_rev_series_of_is_descending"),
    ("IsRegular.left", "Matrix.isRegular_of_isLeftRegular_det"),
    ("CompactT2.Projective.extremallyDisconnected", "StoneCech.projective"),
)


@dataclass(frozen=True)
class Seed:
    name: str
    areas: tuple[str, str]
    size: int
    digest: str
    form: str
    parents: tuple[tuple[str, ...], tuple[str, ...]]
    notions: tuple[str, ...]
    mentions: tuple[int, ...]

    @property
    def behind(self) -> tuple[str, ...]:
        return self.parents[0] + self.parents[1]


def parse(line: str) -> Seed:
    name, _rule, a, b, size, digest, form, first, second, notions, mentions = line.rstrip("\n").split("\t")
    return Seed(name, (a, b), int(size), digest, form, (tuple(first.split("|")), tuple(second.split("|"))), tuple(notions.split("|")),
                tuple(int(k) for k in mentions.split("|")))


def shard_number(path: Path) -> int:
    return int(path.stem)


def read(folder: Path) -> Iterable[Seed]:
    for path in sorted(folder.glob("*.tsv"), key=shard_number):
        with path.open(encoding="utf-8") as handle:
            yield from map(parse, handle)


def different(seeds: Iterable[Seed], seen: set[tuple[str, int]]) -> Iterable[Seed]:
    """Each statement once. The digest has 32 bits, so the length is asked for as well."""
    for s in seeds:
        if (s.digest, s.size) not in seen:
            seen.add((s.digest, s.size))
            yield s


def level_dir(level: int) -> Path:
    return work_dir() / f"level{level}"


def write(path: Path, lines: Iterable[str]) -> None:
    path.write_text("".join(f"{line}\n" for line in lines), encoding="utf-8")


def lines(path: Path) -> list[str]:
    return path.read_text(encoding="utf-8").splitlines()


# Gate 1


def wanted() -> dict:
    """Pairs of the pilots of Sprint 21 that meet at a rare notion which is gone, and the three known examples."""
    folder = work_dir() / "control"
    rows = [r.split("\t") for r in lines(folder / "pilots.tsv")]
    known = [r for r in rows if (r[0], r[1]) in KNOWN]
    others = [r for r in rows if (r[0], r[1]) not in KNOWN]
    chosen = known + random.Random(SEED).sample(others, CONTROL)
    write(folder / "want", ("\t".join(r) for r in chosen))
    write(folder / "only", sorted({r[0] for r in chosen}))
    return {"known": len(known), "others": len(chosen) - len(known), "pairs to choose from": len(rows)}


def control() -> dict:
    folder = work_dir() / "control"
    made = {(s.parents[0][0], s.parents[1][0], s.digest, str(s.size)): s.form for s in read(folder / "made")}
    found = {True: 0, False: 0}
    forms: Counter[str] = Counter()
    for a, b, digest, size, _notion in (r.split("\t") for r in lines(folder / "want")):
        got = made.get((a, b, digest, size))
        found[(a, b) in KNOWN] += got == "ok"
        forms[got or "missing"] += 1
    out = {"known examples": found[True], "others": found[False], "forms": dict(forms)}
    out["passed"] = found[True] == len(KNOWN) and found[False] >= FOUND
    (folder / "control.json").write_text(json.dumps(out, indent=1) + "\n", encoding="utf-8")
    return out


# Which seeds are looked at


def count(level: int) -> dict:
    folder = level_dir(level)
    counts: Counter[str] = Counter()
    for path in (folder / "made").glob("*.counts"):
        for line in lines(path):
            what, k = line.split("\t")
            counts[what] += int(k)
    seen = earlier(level)
    before = len(seen)
    forms: Counter[str] = Counter()
    for s in different(read(folder / "made"), seen):
        forms.update(s.form.split("|"))
    out = {"pairs": counts["pairs"], "do not fit": counts["does not fit"], "too large": counts["too large"], "seeds made": counts["made"],
           "different": len(seen) - before, "hours of work": round(counts["ms"] / 3.6e6, 1), "form": dict(forms.most_common())}
    (folder / "count.json").write_text(json.dumps(out, indent=1) + "\n", encoding="utf-8")
    return out


def earlier(level: int) -> set[tuple[str, int]]:
    """The statements of the levels below."""
    return {(s.digest, s.size) for below in range(1, level) for s in read(level_dir(below) / "made")}


def is_listed(s: Seed) -> bool:
    return all(FEWEST <= k <= MOST for k in s.mentions)


def good(level: int) -> list[Seed]:
    return [s for s in different(read(level_dir(level) / "made"), earlier(level)) if s.form == "ok"]


def row(s: Seed) -> str:
    return f"{s.name}\t{'|'.join(s.notions)}"


def by_length(seeds: Iterable[Seed]) -> list[Seed]:
    return sorted(seeds, key=lambda s: (s.size, s.digest, s.name))


def order(level: int) -> dict:
    """The lines for the slow checks. That of the short ones is written again once the random ones have been picked."""
    folder = level_dir(level)
    everything = good(level)
    listed = [s for s in everything if is_listed(s)]
    g = random.Random(SEED + level)
    write(folder / "line.random", map(row, g.sample(listed, len(listed))))
    write(folder / "line.all", map(row, g.sample(everything, len(everything))))
    write(folder / "line.short", map(row, by_length(listed)))
    out = {"good form": len(everything), "notions with 5 to 59 mentions": len(listed), "different notions among these": len({n for s in listed for n in s.notions})}
    (folder / "order.json").write_text(json.dumps(out, indent=1) + "\n", encoding="utf-8")
    return out


def target(level: int) -> int:
    """How many of each list are needed: those that the next level is made from, or only those that are read."""
    return int(os.environ.get("CONSILEAN_TARGET") or (NEXT if level == 1 else LISTED))


Line = list[tuple[str, tuple[str, ...]]]
States = dict[str, tuple[str, str]]


class Shares:
    """What has been taken so far: no statement twice after `simp`, and at most `cap` seeds for each notion."""

    def __init__(self, before: Shares | None = None) -> None:
        """After another list: its seeds are taken, but each notion has a new share."""
        self.seen: set[str] = set(before.seen) if before else set()
        self.names: set[str] = set(before.names) if before else set()
        self.share: Counter[str] = Counter()
        self.rest: Line = before.rest if before else []

    @property
    def cut(self) -> bool:
        return bool(self.rest)

    def passes_over(self, name: str, notions: tuple[str, ...], cap: int) -> bool:
        return name in self.names or any(self.share[n] >= cap for n in notions)

    def take(self, line: Line, states: States, enough: int, cap: int) -> list[str]:
        """The first seeds of a line that passed. A seed whose notion has had its share is passed over. One that was not looked
        at cuts the list short, and `rest` says which ones can still be needed."""
        out: list[str] = []
        for i, (name, notions) in enumerate(line):
            if len(out) == enough:
                break
            if self.passes_over(name, notions, cap):
                continue
            if name not in states:
                self.rest = [(n, c) for n, c in line[i:] if n not in states and not self.passes_over(n, c, cap)]
                break
            state, digest = states[name]
            if state == "kept" and digest not in self.seen:
                self.seen.add(digest)
                self.share.update(notions)
                self.names.add(name)
                out.append(name)
        return out


def read_line(path: Path) -> Line:
    return [(name, tuple(notions.split("|"))) for name, notions in (r.split("\t") for r in lines(path))]


def read_states(folder: Path) -> States:
    """What the slow checks said. A seed that the kernel refused is marked there, so that the program that makes the slow checks does not count it."""
    return {r[0]: (r[1], f"{r[3]} {r[4]}") for r in (line.split("\t") for line in lines(folder / "sifted"))}


def mark(rows: Iterable[str], refused: set[str]) -> list[str]:
    out = []
    for r in rows:
        name, state, rest = r.split("\t", 2)
        out.append(f"{name}\t{'refused' if name in refused else state}\t{rest}")
    return out


CAPS = (2, 4, 8, 16, 1000)


def picked(line: Line, states: States, enough: int, shares: Shares) -> list[str]:
    """In rounds: at most two seeds for each notion, then four, and so on, until there are enough."""
    out: list[str] = []
    for cap in CAPS:
        out += shares.take(line, states, enough - len(out), cap)
        if len(out) == enough or shares.cut:
            break
    return out


def pick(level: int, which: str) -> dict:
    """Is a list long enough? If it is cut short, more seeds have to be looked at. If not, the notions need a larger share."""
    folder = level_dir(level)
    states = read_states(folder)
    line = read_line(folder / f"line.{which}")
    if which == ALL:
        return {"picked": len(Shares().take(line, states, 2 * ORDINARY, len(line))), "enough": True}
    shares = Shares()
    found = picked(line, states, target(level), shares)
    if len(found) == target(level) and which == RANDOM:
        taken = set(found)
        write(folder / "line.short", (f"{n}\t{'|'.join(c)}" for n, c in read_line(folder / "line.short") if n not in taken))
    return {"picked": len(found), "enough": len(found) == target(level), "cut short": shares.cut}


def full_line(level: int) -> Line:
    """The short ones first, with those that the random list has taken."""
    folder = level_dir(level)
    names = {n for n, _ in read_line(folder / "line.random")}
    return [(s.name, s.notions) for s in by_length(s for s in read(folder / "made") if s.name in names)]


def choose(level: int, states: States) -> tuple[dict[str, list[str]], list[str], Line]:
    """What is read, by list, what the next level is made from, and, if a list is cut short, the seeds that can still be needed."""
    folder = level_dir(level)
    lots, short, everything = read_line(folder / "line.random"), full_line(level), read_line(folder / "line.all")
    # For reading, both lists share the limit of two seeds for each notion.
    shares = Shares()
    reading = {RANDOM: shares.take(lots, states, LISTED, SHARE), SHORT: shares.take(short, states, LISTED, SHARE)}
    reading[ALL] = shares.take(everything, states, ORDINARY, len(everything))
    first = Shares()
    by_lot = picked(lots, states, target(level), first)
    second = Shares(first)
    alternate = picked(short, states, target(level), second)
    # Short ones and random ones in turn, since the next level may not get to the end.
    kept = [n for i in range(max(len(by_lot), len(alternate))) for one in (alternate, by_lot) for n in one[i:i + 1]]
    return reading, kept, shares.rest or second.rest


def rest(level: int) -> dict:
    """`pick` counts each list by itself, but for reading the lists share the limit for each notion, so a few more seeds may be needed."""
    folder = level_dir(level)
    todo = choose(level, read_states(folder))[2]
    write(folder / "line.rest", (f"{n}\t{'|'.join(c)}" for n, c in todo))
    return {"can still be needed": len(todo), "enough": not todo, "cut short": True}


def gather(level: int) -> dict:
    """The names of all seeds that passed, for the kernel."""
    folder = level_dir(level)
    names = sorted(n for n, (state, _) in read_states(folder).items() if state == "kept")
    write(folder / "picked.names", names)
    return {"for the kernel": len(names)}


def sound(rows: Iterable[str]) -> set[str]:
    """The seeds that the kernel accepted in a process of its own, with no axiom beyond Lean's three."""
    return {name for name, state, axioms in (r.split("\t") for r in rows) if state == "accepted" and set(axioms.split()) <= AXIOMS}


def settle(level: int) -> dict:
    """After the kernel: what the next level is made from, and the 120 statements to read, in random order. A seed that was refused is no seed."""
    folder = level_dir(level)
    names = set(lines(folder / "picked.names"))
    fine = sound(lines(folder / "kernel.tsv"))
    marked = folder / "sifted.new"
    write(marked, mark(lines(folder / "sifted"), names - fine))
    marked.replace(folder / "sifted")
    reading, kept, todo = choose(level, read_states(folder))
    if todo:
        print(f"the kernel refused {len(names - fine)}, so more seeds have to be looked at")
        raise SystemExit(AGAIN)
    chosen = {n for one in reading.values() for n in one} | set(kept)
    assert chosen <= fine
    seeds = {s.name: s for s in read(folder / "made") if s.name in chosen}
    write(folder / "kept.tsv", (f"{n}\t{seeds[n].areas[0]}\t{'|'.join(seeds[n].behind)}\t{'|'.join(seeds[n].notions)}" for n in kept))
    g = random.Random(SEED + 10 * level)
    origin = {n: which for which, one in reading.items() for n in one}
    before = {r.split("\t")[0] for below in range(1, level) for r in lines(level_dir(below) / "reading.key")}
    described = [(int(size), n) for n, size in (r.split("\t") for r in lines(work_dir() / "described.tsv")) if n not in before]
    g.shuffle(described)
    for name in g.sample(sorted(origin), ORDINARY):
        best = min(described, key=lambda d: abs(d[0] - seeds[name].size))
        described.remove(best)
        origin[best[1]] = MATHLIB
    rows = sorted(origin.items())
    g.shuffle(rows)
    write(folder / "reading.names", (n for n, _ in rows))
    write(folder / "reading.key", (f"{n}\t{which}" for n, which in rows))
    why = Counter(r.split("\t")[1] for r in lines(folder / "sifted"))
    out = {"slow checks": dict(why.most_common()), "read": {k: len(v) for k, v in reading.items()}, "for the next level": len(kept), "to read": len(rows)}
    (folder / "settle.json").write_text(json.dumps(out, indent=1) + "\n", encoding="utf-8")
    return out


# After the reading


def grades(path: Path, number: int) -> list[tuple[int, str]]:
    """A number, a grade and a few words for each statement, in order."""
    given = [(r.split("\t") + [""])[:3] for r in lines(path)]
    if [int(g[0]) for g in given] != list(range(1, number + 1)):
        raise SystemExit(f"{path.name}: every statement needs one grade, in order")
    if any(g[1] not in {"0", "1", "2", "3"} for g in given):
        raise SystemExit(f"{path.name}: a grade is 0, 1, 2 or 3")
    return [(int(g[1]), g[2]) for g in given]


def tally(both: Iterable[tuple[str, int, int]]) -> dict[str, dict[str, int]]:
    """By origin: how many statements, how many have grade 1, 2 or 3 or more from both readers, and how many have 2 or more from one of them."""
    out: dict[str, dict[str, int]] = {}
    for origin, a, b in both:
        c = out.setdefault(origin, {"read": 0, "1 from both": 0, "2 from both": 0, "3 from both": 0, "2 from one": 0})
        c["read"] += 1
        for g in (1, 2, 3):
            c[f"{g} from both"] += min(a, b) >= g
        c["2 from one"] += max(a, b) >= WORTH > min(a, b)
    return out


TITLES = {SHORT: "the shortest", RANDOM: "random, notions with 5 to 59 mentions", ALL: "random, from everything that passed", MATHLIB: "Mathlib, with a description"}


def shown(name: str, later: set[str]) -> str:
    """The name for the report, unless it belongs to the half of the later theorems that Sprints 16 to 20 never print."""
    return KEPT_BACK if name in later and half(name) == "test" else f"`{name}`"


def reveal(level: int) -> dict:
    folder = level_dir(level)
    key = [r.split("\t") for r in lines(folder / "reading.key")]
    first, second = (grades(folder / f"grades.{i}.tsv", len(key)) for i in (1, 2))
    texts = (folder / "reading.printed").read_text(encoding="utf-8").rstrip("\n").split("\n\n")
    names = {n for n, _ in key}
    seeds = {s.name: s for s in read(folder / "made") if s.name in names}
    counted = tally((origin, a, b) for (_, origin), (a, _), (b, _) in zip(key, first, second, strict=True))
    later = set(lines(LATER))
    listed = counted[SHORT]["2 from both"] + counted[RANDOM]["2 from both"]
    out = ["# " + f"Sprint 22, level {level}: the statements that were read", "",
           "Two readers graded them in this order without knowing where they come from. Both are Claude: the first knew the plan, the second did not.",
           "The grades are explained in [`sprint-22.md`](../sprint-22.md). Letters are types, and `x1`, `x2` and so on are objects.", "",
           "| origin | read | 1 or more from both | 2 or more from both | 3 from both | 2 or more from only one |", "|---|---:|---:|---:|---:|---:|"]
    for k, title in TITLES.items():
        c = counted[k]
        out.append(f"| {title} | {c['read']} | {c['1 from both']} | {c['2 from both']} | {c['3 from both']} | {c['2 from one']} |")
    out += ["", f"Of the 80 listed statements, {listed} have grade 2 or more from both.", ""]
    for i, ((name, origin), (a, why), (b, why2), text) in enumerate(zip(key, first, second, texts, strict=True), 1):
        body = text.split(". ", 1)[1].rstrip()
        out += [f"**{i}.** Grades {a} and {b}. {TITLES[origin][0].upper() + TITLES[origin][1:]}."]
        out += [f"First reader: {why.rstrip('.')}." if why else "", f"Second reader: {why2.rstrip('.')}." if why2 else ""]
        if origin == MATHLIB:
            out += [f"The theorem {shown(name, later)}."]
        else:
            s = seeds[name]
            out += ["From " + " and ".join(shown(p, later) for p in s.behind) + ". Gone: " + ", ".join(f"`{n}`" for n in s.notions) + "."]
        out = [x for x in out[:-3]] + [x for x in out[-3:] if x] + ["", "```", body, "```", ""]
    (repo_root() / "docs" / "generated" / f"sprint22-level-{level}.md").write_text("\n".join(out).rstrip() + "\n", encoding="utf-8")
    agree = sum(a == b for (a, _), (b, _) in zip(first, second, strict=True))
    result = {"by origin": counted, "listed with grade 2 or more from both": listed, "same grade": agree, "read": len(key)}
    if level == 2:
        result["gate 2 passed"] = listed >= ASKED
    (folder / "reveal.json").write_text(json.dumps(result, indent=1) + "\n", encoding="utf-8")
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    steps = {"count": count, "order": order, "rest": rest, "gather": gather, "settle": settle, "reveal": reveal}
    parser.add_argument("step", choices=["wanted", "control", "enough", "pick", *steps])
    parser.add_argument("level", type=int, nargs="?", default=1)
    parser.add_argument("which", nargs="?", choices=[SHORT, RANDOM, ALL])
    given = parser.parse_args()
    if given.step == "enough":
        print(target(given.level) + MARGIN)
        return
    out = {"wanted": wanted, "control": control}[given.step]() if given.step in ("wanted", "control") else (
        pick(given.level, given.which) if given.step == "pick" else steps[given.step](given.level))
    print(json.dumps(out, indent=1))
    if given.step in ("pick", "rest") and not out["enough"]:
        raise SystemExit(AGAIN if out["cut short"] else 1)


if __name__ == "__main__":
    main()
