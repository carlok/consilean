"""H21: do seeds drawn from much used theorems prove more later theorems than seeds drawn evenly? No Lean and no model calls here.

Definitions are the H21 amendment in `docs/PREREGISTRATION.md`. From the host: `sh container/sprint20.sh`.
Names of the test half are never printed or written to `docs/`.
"""

from __future__ import annotations

import argparse
import json
import math
from collections import Counter
from dataclasses import dataclass, replace
from pathlib import Path

from consilean.anonhash.sprint16 import half, work_dir
from consilean.anonhash.sprint19 import refused
from consilean.ingest.corpus import repo_root

ARMS = ("even", "used")
CONTROL = 0.95
ENOUGH = 10
FACTOR = 2.0
LEVEL = 0.05
NO_PROOF = "no proof, by the kernel"


@dataclass(frozen=True)
class Proof:
    """A seed that proves a later theorem in one step. `state` says why it does not count, or `hit`."""

    seed: str
    state: str
    rule: str
    size: int
    parents: tuple[str, ...]
    later: str


def uses() -> dict:
    """How many proofs of September use each theorem."""
    work = work_dir()
    names = (work / "theorems.names").read_text(encoding="utf-8").splitlines()
    count = [0] * len(names)
    with (work / "proofs.tsv").open(encoding="utf-8") as handle:
        for line in handle:
            for u in line.rstrip("\n").split("\t")[1].split():
                count[int(u)] += 1
    (work / "uses.tsv").write_text("".join(f"{n}\t{k}\n" for n, k in zip(names, count, strict=True)), encoding="utf-8")
    return {"theorems": len(names), "never used": sum(k == 0 for k in count)}


def read(path: Path) -> list[Proof]:
    out = []
    for line in path.read_text(encoding="utf-8").splitlines():
        seed, state, rule, size, parents, later = line.split("\t")
        out.append(Proof(seed, state, rule, int(size), tuple(parents.split("|")), later))
    return out


def control() -> dict:
    """Gate 1. The hits of Sprint 18 are found again and count, and shard 59 gives the random hit of that sprint."""
    work = work_dir()
    wanted = set()
    for line in (work / "hits.tsv").read_text(encoding="utf-8").splitlines():
        name, _level, _rule, _size, _parents, later, _chance = line.split("\t")
        wanted.add((name, later))
    found = set()
    for line in (work / "control" / "control.tsv").read_text(encoding="utf-8").splitlines():
        name, state, later = line.split("\t")
        if state == "hit":
            found.add((name, later))
    old = [tuple(line.split("\t")) for line in (work / "proving.tsv").read_text(encoding="utf-8").splitlines()]
    old = {(seed.split(".")[-1], later) for seed, later in old if seed.startswith("Seed.59.1.")}
    new = {(p.seed.split(".")[-1], p.later) for p in read(work / "control" / "even.59.tsv") if p.state == "hit"}
    return {"known hits": len(wanted), "found": len(wanted & found), "shard 59, then": len(old), "shard 59, now": len(new),
            "passed": len(wanted & found) >= CONTROL * len(wanted) and old <= new and len(old) > 0}


def complete(names: set[str]) -> list[int]:
    """The pairs of shards of which both are there."""
    numbers = {arm: {int(n.split(".")[1]) for n in names if n.startswith(arm + ".")} for arm in ARMS}
    return sorted(numbers["even"] & numbers["used"])


def seeds() -> dict:
    """The seeds that prove something and are not dropped, for the coarse table and for the kernel."""
    work = work_dir()
    pairs = complete({p.stem for p in (work / "drawn").glob("*.tsv")})
    left = sorted({(p.seed, p.later) for arm in ARMS for n in pairs for p in read(work / "drawn" / f"{arm}.{n}.tsv") if p.state == "hit"})
    names = {seed for seed, _ in left}
    (work / "hits.pairs").write_text("".join(f"{seed}\t{later}\n" for seed, later in left), encoding="utf-8")
    (work / "hits.names").write_text("".join(f"{n}\n" for n in sorted(names)), encoding="utf-8")
    return {"pairs of shards": len(pairs), "seeds": len(names)}


def tail(k: int, n: int) -> float:
    """Exact two-sided p-value of `k` out of `n` when both arms are as good."""
    if not n:
        return 1.0
    side = sum(math.comb(n, i) for i in range(max(k, n - k), n + 1)) / 2**n
    return min(1.0, 2 * side)


def poisson(k: int) -> tuple[float, float]:
    """Exact 95% interval for a mean of which `k` was seen."""

    def solve(shift: int, level: float) -> float:
        low, high = 0.0, 10.0 * (k + 10)
        for _ in range(200):
            m = (low + high) / 2
            below = sum(math.exp(i * math.log(m) - m - math.lgamma(i + 1)) for i in range(k + shift))
            low, high = (m, high) if below > level else (low, m)
        return low

    return (solve(0, 0.975) if k else 0.0), solve(1, 0.025)


def compare(found: dict[str, set[str]]) -> dict:
    """Both predictions, from the later theorems that each arm proves."""
    even, used = len(found["even"]), len(found["used"])
    return {
        "even": even,
        "used": used,
        "both": len(found["even"] & found["used"]),
        "decided": len(found["even"] | found["used"]) >= ENOUGH,
        "p": tail(used, even + used),
        "holds": [used >= FACTOR * even and used > 0, used > even and tail(used, even + used) < LEVEL],
    }


def second_look(p: Proof, strict: dict[tuple[str, str], str]) -> Proof:
    """The answer of the coarse table, for a seed that passed the exact one."""
    if p.state != "hit" or strict[p.seed, p.later] == "hit":
        return p
    return replace(p, state=strict[p.seed, p.later] + ", by the coarse table")


def claims() -> dict:
    """Every pair of a seed and a later theorem that it seems to prove, whatever became of it, for `SeedsVerify.lean`."""
    work, out = work_dir(), {}
    for folder in ("drawn", "more"):
        numbers = complete({p.stem for p in (work / folder).glob("*.tsv")})
        pairs = sorted({(p.seed, p.later) for arm in ARMS for n in numbers for p in read(work / folder / f"{arm}.{n}.tsv")})
        (work / "verify" / f"{folder}.pairs").write_text("".join(f"{seed}\t{later}\n" for seed, later in pairs), encoding="utf-8")
        out[folder] = len(pairs)
    return out


def verdicts(lines: list[str]) -> dict[tuple[str, str], str]:
    """What is left of each claim when the kernel has seen the proofs."""
    out = {}
    for line in lines:
        seed, later, state, older, older_of_later, simp = line.split("\t")
        out[seed, later] = (NO_PROOF if state != "proved" else "one step" if older else "simp" if simp
                            else "later theorem in one step" if older_of_later else "hit")
    return out


def third_look(p: Proof, verdict: dict[tuple[str, str], str]) -> Proof:
    """A seed that hits has to have a proof."""
    return p if p.state != "hit" else replace(p, state=verdict[p.seed, p.later])


def further_hits() -> dict:
    """The names of the further seeds that hit, for the kernel to check the seeds themselves."""
    work = work_dir()
    verdict = verdicts((work / "verify" / "more.tsv").read_text(encoding="utf-8").splitlines())
    names = sorted({seed for (seed, _later), state in verdict.items() if state == "hit"})
    (work / "verify" / "more.hits").write_text("".join(f"{name}\n" for name in names), encoding="utf-8")
    return {"seeds that hit": len(names)}


def further() -> dict:
    """The draws that do not count for H21: how many seeds, and how many hits with a proof."""
    work = work_dir()
    folder = work / "more"
    numbers = complete({p.stem for p in folder.glob("*.tsv")})
    verdict = verdicts((work / "verify" / "more.tsv").read_text(encoding="utf-8").splitlines())
    checked, bad = refused((work / "verify" / "more.kernel").read_text(encoding="utf-8").splitlines())
    out: dict = {"pairs of shards": len(numbers), "seeds that the kernel saw": len(checked), "refused": len(bad)}
    for arm in ARMS:
        made = draws = 0
        for n in numbers:
            for line in (folder / f"{arm}.{n}.counts").read_text(encoding="utf-8").splitlines():
                what, k = line.split("\t")
                made += int(k) if what == "made" else 0
                draws += 0 if what.startswith("ms ") else int(k)
        hits = [p for n in numbers for p in read(folder / f"{arm}.{n}.tsv") if verdict[p.seed, p.later] == "hit" and p.seed not in bad]
        later = {p.later for p in hits}
        low, high = poisson(len(later))
        out[arm] = {"draws": draws, "seeds made": made, "seeds that hit": len({p.seed for p in hits}), "later theorems": len(later),
                    "a million draws": [round(1e6 * x / max(draws, 1), 1) for x in (low, len(later), high)]}
    (repo_root() / "docs" / "generated" / "sprint20-more.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    return out


def count() -> dict:
    """The result. Of the test half only numbers are given."""
    work = work_dir()
    drawn = work / "drawn"
    pairs = complete({p.stem for p in drawn.glob("*.tsv")})
    strict = {}
    for line in (work / "strict.tsv").read_text(encoding="utf-8").splitlines():
        seed, later, state, _older = line.split("\t")
        strict[seed, later] = state
    checked, bad = refused((work / "kernel.tsv").read_text(encoding="utf-8").splitlines())
    named = {}
    for line in (work / "tried.tsv").read_text(encoding="utf-8").splitlines():
        later, *parents = line.split("\t")
        named[later] = set(parents)
    verdict = verdicts((work / "verify" / "drawn.tsv").read_text(encoding="utf-8").splitlines())
    out: dict = {"pairs of shards": len(pairs), "arms": {}, "claimed": {}}
    found, listed = {}, {}
    for arm in ARMS:
        rows = [second_look(p, strict) for n in pairs for p in read(drawn / f"{arm}.{n}.tsv")]
        out["claimed"][arm] = len({p.later for p in rows if p.state == "hit"})
        rows = [third_look(p, verdict) for p in rows]
        counts: Counter[str] = Counter()
        for n in pairs:
            for line in (drawn / f"{arm}.{n}.counts").read_text(encoding="utf-8").splitlines():
                what, k = line.split("\t")
                counts[what] += int(k)
        hits = [p for p in rows if p.state == "hit"]
        if any(p.seed not in checked for p in hits):
            raise SystemExit("some hits have not been checked by the kernel")
        good = [p for p in hits if p.seed not in bad]
        found[arm] = {p.later for p in good}
        listed[arm] = good
        draws = sum(k for what, k in counts.items() if not what.startswith("ms "))
        low, high = poisson(len(found[arm]))
        out["arms"][arm] = {
            "draws": draws,
            "seeds made": counts["made"],
            "hours of work": round(sum(k for what, k in counts.items() if what.startswith("ms ")) / 3.6e6, 1),
            "seeds that prove a later theorem": len({p.seed for p in rows}),
            "not counted": dict(sorted(Counter(p.state for p in rows if p.state != "hit").items())),
            "refused by the kernel": len({p.seed for p in hits if p.seed in bad}),
            "seeds that hit": len({p.seed for p in good}),
            "later theorems": len(found[arm]),
            "by half": {h: sum(half(n) == h for n in found[arm]) for h in ("development", "test")},
            "different pairs of parents": len({p.parents for p in good}),
            "different first parents": len({p.parents[0] for p in good}),
            "named by the later proof": len({p.later for p in good if named.get(p.later) == set(p.parents)}),
            "a million draws": [round(1e6 * x / draws, 1) for x in (low, len(found[arm]), high)],
        }
    out |= compare(found)
    (repo_root() / "docs" / "generated" / "sprint20.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    (repo_root() / "docs" / "generated" / "sprint20.md").write_text(render(out, listed), encoding="utf-8")
    return out


def render(out: dict, listed: dict[str, list[Proof]]) -> str:
    even, used = out["arms"]["even"], out["arms"]["used"]
    verdict = "is undecided" if not out["decided"] else "holds" if all(out["holds"]) else "does not hold"
    ratio = f"{out['used'] / out['even']:.1f}" if out["even"] else "no hit in the even arm"
    lines = [
        "# Sprint 20: where should drawing start?",
        "",
        "Generated by `sh container/sprint20.sh count`. Definitions: the H21 amendment in [`PREREGISTRATION.md`](../PREREGISTRATION.md).",
        "",
        f"**H21 {verdict}.** With {used['draws']:,} draws in each arm, seeds drawn from much used theorems prove {out['used']} later theorems, "
        f"and seeds drawn evenly prove {out['even']}. {out['both']} are proved by both.",
        "",
        f"Before the kernel had seen the proofs, the count was {out['claimed']['used']} and {out['claimed']['even']}. The report says what was wrong.",
        "",
        "| prediction | asked for | found | |",
        "|---|---:|---:|---|",
        f"| later theorems, much used over even | {FACTOR:.1f} | {ratio} | {'holds' if out['holds'][0] else 'fails'} |",
        f"| p-value if both arms were as good | under {LEVEL} | {out['p']:.2g} | {'holds' if out['holds'][1] else 'fails'} |",
        "",
        "## Both arms",
        "",
        "| | even | much used |",
        "|---|---:|---:|",
    ]
    for name in ("draws", "seeds made", "hours of work", "seeds that prove a later theorem", "refused by the kernel", "seeds that hit",
                 "later theorems", "different pairs of parents", "different first parents", "named by the later proof"):
        lines.append(f"| {name} | {even[name]:,} | {used[name]:,} |")
    for h in ("development", "test"):
        lines.append(f"| later theorems, {h} half | {even['by half'][h]} | {used['by half'][h]} |")
    rate = [f"{a['a million draws'][1]} ({a['a million draws'][0]} to {a['a million draws'][2]})" for a in (even, used)]
    lines.append(f"| later theorems in a million draws, with a 95% interval | {rate[0]} | {rate[1]} |")
    lines += ["", "Hours of work are added over all threads.", "", "## Proved but not counted", "", "| why | even | much used |", "|---|---:|---:|"]
    for why in sorted({*even["not counted"], *used["not counted"]}):
        lines.append(f"| {why} | {even['not counted'].get(why, 0)} | {used['not counted'].get(why, 0)} |")
    lines += ["", "## Hits of the development half", "", "One seed is shown for each later theorem and arm.", "",
              "| later theorem | arm | rule | A | B |", "|---|---|---|---|---|"]
    shown = set()
    chosen = [(p.later, arm, p.size, p.seed, p) for arm in ARMS for p in listed[arm] if half(p.later) == "development"]
    for later, arm, _size, _seed, p in sorted(chosen, key=lambda row: row[:4]):
        if (later, arm) in shown:
            continue
        shown.add((later, arm))
        lines.append(f"| `{later}` | {'even' if arm == 'even' else 'much used'} | {p.rule} | `{p.parents[0]}` | `{p.parents[1]}` |")
    return "\n".join(lines) + "\n"


COMMANDS = {"uses": uses, "control": control, "seeds": seeds, "claims": claims, "count": count, "further-hits": further_hits, "further": further}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=list(COMMANDS))
    print(json.dumps(COMMANDS[parser.parse_args().command](), indent=2))


if __name__ == "__main__":
    main()
