"""H19: can a score tell hits from random seeds? No Lean and no model calls here.

Definitions are the H19 amendment in `docs/PREREGISTRATION.md`. From the host: `sh container/sprint18.sh`.
Names of the test half are never printed or written to `docs/`.
"""

from __future__ import annotations

import argparse
import json
import os
import random
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

from consilean.anonhash import lean
from consilean.anonhash.score import SEED
from consilean.anonhash.seedscore import DULL, FEATURES, Seed, combined, fit, interval, rarity, share_on_top, values
from consilean.anonhash.sprint11 import statement_rows
from consilean.anonhash.sprint16 import OLDER_ENV, half, later_theorems, load, load_uses, premises, work_dir
from consilean.ingest.corpus import repo_root

LEVEL = {2: 1, 3: 2}
HALVES = ("development", "test")
ENOUGH = 30
OTHERS = 3000
SHARE = 0.50
FACTOR = 1.5
FIRST_PARENTS = 251283  # as counted by `lean/SeedsKnown.lean`
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

Stratum = tuple[int, str]


@dataclass(frozen=True)
class Row:
    """A seed: a hit, with the later theorem and the chance of a draw that starts from its first parent, or a random one."""

    name: str
    stratum: Stratum
    parents: tuple[str, ...]
    later: str | None = None
    chance: float = 0.0


def hits(work: Path) -> list[Row]:
    out = []
    for line in (work / "hits" / "hits.tsv").read_text(encoding="utf-8").splitlines():
        name, level, rule, _size, parents, later, chance = line.split("\t")
        out.append(Row(name, (int(level), rule), tuple(parents.split("|")), later, float(chance)))
    return out


def pool(work: Path) -> list[Row]:
    out = []
    for path in sorted((work / "seeds").glob("*.tsv"), key=lambda p: int(p.stem)):
        for line in path.read_text(encoding="utf-8").splitlines():
            if line:
                name, level, rule, _crossed, _a, _b, _size, parents = line.split("\t")
                out.append(Row(name, (int(level), rule), tuple(parents.split("|"))))
    return out


def tried() -> dict:
    """The later theorems whose proof uses two or three older theorems and nothing newer, with those theorems."""
    cache, older = lean.cache_dir(), Path(os.environ[OLDER_ENV])
    old, new = load(older / "h7.tsv"), load(cache / "h7.tsv")
    uses = load_uses(cache / "h17-uses.tsv")
    stated = {statement for _, statement, _ in statement_rows(older / "compared.old").values() if statement}
    lines, counts = [], Counter()
    for name in later_theorems(old, new, stated, statement_rows(older / "compared.new")):
        p = premises(name, old, new, uses)
        if not p.newer and len(p.older) in LEVEL:
            lines.append("\t".join([name, *sorted(p.older)]) + "\n")
            counts[f"{half(name)} level {LEVEL[len(p.older)]}"] += 1
    (work_dir() / "tried.tsv").write_text("".join(lines), encoding="utf-8")
    return dict(sorted(counts.items()))


def by_half(rows: list[Row]) -> dict[str, list[Row]]:
    return {h: [r for r in rows if half(r.later) == h] for h in HALVES}


def gate() -> dict:
    """Gate 1. Of the test half only the count is given."""
    work = work_dir()
    found = by_half(hits(work))
    states = Counter()
    for line in (work / "hits" / "hits.state").read_text(encoding="utf-8").splitlines():
        name, parents, state, _ = line.split("\t")
        if half(name) == "development":
            states[f"level {LEVEL[int(parents)]}: {state}"] += 1
    counts = {h: len(rows) for h, rows in found.items()}
    return {"hits": counts, "passed": min(counts.values()) >= ENOUGH, "development": dict(sorted(states.items()))}


def shares(strata: list[Stratum], total: int) -> dict[Stratum, int]:
    """`total` divided in the proportions of `strata`, by largest remainders."""
    count = Counter(strata)
    exact = {k: total * n / len(strata) for k, n in count.items()}
    out = {k: int(v) for k, v in exact.items()}
    for k in sorted(exact, key=lambda k: (out[k] - exact[k], k))[: total - sum(out.values())]:
        out[k] += 1
    return out


def choose(found: dict[str, list[Row]], drawn: list[Row], total: int, rng: random.Random) -> dict[str, list[Row]]:
    """The others of each half, none of them twice."""
    left: dict[Stratum, list[Row]] = {}
    for r in drawn:
        left.setdefault(r.stratum, []).append(r)
    for rows in left.values():
        rng.shuffle(rows)
    out = {}
    for h in HALVES:
        out[h] = []
        for stratum, n in sorted(shares([r.stratum for r in found[h]], total).items()):
            rows = left.get(stratum, [])
            if len(rows) < n:
                raise ValueError(f"{h}, {stratum}: {len(rows)} random seeds, {n} needed")
            out[h] += [rows.pop() for _ in range(n)]
    return out


def sample() -> dict:
    """Draw the others, mix them with the hits under neutral names, and keep the key apart."""
    work, rng = work_dir(), random.Random(SEED)
    proving = {line.split("\t")[0] for line in (work / "proving.tsv").read_text(encoding="utf-8").splitlines()}
    drawn = pool(work)
    found = by_half(hits(work))
    others = choose(found, [r for r in drawn if r.name not in proving], OTHERS, rng)
    names = []
    for h in HALVES:
        rows = found[h] + others[h]
        rng.shuffle(rows)
        names += [r.name for r in rows]
        blind = "".join(f"{i}\t{r.name}\t{'|'.join(r.parents)}\n" for i, r in enumerate(rows))
        key = "".join(f"{i}\t{int(r.later is not None)}\t{r.stratum[0]}\t{r.stratum[1]}\t{r.chance}\n" for i, r in enumerate(rows))
        (work / f"blind-{h}.tsv").write_text(blind, encoding="utf-8")
        (work / f"key-{h}.tsv").write_text(key, encoding="utf-8")
    (work / "scored.names").write_text("".join(f"{n}\n" for n in names), encoding="utf-8")
    return {"pool": len(drawn), "proving a later theorem": len(proving), "scored": len(names)}


def kernel() -> dict:
    """Gate 2."""
    work = work_dir()
    wanted = set((work / "scored.names").read_text(encoding="utf-8").split())
    checked, bad = set(), 0
    for line in (work / "kernel.tsv").read_text(encoding="utf-8").splitlines():
        name, verdict, axioms = line.split("\t")
        checked.add(name)
        bad += verdict != "accepted" or not set(axioms.split()) <= AXIOMS
    return {"seeds": len(wanted), "checked": len(checked & wanted), "bad": bad, "passed": wanted <= checked and not bad}


def score(h: str) -> list[dict[str, float]]:
    """The scores of one half, in the order of its blind list. Knows nothing about hits."""
    work = work_dir()
    names = (work / "theorems.names").read_text(encoding="utf-8").splitlines()
    row = {n: i for i, n in enumerate(names)}
    statements: list[set[str]] = [set() for _ in names]
    with (work / "statements.tsv").open(encoding="utf-8") as handle:
        for line in handle:
            number, constants = line.rstrip("\n").split("\t")
            statements[int(number)] = set(constants.split())
    rare = rarity(statements)
    blind = [line.split("\t") for line in (work / f"blind-{h}.tsv").read_text(encoding="utf-8").splitlines()]
    effort = {}
    for line in (work / "effort.tsv").read_text(encoding="utf-8").splitlines():
        name, _by, spent, size, constants = line.split("\t")
        effort[name] = (int(spent), int(size), tuple(constants.split()))
    seeds = []
    for number, name, parents in blind:
        spent, size, constants = effort[name]
        seeds.append(Seed(number, tuple(row[p] for p in parents.split("|")), size, spent, constants))
    needed = {p for s in seeds for p in s.parents}
    users: dict[int, set[int]] = {p: set() for p in needed}
    with (work / "proofs.tsv").open(encoding="utf-8") as handle:
        for line in handle:
            user, used = line.rstrip("\n").split("\t")
            for u in used.split():
                if int(u) in users:
                    users[int(u)].add(int(user))
    frozen = {p: frozenset(u) for p, u in users.items()}
    return [values(s, frozen, statements, rare) for s in seeds]


def key(h: str) -> list[tuple[bool, Stratum, float]]:
    out = []
    for line in (work_dir() / f"key-{h}.tsv").read_text(encoding="utf-8").splitlines():
        _number, hit, level, rule, chance = line.split("\t")
        out.append((hit == "1", (int(level), rule), float(chance)))
    return out


def judge(ranked: dict[str, list[float]], known: list[tuple[bool, Stratum, float]], together: list[bool]) -> dict:
    """The share of hits above nine tenths of the others, for each score."""
    is_hit = [k[0] for k in known]

    def share(column: list[float], stratum: Stratum | None = None) -> float:
        chosen = [stratum in (None, k[1]) for k in known]
        mine = [v for v, h, c in zip(column, is_hit, chosen, strict=True) if h and c]
        return share_on_top(mine, [v for v, h, c in zip(column, is_hit, chosen, strict=True) if not h and c])

    n = sum(is_hit)
    out = {name: share(column) for name, column in ranked.items()}
    strata = sorted({k[1] for k in known if k[0]})
    best = max(DULL, key=lambda d: out[d])
    return {
        "hits": n,
        "others": len(known) - n,
        "shares": out,
        "interval": interval(round(out["score"] * n), n),
        "best dull": best,
        "strata": {f"level {s[0]}, {s[1]}": [sum(k[0] and k[1] == s for k in known), share(ranked["score"], s)] for s in strata},
        "parents already together": [sum(t for t, h in zip(together, is_hit, strict=True) if h) / n,
                                     sum(t for t, h in zip(together, is_hit, strict=True) if not h) / (len(known) - n)],
        "holds": [out["score"] >= SHARE, out["score"] >= FACTOR * out[best]],
    }


def ranked(rows: list[dict[str, float]], model: dict) -> dict[str, list[float]]:
    return {"score": [combined(r, model) for r in rows]} | {f: [r[f] for r in rows] for f in (*FEATURES, *DULL)}


def settle() -> dict:
    """Fit the weights on the development half and write them down."""
    rows, known = score("development"), key("development")
    model = fit(rows, [k[0] for k in known])
    result = judge(ranked(rows, model), known, [r["use"] > 0 for r in rows])
    level_one = sum(k[2] for k in known if k[0] and k[1][0] == 1)
    # The chances are for a given first parent. Repeated tries are not counted, so the number may be up to eight times larger.
    result["level 1 hits in a million draws"] = 1e6 * level_one / FIRST_PARENTS
    data = {"model": model, "development": result}
    path = repo_root() / "docs" / "generated" / "sprint18-weights.json"
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    return data


def final() -> dict:
    """Score the test half, once."""
    generated = repo_root() / "docs" / "generated"
    done = generated / "sprint18-test.json"
    if done.exists():
        raise SystemExit("the test half has been scored")
    model = json.loads((generated / "sprint18-weights.json").read_text(encoding="utf-8"))["model"]
    rows = score("test")
    result = judge(ranked(rows, model), key("test"), [r["use"] > 0 for r in rows])
    done.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    return result


LABELS = {
    "score": "the score",
    "surprise": "surprise alone",
    "use": "use alone",
    "bridge": "bridge alone",
    "short": "dull: shortest statement",
    "common": "dull: most common constants",
    "popular": "dull: most used parents",
}


def render(fitted: dict, test: dict) -> str:
    dev, model = fitted["development"], fitted["model"]
    held = test["holds"]
    low, high = test["interval"]
    lines = [
        "# Sprint 18: can a score tell hits from random seeds?",
        "",
        "Generated by `sh container/sprint18.sh tables`. Definitions: the H19 amendment in [`PREREGISTRATION.md`](../PREREGISTRATION.md).",
        "",
        f"**H19 {'holds' if all(held) else 'does not hold'}.** In the test half {test['shares']['score']:.2f} of the hits score above nine tenths "
        f"of the random seeds, with a 95% interval from {low:.2f} to {high:.2f}. Chance gives {0.10:.2f}.",
        "",
        "| prediction | asked for | found | |",
        "|---|---:|---:|---|",
        f"| share of hits above nine tenths of the others | {SHARE:.2f} | {test['shares']['score']:.2f} | {'holds' if held[0] else 'fails'} |",
        f"| the same, over the best dull score ({LABELS[test['best dull']].removeprefix('dull: ')}) | {FACTOR:.1f} | "
        + (f"{test['shares']['score'] / test['shares'][test['best dull']]:.2f}" if test["shares"][test["best dull"]] else "no hit there")
        + f" | {'holds' if held[1] else 'fails'} |",
        "",
        "## Each score",
        "",
        f"| | development, {dev['hits']} hits | test, {test['hits']} hits |",
        "|---|---:|---:|",
    ]
    lines += [f"| {label} | {dev['shares'][name]:.2f} | {test['shares'][name]:.2f} |" for name, label in LABELS.items()]
    lines += ["", "## Weights", "", "Fitted on the development half, for standardised scores.", "", "| surprise | use | bridge |", "|---:|---:|---:|"]
    lines += ["| " + " | ".join(f"{w:+.2f}" for w in model["weights"]) + " |"]
    lines += ["", "## By level and rule", "", "Each hit is compared with the random seeds of its own level and rule.", ""]
    lines += ["| | development hits | share | test hits | share |", "|---|---:|---:|---:|---:|"]
    for name in sorted({*dev["strata"], *test["strata"]}):
        cells = [f"{h[name][0]} | {h[name][1]:.2f}" if name in h else "0 | " for h in (dev["strata"], test["strata"])]
        lines.append(f"| {name} | " + " | ".join(cells) + " |")
    lines += ["", "## Parents that a proof of September already uses together", "", "| | hits | others |", "|---|---:|---:|"]
    lines += [f"| {h} | {d['parents already together'][0]:.2f} | {d['parents already together'][1]:.2f} |" for h, d in (("development", dev), ("test", test))]
    lines += ["", f"A million random draws of level 1 make about {dev['level 1 hits in a million draws']:.1f} of the development hits. "
              "Repeated tries are not counted, so it may be up to eight times as many."]
    return "\n".join(lines) + "\n"


def tables() -> dict:
    generated = repo_root() / "docs" / "generated"
    fitted, test = (json.loads((generated / f"sprint18-{n}.json").read_text(encoding="utf-8")) for n in ("weights", "test"))
    (generated / "sprint18.md").write_text(render(fitted, test), encoding="utf-8")
    return {"written": "docs/generated/sprint18.md"}


COMMANDS = {"tried": tried, "gate": gate, "sample": sample, "kernel": kernel, "settle": settle, "final": final, "tables": tables}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=list(COMMANDS))
    print(json.dumps(COMMANDS[parser.parse_args().command](), indent=2))


if __name__ == "__main__":
    main()
