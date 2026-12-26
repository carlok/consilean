"""H20: H19 with a rule for seeds that the kernel refuses. No Lean and no model calls here.

Definitions are the H20 amendment in `docs/PREREGISTRATION.md`. From the host: `sh container/sprint19.sh`.
Names of the test half are never printed or written to `docs/`.
"""

from __future__ import annotations

import argparse
import json
from collections.abc import Iterable
from pathlib import Path

from consilean.anonhash import sprint18
from consilean.anonhash.sprint16 import work_dir
from consilean.anonhash.sprint18 import AXIOMS, ENOUGH, by_half, hits, pool

MOST_REFUSED = 0.01


def refused(lines: Iterable[str]) -> tuple[set[str], set[str]]:
    """The seeds that were checked, and those among them that the kernel refused or that need another axiom."""
    checked, bad = set(), set()
    for line in lines:
        name, verdict, axioms = line.split("\t")
        checked.add(name)
        if verdict != "accepted" or not set(axioms.split()) <= AXIOMS:
            bad.add(name)
    return checked, bad


def verdicts(work: Path) -> tuple[set[str], set[str]]:
    return refused((work / "kernel.tsv").read_text(encoding="utf-8").splitlines())


def names() -> dict:
    """Every hit and every random seed, for the kernel."""
    work = work_dir()
    rows = [r.name for r in hits(work) + pool(work)]
    (work / "all.names").write_text("".join(f"{n}\n" for n in rows), encoding="utf-8")
    return {"seeds": len(rows)}


def gates() -> dict:
    """Both gates. Of the test half only the count is given."""
    work = work_dir()
    checked, bad = verdicts(work)
    found, drawn = hits(work), pool(work)
    unchecked = sum(r.name not in checked for r in found + drawn)
    lost = sum(r.name in bad for r in drawn)
    left = {h: len(rows) for h, rows in by_half([r for r in found if r.name not in bad]).items()}
    return {
        "not checked": unchecked,
        "pool": len(drawn),
        "refused in the pool": lost,
        "refused hits": sum(r.name in bad for r in found),
        "hits": left,
        "passed": not unchecked and lost <= MOST_REFUSED * len(drawn) and min(left.values()) >= ENOUGH,
    }


def sample() -> dict:
    """The others in the order of Sprint 18, without refused seeds. Writes down which seeds have no effort yet."""
    if not gates()["passed"]:
        raise SystemExit("a gate failed")
    work = work_dir()
    result = sprint18.sample(frozenset(verdicts(work)[1]))
    known = {line.split("\t")[0] for line in (work / "effort18.tsv").read_text(encoding="utf-8").splitlines()}
    missing = [n for n in (work / "scored.names").read_text(encoding="utf-8").split() if n not in known]
    (work / "missing.names").write_text("".join(f"{n}\n" for n in missing), encoding="utf-8")
    return result | {"without effort": len(missing)}


def merge() -> dict:
    """The efforts of Sprint 18 and the ones measured now, for exactly the seeds to be scored."""
    work = work_dir()
    lines = {}
    for name in ("effort18.tsv", "effort19.tsv"):
        for line in (work / name).read_text(encoding="utf-8").splitlines():
            lines[line.split("\t")[0]] = line
    scored = (work / "scored.names").read_text(encoding="utf-8").split()
    (work / "effort.tsv").write_text("".join(lines[n] + "\n" for n in scored), encoding="utf-8")
    return {"scored": len(scored)}


COMMANDS = {
    "names": names,
    "gates": gates,
    "sample": sample,
    "merge": merge,
    "settle": lambda: sprint18.settle(19),
    "final": lambda: sprint18.final(19),
    "tables": lambda: sprint18.tables(19),
}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=list(COMMANDS))
    print(json.dumps(COMMANDS[parser.parse_args().command](), indent=2))


if __name__ == "__main__":
    main()
