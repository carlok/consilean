"""Sprint 21: a search for theorems that nobody has stated. No Lean and no model calls here.

The plan is `docs/sprint-21.md`. From the host: `sh container/sprint21.sh`.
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
from consilean.anonhash.sprint16 import load, work_dir
from consilean.anonhash.sprint20 import uses

SPARED = 0.80
CHOSEN = 400
READ = 60
SEED = 21


@dataclass(frozen=True)
class Seed:
    name: str
    rule: str
    first_area: str
    second_area: str
    size: int
    digest: str
    form: str
    first: tuple[str, ...]
    second: tuple[str, ...]


def names() -> dict:
    """The theorems of the library that are neither private nor made by the system."""
    library = load(lean.cache_dir() / "h7.tsv")
    listed = sorted(n for n, c in library.items() if c.kind == "theorem" and not c.auxiliary and not n.startswith("_private."))
    (work_dir() / "theorems.names").write_text("".join(f"{n}\n" for n in listed), encoding="utf-8")
    return {"theorems": len(listed)}


def shares(forms: list[str]) -> dict:
    """How many statements pass the checks of form, and how many each fault stops."""
    found = Counter(fault for form in forms for fault in form.split("|"))
    return {"statements": len(forms), "ok": found.pop("ok", 0) / max(len(forms), 1),
            "faults": {fault: k / len(forms) for fault, k in found.most_common()}}


def form() -> dict:
    """Gate 1. The checks of form spare real theorems."""
    rows = [line.split("\t") for line in (work_dir() / "form.tsv").read_text(encoding="utf-8").splitlines()]
    out = shares([state for _, state in rows])
    return out | {"passed": out["ok"] >= SPARED}


def read(folder: Path) -> tuple[list[Seed], Counter]:
    seeds, counts = [], Counter()
    for path in sorted(folder.glob("*.tsv")):
        for line in path.read_text(encoding="utf-8").splitlines():
            name, rule, a, b, size, digest, state, first, second = line.split("\t")
            seeds.append(Seed(name, rule, a, b, int(size), digest, state, tuple(first.split("|")), tuple(second.split("|"))))
        for line in path.with_suffix(".counts").read_text(encoding="utf-8").splitlines():
            what, k = line.split("\t")
            counts[what] += int(k)
    return seeds, counts


def different(seeds: list[Seed]) -> list[Seed]:
    """Each statement once. The digest has 32 bits, so the length is asked for as well."""
    seen, out = set(), []
    for s in seeds:
        if (s.digest, s.size) not in seen:
            seen.add((s.digest, s.size))
            out.append(s)
    return out


def pilot_dir() -> Path:
    return work_dir() / os.environ["PILOT"]


def choose() -> dict:
    """A random choice of the seeds that pass the checks of form, for the slow checks of the pilot."""
    work = pilot_dir()
    passing = [s.name for s in different(read(work / "drawn")[0]) if s.form == "ok"]
    chosen = random.Random(SEED).sample(passing, min(CHOSEN, len(passing)))
    (work / "chosen").write_text("".join(f"{n}\n" for n in chosen), encoding="utf-8")
    return {"pass the checks of form": len(passing), "chosen": len(chosen)}


def sifted(path: Path) -> list[tuple[str, str, str, tuple[str, str], int]]:
    """Seed, state, what proved it, digest and size after `simp`, milliseconds. A repeat after `simp` is no longer kept."""
    out, seen = [], set()
    for line in path.read_text(encoding="utf-8").splitlines():
        name, state, by, digest, size, ms = line.split("\t")
        if state == "kept":
            state = "repeat" if (digest, size) in seen else "kept"
            seen.add((digest, size))
        out.append((name, state, by, (digest, size), int(ms)))
    return out


def pilot() -> dict:
    work = pilot_dir()
    seeds, counts = read(work / "drawn")
    rows = sifted(work / "sifted")
    ms = counts.pop("ms")
    once = different(seeds)
    out = {
        "draws": sum(counts.values()), "became": dict(counts.most_common()), "ms for a draw": ms / sum(counts.values()),
        "different": len(once), "form": shares([s.form for s in once]),
        "sifted": dict(Counter(state for _, state, *_ in rows).most_common()), "ms for a slow check": sum(r[4] for r in rows) / len(rows),
    }
    (work / "pilot.json").write_text(json.dumps(out, indent=1) + "\n", encoding="utf-8")
    return out


def sixty() -> dict:
    """The first 60 that passed everything. The order was random before the slow checks."""
    work = pilot_dir()
    kept = [name for name, state, *_ in sifted(work / "sifted") if state == "kept"][:READ]
    (work / "sixty").write_text("".join(f"{n}\n" for n in kept), encoding="utf-8")
    return {"to read": len(kept)}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    steps = {"names": names, "uses": uses, "form": form, "choose": choose, "pilot": pilot, "sixty": sixty}
    parser.add_argument("step", choices=steps)
    print(json.dumps(steps[parser.parse_args().step](), indent=1))


if __name__ == "__main__":
    main()
