"""H17, gate 1: how many later theorems are within reach of three combinations. No model calls.

Definitions are the H17 amendment in `docs/PREREGISTRATION.md`. From the host:
`sh container/sprint16.sh reach`. Names of the test half are never printed or written to `docs/`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import random
from collections import Counter
from dataclasses import asdict, dataclass
from pathlib import Path

from consilean.anonhash import lean
from consilean.anonhash.score import HASH_COLUMNS, SEED, _rows
from consilean.anonhash.sprint11 import statement_rows
from consilean.ingest.corpus import repo_root

OLDER_ENV = "CONSILEAN_SPRINT11_OLDER"
WORK_ENV = "CONSILEAN_SPRINT16_WORK"
MOST = 4
ENOUGH = 100
EXAMPLES = 12


@dataclass(frozen=True)
class Constant:
    module: str
    kind: str
    auxiliary: bool


@dataclass(frozen=True)
class Premises:
    """What a proof uses: older theorems, those in `Init` among them, and newer constants."""

    older: frozenset[str]
    glue: frozenset[str]
    newer: frozenset[str]


Library = dict[str, Constant]
Uses = dict[str, tuple[list[str], list[str]]]


def load(path: Path) -> Library:
    return {
        name: Constant(module, kind, auxiliary == "1")
        for name, module, kind, _projection, auxiliary, _size, _digest, _deps in _rows(path, HASH_COLUMNS)
    }


def load_uses(path: Path) -> Uses:
    """Name to the constants of its type and of its value, for the constants the older library lacks."""
    uses = {}
    with path.open(encoding="utf-8", newline="\n") as handle:
        for line in handle:
            name, *cells = line.rstrip("\n").split("\t")
            cut = cells.index("")
            uses[name] = (cells[:cut], cells[cut + 1 :])
    return uses


def half(name: str) -> str:
    return "test" if int(hashlib.sha256(name.encode()).hexdigest()[0], 16) % 2 else "development"


def later_theorems(old: Library, new: Library, stated: set[str], here: dict[str, tuple]) -> list[str]:
    """`here` has the statement of every newer theorem and the first constant the older library lacks."""
    out = []
    for name, (statement, unknown) in here.items():
        constant = new[name]
        in_mathlib = constant.module.split(".")[0] == "Mathlib"
        if constant.kind != "theorem" or constant.auxiliary or not in_mathlib or name.startswith("_private."):
            continue
        if name not in old and not unknown and statement not in stated:
            out.append(name)
    return sorted(out)


def made_from(old: Library, name: str) -> str | None:
    """The declaration that an auxiliary constant was made from."""
    while name not in old or old[name].auxiliary:
        name, dot, _ = name.rpartition(".")
        if not dot:
            return None
    return name


def premises(name: str, old: Library, new: Library, uses: Uses, *, through: bool = False) -> Premises:
    """What the proof of `name` uses. With `through`, a newer theorem is replaced by its own proof too."""
    older, glue, newer, seen = set(), set(), set(), {name}
    todo = list(uses[name][1])
    while todo:
        used = todo.pop()
        if used in seen:
            continue
        seen.add(used)
        if used in old:
            if old[used].kind != "theorem":
                continue
            source = made_from(old, used)
            if source is not None and old[source].kind == "theorem":
                (glue if old[source].module.split(".")[0] == "Init" else older).add(source)
        elif new[used].auxiliary:
            todo += uses[used][0] + uses[used][1]
        elif through and new[used].kind == "theorem":
            todo += uses[used][1]
        else:
            newer.add(used)
    return Premises(frozenset(older), frozenset(glue), frozenset(newer))


def work_dir() -> Path:
    return Path(os.environ[WORK_ENV])


def compiled(root: Path, *modules: str) -> Path:
    """The files of `lean/` that a driver imports, compiled for the Lean of this container."""
    out = work_dir() / f"modules-{os.environ['CONSILEAN_SIDE']}"
    for module in modules:
        source, made = root / "lean" / f"{module}.lean", out / f"{module}.olean"
        if not made.is_file() or made.stat().st_mtime < source.stat().st_mtime:
            lean.compile_module(source, module, out)
    return out


def drive(name: str, out: Path, *, names: Path, modules: tuple[str, ...], env: dict[str, str] | None = None) -> lean.Step:
    """Run a driver of `lean/` that imports some of our own files."""
    root = repo_root()
    path = lean.lean_path(compiled(root, *modules))
    given = {**(env or {}), "LEAN_PATH": path, "CONSILEAN_OUT": str(out), "CONSILEAN_NAMES": str(names)}
    return lean.run(f"h17-{name}", ["lean", str(root / "lean" / f"{name}.lean")], env=given)


def later() -> dict:
    """On the newer library: the statements of the later theorems, as text for the older Lean."""
    work, older = work_dir(), Path(os.environ[OLDER_ENV])
    old, new = load(older / "h7.tsv"), load(lean.cache_dir() / "h7.tsv")
    stated = {statement for _, statement, _ in statement_rows(older / "compared.old").values() if statement}
    names = later_theorems(old, new, stated, statement_rows(older / "compared.new"))
    (work / "later.names").write_text("".join(f"{name}\n" for name in names), encoding="utf-8")
    listed = [n for n, c in old.items() if c.kind == "theorem" and not c.auxiliary and not n.startswith("_private.")]
    (work / "theorems.names").write_text("".join(f"{name}\n" for name in sorted(listed)), encoding="utf-8")
    step = drive("SeedsLater", work / "later.txt", names=work / "later.names", modules=("AnonymousHash", "Holes"))
    return {"later": len(names), "theorems": len(listed), "step": asdict(step)}


def count(found: dict[str, Premises]) -> dict:
    """The gate and the counts that are reported with it."""
    settled = {name: p for name, p in found.items() if not p.newer}
    sizes = Counter(len(p.older) for p in settled.values())
    return {
        "later": len(found),
        "newer": len(found) - len(settled),
        "within": sum(1 <= len(p.older) <= MOST for p in settled.values()),
        "within_with_init": sum(1 <= len(p.older | p.glue) <= MOST for p in settled.values()),
        "none": sizes[0],
        "sizes": {str(size): sizes[size] for size in sorted(sizes)},
    }


def reach() -> dict:
    root, cache, older = repo_root(), lean.cache_dir(), Path(os.environ[OLDER_ENV])
    old, new = load(older / "h7.tsv"), load(cache / "h7.tsv")
    names = cache / "h17-older-names.txt"
    names.write_text("".join(f"{name}\n" for name in sorted(old)), encoding="utf-8")
    out = cache / "h17-uses.tsv"
    step = lean.script(root, "Reach", out, names=names, label="reach")
    uses = load_uses(out)
    stated = {statement for _, statement, _ in statement_rows(older / "compared.old").values() if statement}
    later = later_theorems(old, new, stated, statement_rows(older / "compared.new"))
    found = {name: premises(name, old, new, uses) for name in later}
    through = {name: premises(name, old, new, uses, through=True) for name in later}
    halves = {h: count({name: p for name, p in found.items() if half(name) == h}) for h in ("development", "test")}
    within = [name for name, p in found.items() if half(name) == "development" and not p.newer and 1 <= len(p.older) <= MOST]
    examples = random.Random(SEED).sample(within, min(EXAMPLES, len(within)))
    total = count(found)
    return {
        "all": total,
        "through": count(through),
        "halves": halves,
        "passed": total["within"] >= ENOUGH,
        "examples": [{"name": name, "premises": sorted(found[name].older)} for name in sorted(examples)],
        "step": asdict(step),
    }


def render(data: dict) -> str:
    total, through = data["all"], data["through"]
    sizes = {int(k): v for k, v in total["sizes"].items()}
    lines = [
        "# Sprint 16, gate 1: reach",
        "",
        "Generated by `sh container/sprint16.sh reach`. Definitions: the H17 amendment in [`PREREGISTRATION.md`](../PREREGISTRATION.md).",
        "",
        f"A later theorem is within reach when its proof uses one to {MOST} theorems of the September library and nothing newer. "
        f"The gate asks for at least {ENOUGH}: **{total['within']}** are, so it {'passed' if data['passed'] else 'failed'}.",
        "",
        "| | direct proof | newer theorems replaced by their proofs |",
        "|---|---:|---:|",
    ]
    rows = [
        ("later theorems", "later"),
        ("the proof uses something newer", "newer"),
        ("within reach", "within"),
        ("within reach, when `Init` theorems count too", "within_with_init"),
        ("no counted theorem at all", "none"),
    ]
    lines += [f"| {label} | {total[key]} | {through[key]} |" for label, key in rows]
    lines += ["", "| half | later theorems | within reach |", "|---|---:|---:|"]
    lines += [f"| {name} | {c['later']} | {c['within']} |" for name, c in data["halves"].items()]
    lines += ["", "## Theorems used, where nothing is newer", "", "| older theorems | later theorems |", "|---|---:|"]
    lines += [f"| {size} | {sizes.get(size, 0)} |" for size in range(10)]
    lines += [f"| 10 or more | {sum(v for k, v in sizes.items() if k >= 10)} |"]
    lines += ["", "## Examples within reach", "", "Drawn at random from the development half.", "", "| later theorem | uses |", "|---|---|"]
    lines += [f"| `{e['name']}` | {', '.join(f'`{p}`' for p in e['premises'])} |" for e in data["examples"]]
    return "\n".join(lines) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["reach", "later"])
    command = parser.parse_args().command
    if command != "reach":
        print(json.dumps({"later": later}[command]()))
        return
    data = reach()
    generated = repo_root() / "docs" / "generated"
    (generated / "sprint16-reach.json").write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    (generated / "sprint16-reach.md").write_text(render(data), encoding="utf-8")
    print(json.dumps({key: data[key] for key in ("all", "through", "halves", "passed", "step")}))


if __name__ == "__main__":
    main()
