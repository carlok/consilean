"""Hash Mathlib anonymously and score it against `to_additive`. No model calls.

Runs inside the Sprint 7 container. From the host: `sh container/sprint7.sh measure`.
"""

from __future__ import annotations

import argparse
import json
import resource
import time

from consilean.anonhash import lean, render
from consilean.anonhash.ceiling import ceilings
from consilean.anonhash.score import SEED, build, load_gold, load_table
from consilean.ingest.corpus import load_spec, repo_root

SMOKE_MODULE = "Mathlib.Algebra.Group.Defs"
SMOKE_PAIRS = (
    ("Mul", "Add", True),
    ("Mul.mul", "Add.add", True),
    ("Semigroup", "AddSemigroup", True),
    ("instMulNat", "instAddNat", False),
)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("smoke", "measure", "ceiling", "gates8", "measure8", "gates9", "measure9", "explore9", "gates10", "measure10", "holes10", "explore10"))
    args = parser.parse_args()
    if not lean.in_container():
        raise SystemExit("run this through container/sprint7.sh")
    spec = load_spec(repo_root() / "corpora" / "mathlib-sprint7.toml")
    lean.require_pin(spec)
    if args.command == "smoke":
        smoke()
    elif args.command == "ceiling":
        ceiling(spec)
    elif args.command in ("gates8", "measure8"):
        from consilean.anonhash import sprint8

        sprint8.write(args.command, spec)
    elif args.command in ("gates10", "measure10", "holes10", "explore10"):
        from consilean.anonhash import sprint10

        sprint10.write(args.command, spec)
    elif args.command in ("gates9", "measure9", "explore9"):
        from consilean.anonhash import sprint9

        sprint9.write(args.command, spec)
    else:
        measure(spec)


def smoke() -> None:
    """A small import, with output a person can read."""
    out = lean.cache_dir() / "smoke.tsv"
    step = lean.hash_modules(repo_root(), [SMOKE_MODULE], out)
    table = load_table(out)
    print(f"import {SMOKE_MODULE}: {len(table.name)} constants, {step.seconds:.1f} s, {step.peak_bytes / 2**30:.2f} GiB")
    failed = False
    for a, b, expected in SMOKE_PAIRS:
        left, right = table.hash[table.index[a]], table.hash[table.index[b]]
        failed |= (left == right) != expected
        verdict = "collide" if left == right else "differ"
        print(f"{a:12} {left}\n{b:12} {right}\n  {verdict}, expected to {'collide' if expected else 'differ'}")
    if failed:
        raise SystemExit("smoke test failed")


def ceiling(spec) -> None:
    """Upper bounds read off the recorded Sprint 7 hashes. Computes no hash."""
    cache = lean.cache_dir()
    data = ceilings(load_table(cache / "mathlib.tsv"), load_gold(cache / "gold.tsv"))
    meta = {"mathlib": spec.mathlib, "lean": spec.lean, "revision": spec.revision, "seed": SEED}
    (repo_root() / "docs" / "generated" / "sprint8-ceiling.md").write_text(render.ceiling(data, meta), encoding="utf-8")
    print("wrote docs/generated/sprint8-ceiling.md")


def measure(spec) -> None:
    root = repo_root()
    hashes = lean.cache_dir() / "mathlib.tsv"
    gold = lean.cache_dir() / "gold.tsv"
    steps = [
        lean.gold_key(root, gold),
        lean.hash_modules(root, [spec.namespace], hashes),
    ]
    started = time.monotonic()
    report = build(load_table(hashes), load_gold(gold))
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024
    steps.append(lean.Step("score", time.monotonic() - started, peak))
    meta = {"mathlib": spec.mathlib, "lean": spec.lean, "revision": spec.revision, "seed": SEED}
    out = root / "docs" / "generated"
    for name, text in {
        "sprint7-control.md": render.control(report, meta),
        "sprint7-classes.md": render.classes(report, meta),
        "sprint7-unlabelled.md": render.unlabelled(report, meta),
        "sprint7-missing-twins.md": render.missing_twins(report, meta),
        "sprint7-run.md": render.run_table(steps, meta),
        "sprint7-control.json": json.dumps(
            {
                "generating_command": render.GENERATING_COMMAND,
                "config": meta,
                **{key: report[key] for key in ("control", "population", "classes", "missing_twins_total")},
            },
            indent=2,
        )
        + "\n",
    }.items():
        (out / name).write_text(text, encoding="utf-8")
        print(f"wrote docs/generated/{name}")


if __name__ == "__main__":
    main()
