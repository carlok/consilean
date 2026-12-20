"""H14 and H15: theorems as evidence, and links inside Mathlib's own files. No model calls.

Definitions are the amendments of 20 December 2026 in `docs/PREREGISTRATION.md`.
The commands are in `container/sprint15.sh`.
"""

from __future__ import annotations

import argparse

from consilean.anonhash import evidence, lean
from consilean.ingest.corpus import load_spec, repo_root


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("random",))
    command = parser.parse_args().command
    if not lean.in_container():
        raise SystemExit("run this through container/sprint15.sh")
    spec = load_spec(repo_root() / "corpora" / "mathlib-sprint7.toml")
    lean.require_pin(spec)
    if command == "random":
        evidence.random_run(spec.namespace)


if __name__ == "__main__":
    main()
