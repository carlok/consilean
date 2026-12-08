"""Build the pinned LeanFrontier oleans inside the Lean container.

This runs pinned corpus code only, never model-written code. It still runs in
the same container: no network, the source and Mathlib read-only. Only the
output directory is writable. Modules are compiled with plain `lean`, level by
level in import order, so no Lake, git, or fetch is involved.

Model-written files are later compiled against this output, mounted read-only.
"""

from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

from consilean.agents.sandbox import CORPUS, DEPS, IMAGE, Limits, Mount, lean_path, package_names, podman_argv
from consilean.ingest.corpus import CorpusSpec
from consilean.vendor.import_graph import IMPORT_RE, build, strip_comments

SRC = "/src"
SCRIPTS = "/build"
STAMP = "BUILD.json"
# The only `leanOptions` in the pinned lakefile.toml.
LEAN_OPTIONS = ("autoImplicit=false",)
MODULE_SECONDS = 1800


def corpus_graph(checkout: Path, namespace: str) -> dict[str, list[str]]:
    """Every module under `namespace/`, plus the root file `namespace.lean` when present."""
    graph = build(checkout, namespace)
    root_file = checkout / f"{namespace}.lean"
    if root_file.is_file():
        source = strip_comments(root_file.read_text(encoding="utf-8", errors="replace"))
        graph[namespace] = IMPORT_RE.findall(source)
    return graph


def build_levels(graph: dict[str, list[str]], namespace: str) -> list[list[str]]:
    """Modules in import order. A module's corpus imports are all in earlier levels."""
    modules = set(graph)
    deps = {module: sorted({dep for dep in graph.get(module, []) if dep in modules and dep != module}) for module in modules}
    levels: list[list[str]] = []
    done: set[str] = set()
    remaining = set(modules)
    while remaining:
        ready = sorted(module for module in remaining if all(dep in done for dep in deps[module]))
        if not ready:
            raise ValueError(f"import cycle among: {', '.join(sorted(remaining))}")
        levels.append(ready)
        done.update(ready)
        remaining.difference_update(ready)
    return levels


def module_script() -> str:
    """Compile one module, given its name. Paths follow the module name."""
    options = " ".join(f"-D {option}" for option in LEAN_OPTIONS)
    return "\n".join(
        [
            "#!/bin/sh",
            "set -eu",
            'module="$1"',
            "rel=$(printf '%s' \"$module\" | tr . /)",
            f'out="{CORPUS}/lib/lean/$rel"',
            'mkdir -p "$(dirname "$out")"',
            f'timeout --signal=KILL {MODULE_SECONDS} lean {options} -R {SRC} -o "$out.olean" -i "$out.ilean" "{SRC}/$rel.lean"',
            'echo "built $module"',
            "",
        ]
    )


def build_script(levels: list[list[str]], jobs: int) -> str:
    """Run each level with `jobs` parallel compiles. Stop at the first failure."""
    if jobs < 1:
        raise ValueError("jobs must be positive")
    lines = ["#!/bin/sh", "set -eu"]
    for index, level in enumerate(levels):
        lines.append(f"echo 'level {index}: {len(level)} modules'")
        lines.append(
            f"printf '%s\\n' {' '.join(level)} | xargs -P {jobs} -n 1 sh {SCRIPTS}/module.sh"
        )
    lines.append("")
    return "\n".join(lines)


def build_argv(checkout: Path, packages: Path, out: Path, scripts: Path, limits: Limits) -> list[str]:
    return podman_argv(
        ["sh", f"{SCRIPTS}/build.sh"],
        [
            Mount(packages, DEPS),
            Mount(checkout, SRC),
            Mount(scripts, SCRIPTS),
            Mount(out, CORPUS, read_only=False),
        ],
        limits=limits,
        env={"LEAN_PATH": lean_path(package_names(packages))},
    )


def stamp(spec: CorpusSpec, lean_version: str, modules: int) -> dict:
    """The oleans depend on the source, the compiler, and the options. Not on the rest of the image."""
    return {
        "corpus_revision": spec.revision,
        "lean_version": lean_version,
        "lean": spec.lean,
        "lean_options": list(LEAN_OPTIONS),
        "mathlib": spec.mathlib,
        "modules": modules,
    }


def is_built(out: Path, expected: dict) -> bool:
    path = out / STAMP
    if not path.is_file():
        return False
    return json.loads(path.read_text(encoding="utf-8")) == expected


def lean_version(image: str = IMAGE) -> str:
    """`lean --version` in the image. It names the release and the compiler commit."""
    result = subprocess.run(
        ["podman", "run", "--rm", "--network=none", image, "lean", "--version"],
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode != 0:
        raise SystemExit(f"no image {image}. Build it: podman build -f container/lean.Containerfile -t {image} container")
    return result.stdout.strip()


def build_corpus(
    checkout: Path,
    spec: CorpusSpec,
    graph: dict[str, list[str]],
    packages: Path,
    out: Path,
    *,
    jobs: int,
    limits: Limits,
) -> dict:
    """Build every corpus module into `out/lib/lean`. Skips when the stamp already matches."""
    levels = build_levels(graph, spec.namespace)
    modules = sum(len(level) for level in levels)
    expected = stamp(spec, lean_version(), modules)
    if is_built(out, expected):
        return expected
    if out.exists():
        shutil.rmtree(out)
    scripts = out.parent / f"{out.name}-scripts"
    if scripts.exists():
        shutil.rmtree(scripts)
    scripts.mkdir(parents=True)
    (out / "lib" / "lean").mkdir(parents=True)
    (scripts / "module.sh").write_text(module_script(), encoding="utf-8")
    (scripts / "build.sh").write_text(build_script(levels, jobs), encoding="utf-8")
    argv = build_argv(checkout.resolve(), packages.resolve(), out.resolve(), scripts.resolve(), limits)
    log = out.parent / f"{out.name}-build.log"
    with log.open("w", encoding="utf-8") as handle:
        result = subprocess.run(argv, check=False, stdout=handle, stderr=subprocess.STDOUT)
    if result.returncode != 0:
        errors = [line for line in log.read_text(encoding="utf-8").splitlines() if ": error" in line]
        detail = "\n".join(errors[:10]) or "no error line; see the log"
        raise SystemExit(f"corpus build failed with exit code {result.returncode}. Log: {log}\n{detail}")
    built = len(list((out / "lib" / "lean").rglob("*.olean")))
    if built != modules:
        raise SystemExit(f"built {built} oleans, expected {modules}")
    (out / STAMP).write_text(json.dumps(expected, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return expected
