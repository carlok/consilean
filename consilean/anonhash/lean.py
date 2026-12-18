"""Compile and run the Lean side. This runs inside the Sprint 7 container."""

from __future__ import annotations

import hashlib
import os
import time
from dataclasses import dataclass
from pathlib import Path

from consilean.ingest.corpus import CorpusSpec

MATHLIB_ENV = "CONSILEAN_SPRINT7_MATHLIB"
CACHE_ENV = "CONSILEAN_SPRINT7_CACHE"
REVISION_FILE = ".consilean-revision"


@dataclass(frozen=True)
class Step:
    """One finished command: wall clock, and peak resident memory of the process."""

    name: str
    seconds: float
    peak_bytes: int


def in_container() -> bool:
    return bool(os.environ.get(MATHLIB_ENV)) and bool(os.environ.get(CACHE_ENV))


def mathlib_dir() -> Path:
    return Path(os.environ[MATHLIB_ENV])


def cache_dir() -> Path:
    return Path(os.environ[CACHE_ENV])


def require_pin(spec: CorpusSpec) -> None:
    """The volume must hold exactly the pinned commit."""
    mathlib = mathlib_dir()
    marker = mathlib / REVISION_FILE
    head = mathlib / ".git" / "HEAD"
    found = [path.read_text(encoding="utf-8").strip() if path.is_file() else "missing" for path in (marker, head)]
    if found != [spec.revision, spec.revision]:
        raise SystemExit(f"Mathlib volume is at {found}, pin is {spec.revision}. Run: sh container/sprint7.sh mathlib")


def lean_path(*extra: Path) -> str:
    """Mathlib's oleans, its packages' oleans, then extras."""
    mathlib = mathlib_dir()
    packages = sorted((mathlib / ".lake" / "packages").iterdir())
    parts = [root / ".lake" / "build" / "lib" / "lean" for root in (mathlib, *packages)]
    return ":".join(str(part) for part in [*(part for part in parts if part.is_dir()), *extra])


def run(name: str, command: list[str], *, env: dict[str, str] | None = None, cwd: Path | None = None) -> Step:
    """Run to completion. A failure stops the sprint with the program's own output."""
    started = time.monotonic()
    log = cache_dir() / f"{name}.log"
    with log.open("wb") as handle:
        pid = os.posix_spawnp(
            "env",
            ["env", f"--chdir={cwd or '/tmp'}", *command],
            {**os.environ, **(env or {})},
            file_actions=[(os.POSIX_SPAWN_DUP2, handle.fileno(), 1), (os.POSIX_SPAWN_DUP2, handle.fileno(), 2)],
        )
        _, status, usage = os.wait4(pid, 0)
    code = os.waitstatus_to_exitcode(status)
    if code != 0:
        tail = log.read_text(encoding="utf-8", errors="replace")[-3000:]
        raise RuntimeError(f"{name} exited {code}\n{tail}")
    return Step(name, time.monotonic() - started, usage.ru_maxrss * 1024)


def build_hasher(root: Path) -> Path:
    """Compile `lean/AnonymousHash.lean` to a native binary, cached by source digest."""
    source = root / "lean" / "AnonymousHash.lean"
    digest = hashlib.sha256(source.read_bytes()).hexdigest()[:16]
    out = cache_dir() / f"anonymous-hash-{digest}"
    binary = out / "anonymous-hash"
    if binary.is_file():
        return binary
    out.mkdir(parents=True, exist_ok=True)
    run("compile-lean", ["lean", f"--root={source.parent}", "-c", str(out / "AnonymousHash.c"), str(source)])
    run("compile-c", ["leanc", "-O3", "-o", str(out / "partial"), str(out / "AnonymousHash.c")])
    (out / "partial").rename(binary)
    return binary


def hash_modules(
    root: Path, modules: list[str], out: Path, *, recipe: str = "", statements: bool = False, extra: tuple[Path, ...] = ()
) -> Step:
    """One row per constant. `recipe` is the text of a recipe file.

    Constants over the step limit of a recipe are listed in `<out>.over`. A recipe that reorders
    also writes `<out>.orders` and `<out>.recursors`, and `statements` writes `<out>.statements`.
    """
    options = ["--statements"] if statements else []
    return _hasher(root, "anonymous-hash", recipe, [*options, str(out), *modules], extra)


def check_rules(root: Path, modules: list[str], names: Path, out: Path, *, recipe: str, extra: tuple[Path, ...] = ()) -> Step:
    """Ask the kernel whether the rewritten terms of the listed constants equal the originals."""
    return _hasher(root, "check-rules", recipe, ["--check", str(names), str(out), *modules], extra)


def _hasher(root: Path, name: str, recipe: str, arguments: list[str], extra: tuple[Path, ...]) -> Step:
    binary = build_hasher(root)
    digest = hashlib.sha256(recipe.encode()).hexdigest()[:16]
    path = cache_dir() / f"{digest}.recipe"
    path.write_text(recipe, encoding="utf-8")
    # By default a Lean panic prints and goes on with a default value. Here it stops the run.
    env = {"LEAN_PATH": lean_path(*extra), "LEAN_ABORT_ON_PANIC": "1"}
    return run(name, [str(binary), "--recipe", str(path), *arguments], env=env)


def script(root: Path, name: str, out: Path, *, names: Path | None = None) -> Step:
    """Run `lean/<name>.lean` over Mathlib. It writes to `out`."""
    env = {"LEAN_PATH": lean_path(), "CONSILEAN_OUT": str(out)}
    if names is not None:
        env["CONSILEAN_NAMES"] = str(names)
    return run(name, ["lean", str(root / "lean" / f"{name}.lean")], env=env)


def gold_key(root: Path, out: Path, *, source: str = "ToAdditiveKey") -> Step:
    return run(
        "to-additive-key" if source == "ToAdditiveKey" else "to-dual-key",
        ["lean", str(root / "lean" / f"{source}.lean")],
        env={"LEAN_PATH": lean_path(), "CONSILEAN_GOLD_OUT": str(out)},
    )


def compile_module(source: Path, module: str, out: Path) -> None:
    """Compile one test file to an olean under `out`."""
    out.mkdir(parents=True, exist_ok=True)
    run(
        f"compile-{module}",
        ["lean", f"--root={source.parent}", "-o", str(out / f"{module}.olean"), str(source)],
        env={"LEAN_PATH": lean_path(out)},
    )
