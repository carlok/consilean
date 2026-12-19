"""Compile and run the Lean side. This runs inside the Sprint 7 container."""

from __future__ import annotations

import hashlib
import os
import tempfile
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


def build(root: Path, main: str, *libraries: str) -> Path:
    """Compile `lean/<main>.lean` and the files it imports to a native binary, cached by source digest."""
    sources = [root / "lean" / f"{name}.lean" for name in (*libraries, main)]
    digest = hashlib.sha256(b"\0".join(source.read_bytes() for source in sources)).hexdigest()[:16]
    out = cache_dir() / f"{main.lower()}-{digest}"
    binary = out / "program"
    if binary.is_file():
        return binary
    out.mkdir(parents=True, exist_ok=True)
    # Two containers can share a cache, so each builds in a folder of its own.
    with tempfile.TemporaryDirectory(dir=out) as folder:
        work = Path(folder)
        for source in sources:
            stem = work / source.stem
            command = ["lean", f"--root={source.parent}", "-o", f"{stem}.olean", "-c", f"{stem}.c", str(source)]
            run(f"compile-{source.stem}", command, env={"LEAN_PATH": str(work)})
        run(f"compile-c-{main}", ["leanc", "-O3", "-o", str(work / "program"), *(str(work / f"{s.stem}.c") for s in sources)])
        (work / "program").replace(binary)
    return binary


def build_hasher(root: Path) -> Path:
    return build(root, "HashMain", "AnonymousHash")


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


def threads() -> str:
    return os.environ.get("CONSILEAN_THREADS", "4")


def find_holes(
    root: Path, modules: list[str], out: Path, *, recipe: str, table: Path, hide: Path | None = None,
    key: Path | None = None, extras: Path | None = None, extra: tuple[Path, ...] = ()
) -> Step:
    """Holes between theories, from a recorded hash table. Writes `<out>.holes` and its companions.

    With `key`, the dictionary is read from that file and not learned. `extras` comes from `lean/KeyExtras.lean`."""
    binary = build(root, "Holes", "AnonymousHash")
    text = cache_dir() / f"{hashlib.sha256(recipe.encode()).hexdigest()[:16]}.recipe"
    text.write_text(recipe, encoding="utf-8")
    options = ["--recipe", str(text), "--table", str(table), "--threads", threads()]
    if hide is not None:
        options += ["--hide", str(hide)]
    if key is not None:
        options += ["--key", str(key)]
    if extras is not None:
        options += ["--extras", str(extras)]
    env = {"LEAN_PATH": lean_path(*extra), "LEAN_ABORT_ON_PANIC": "1"}
    return run("holes", [str(binary), *options, str(out), *modules], env=env)


def learn_links(
    root: Path, modules: list[str], out: Path, *, recipe: str, table: Path, key: Path, extras: Path | None = None, extra: tuple[Path, ...] = ()
) -> Step:
    """Learn entries that a key lacks. Writes `<out>.links`, `<out>.levels` and `<out>.fates`."""
    binary = build(root, "Holes", "AnonymousHash")
    text = cache_dir() / f"{hashlib.sha256(recipe.encode()).hexdigest()[:16]}.recipe"
    text.write_text(recipe, encoding="utf-8")
    options = ["--recipe", str(text), "--table", str(table), "--threads", threads(), "--key", str(key)]
    if extras is not None:
        options += ["--extras", str(extras)]
    env = {"LEAN_PATH": lean_path(*extra), "LEAN_ABORT_ON_PANIC": "1"}
    return run("learn", [str(binary), *options, "--learn", str(out), *modules], env=env)


def verify_holes(root: Path, modules: list[str], out: Path, report: Path, *, extra: tuple[Path, ...] = ()) -> Step:
    """Give every proof that `find_holes` recorded to the kernel again, in a fresh environment."""
    binary = build(root, "Holes", "AnonymousHash")
    env = {"LEAN_PATH": lean_path(*extra), "LEAN_ABORT_ON_PANIC": "1"}
    return run("verify-holes", [str(binary), "--verify", threads(), str(out), str(report), *modules], env=env)


def script(
    root: Path, name: str, out: Path, *, names: Path | None = None, label: str | None = None, env: dict[str, str] | None = None
) -> Step:
    """Run `lean/<name>.lean` over Mathlib. It writes to `out`. Runs at the same time need a label each."""
    env = {**(env or {}), "LEAN_PATH": lean_path(), "CONSILEAN_OUT": str(out)}
    if names is not None:
        env["CONSILEAN_NAMES"] = str(names)
    return run(label or name, ["lean", str(root / "lean" / f"{name}.lean")], env=env)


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


def _versions(root: Path, name: str, arguments: list[str]) -> Step:
    binary = build(root, "Holes", "AnonymousHash")
    return run(name, [str(binary), *arguments], env={"LEAN_PATH": lean_path(), "LEAN_ABORT_ON_PANIC": "1"})


def export_statements(root: Path, modules: list[str], table: Path, out: Path) -> Step:
    """Write the statement of every theorem that is not auxiliary, as text that another version of Lean can read."""
    return _versions(root, "export-statements", ["--export", str(table), str(out), *modules])


def export_holes(root: Path, holes: Path, out: Path) -> Step:
    """The same for the holes in the `.olean` that `find_holes` writes."""
    return _versions(root, "export-holes", ["--export-holes", str(holes), str(out)])


def compare_versions(root: Path, modules: list[str], out: Path, *, recipe: str, table: Path, older: Path, files: list[Path]) -> Step:
    """Look up exported statements in this library. `older` is the hash table of the version they come from.

    Writes `<out>.old`, one row per statement, and `<out>.new`, one row per theorem of this library.
    """
    text = cache_dir() / f"{hashlib.sha256(recipe.encode()).hexdigest()[:16]}.recipe"
    text.write_text(recipe, encoding="utf-8")
    return _versions(
        root, "compare", ["--compare", str(text), str(table), str(older), threads(), str(out), ",".join(map(str, files)), *modules]
    )
