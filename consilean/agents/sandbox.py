"""Podman command lines for compiling untrusted Lean.

Model-written Lean can run code while it elaborates. Every such compile runs in
a container with no network, a read-only root, the corpus mounted read-only,
no capabilities, and limits on CPU, memory, processes, and wall clock.
"""

from __future__ import annotations

import os
from dataclasses import dataclass
from pathlib import Path

IMAGE = "localhost/consilean-lean:v4.34.0"
CONTAINERFILE = "container/lean.Containerfile"
MATHLIB_PACKAGES_ENV = "CONSILEAN_MATHLIB_PACKAGES"

DEPS = "/deps"
CORPUS = "/corpus"
WORK = "/work"
OUT = "/out"


@dataclass(frozen=True)
class Limits:
    cpus: int = 2
    memory: str = "8g"
    pids: int = 256
    tmpfs: str = "64m"
    seconds: int = 300


@dataclass(frozen=True)
class Mount:
    host: Path
    container: str
    read_only: bool = True

    def flag(self) -> str:
        mode = "ro" if self.read_only else "rw"
        return f"{self.host}:{self.container}:{mode}"


def podman_argv(
    command: list[str],
    mounts: list[Mount],
    *,
    limits: Limits = Limits(),
    image: str = IMAGE,
    env: dict[str, str] | None = None,
    name: str | None = None,
) -> list[str]:
    """The full `podman run` argv. The command is killed after `limits.seconds`."""
    if limits.seconds <= 0:
        raise ValueError("a compile needs a positive wall clock")
    argv = [
        "podman",
        "run",
        "--rm",
        *([f"--name={name}"] if name else []),
        "--network=none",
        "--read-only",
        "--read-only-tmpfs=false",
        f"--tmpfs=/tmp:rw,size={limits.tmpfs},mode=1777",
        "--cap-drop=ALL",
        "--security-opt=no-new-privileges",
        # The local Mathlib oleans are owner-only (mode 600). keep-id runs the
        # process as that owner, the unprivileged rootless user, not as root.
        "--userns=keep-id",
        f"--pids-limit={limits.pids}",
        f"--memory={limits.memory}",
        f"--memory-swap={limits.memory}",
        f"--cpus={limits.cpus}",
        "--workdir=/tmp",
    ]
    for mount in mounts:
        argv.append(f"--volume={mount.flag()}")
    for key, value in sorted((env or {}).items()):
        argv.append(f"--env={key}={value}")
    argv.append(image)
    argv.extend(["timeout", "--signal=KILL", str(limits.seconds), *command])
    return argv


def mathlib_packages(root: Path) -> Path:
    """The `.lake/packages` tree of the local Mathlib v4.34.0 project. Mounted read-only."""
    configured = os.environ.get(MATHLIB_PACKAGES_ENV)
    if configured:
        return Path(configured)
    return root.parent / "mathlib-v4.34.0-reuse" / ".lake" / "packages"


def package_names(packages: Path) -> list[str]:
    return sorted(path.name for path in packages.iterdir() if (path / ".lake" / "build" / "lib" / "lean").is_dir())


def lean_path(packages: list[str], *, corpus: bool = True, extra: tuple[str, ...] = ()) -> str:
    """LEAN_PATH inside the container: each package's oleans, then the corpus, then extras."""
    parts = [f"{DEPS}/{name}/.lake/build/lib/lean" for name in packages]
    if corpus:
        parts.append(f"{CORPUS}/lib/lean")
    parts.extend(extra)
    return ":".join(parts)
