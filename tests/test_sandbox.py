"""The Podman command line for untrusted Lean is locked down."""

import shutil
import subprocess
from pathlib import Path

import pytest

from consilean.agents.sandbox import (
    IMAGE,
    Limits,
    Mount,
    lean_path,
    mathlib_packages,
    package_names,
    podman_argv,
)
from consilean.ingest.corpus import repo_root

ROOT = repo_root()
PACKAGES = mathlib_packages(ROOT)


def _image_ready() -> bool:
    if shutil.which("podman") is None or not (PACKAGES / "mathlib").is_dir():
        return False
    result = subprocess.run(["podman", "image", "exists", IMAGE], capture_output=True, check=False)
    return result.returncode == 0


podman = pytest.mark.skipif(not _image_ready(), reason="Podman, the Lean image, and Mathlib v4.34.0 are local")


def _argv() -> list[str]:
    return podman_argv(
        ["lean", "/work/Bridge.lean"],
        [Mount(Path("/host/deps"), "/deps"), Mount(Path("/host/out"), "/out", read_only=False)],
        limits=Limits(cpus=2, memory="8g", pids=256, tmpfs="64m", seconds=300),
        env={"LEAN_PATH": "/deps/mathlib/.lake/build/lib/lean"},
    )


def test_podman_argv_is_locked_down() -> None:
    argv = _argv()
    image = argv.index("localhost/consilean-lean:v4.34.0")
    flags = argv[:image]
    for flag in (
        "--rm",
        "--network=none",
        "--read-only",
        "--read-only-tmpfs=false",
        "--cap-drop=ALL",
        "--security-opt=no-new-privileges",
        "--userns=keep-id",
        "--pids-limit=256",
        "--memory=8g",
        "--memory-swap=8g",
        "--cpus=2",
        "--tmpfs=/tmp:rw,size=64m,mode=1777",
    ):
        assert flag in flags
    assert "--volume=/host/deps:/deps:ro" in flags
    assert "--volume=/host/out:/out:rw" in flags
    assert "--env=LEAN_PATH=/deps/mathlib/.lake/build/lib/lean" in flags
    assert argv[image + 1 : image + 5] == ["timeout", "--signal=KILL", "300", "lean"]


def test_mounts_are_read_only_by_default() -> None:
    assert Mount(Path("/c"), "/corpus").flag() == "/c:/corpus:ro"


def test_wall_clock_is_required() -> None:
    with pytest.raises(ValueError):
        podman_argv(["lean"], [], limits=Limits(seconds=0))


def test_lean_path_lists_packages_then_corpus() -> None:
    assert lean_path(["batteries", "mathlib"], extra=("/out",)) == (
        "/deps/batteries/.lake/build/lib/lean:/deps/mathlib/.lake/build/lib/lean:/corpus/lib/lean:/out"
    )


def _run(command: list[str], work: Path, seconds: int = 600) -> subprocess.CompletedProcess[str]:
    packages = PACKAGES.resolve()
    argv = podman_argv(
        command,
        [Mount(packages, "/deps"), Mount(work.resolve(), "/work")],
        limits=Limits(seconds=seconds),
        env={"LEAN_PATH": lean_path(package_names(packages), corpus=False)},
    )
    return subprocess.run(argv, capture_output=True, text=True, check=False)


@podman
def test_seed_bridge_compiles_in_the_container(tmp_path: Path) -> None:
    source = (ROOT / "lean" / "IsSquareModEq.lean").read_text(encoding="utf-8")
    (tmp_path / "Seed.lean").write_text(
        source + "\n#print axioms isSquare_neg_one_zmod_iff_sq_modEq\n", encoding="utf-8"
    )
    result = _run(["lean", "/work/Seed.lean"], tmp_path)
    assert result.returncode == 0, result.stdout + result.stderr
    assert "[propext, Classical.choice, Quot.sound]" in result.stdout


@podman
def test_native_decide_shows_an_extra_axiom(tmp_path: Path) -> None:
    (tmp_path / "Cheat.lean").write_text(
        "import Mathlib.Data.ZMod.Basic\n"
        "theorem cheat : (2 : ZMod 3) = 2 := by native_decide\n"
        "#print axioms cheat\n",
        encoding="utf-8",
    )
    result = _run(["lean", "/work/Cheat.lean"], tmp_path)
    assert result.returncode == 0, result.stdout + result.stderr
    assert "native_decide" in result.stdout


@podman
def test_container_has_no_network_and_a_wall_clock(tmp_path: Path) -> None:
    lookup = _run(["sh", "-c", "getent hosts github.com || echo no-dns"], tmp_path, seconds=30)
    assert lookup.stdout.strip() == "no-dns"
    slow = _run(["sleep", "30"], tmp_path, seconds=2)
    assert slow.returncode == 137
