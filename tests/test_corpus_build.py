"""The container build of the pinned corpus: import order, scripts, mounts, and the stamp."""

import json
import subprocess
from pathlib import Path

import pytest

from consilean.agents.cli import corpus_dir, main
from consilean.agents.corpus_build import (
    STAMP,
    build_argv,
    build_levels,
    build_script,
    corpus_graph,
    is_built,
    module_script,
)
from consilean.agents.sandbox import Limits, Mount, lean_path, mathlib_packages, package_names, podman_argv
from consilean.ingest.corpus import repo_root

ROOT = repo_root()
CORPUS = corpus_dir(ROOT)


def test_levels_follow_imports() -> None:
    graph = {
        "N.C": ["N.B", "Mathlib.Tactic"],
        "N.B": ["N.A"],
        "N.A": ["Mathlib"],
        "N.D": ["N.A"],
    }
    assert build_levels(graph, "N") == [["N.A"], ["N.B", "N.D"], ["N.C"]]


def test_root_file_is_built_last(tmp_path: Path) -> None:
    (tmp_path / "N" / "A").mkdir(parents=True)
    (tmp_path / "N" / "A.lean").write_text("import Mathlib\n", encoding="utf-8")
    (tmp_path / "N" / "A" / "B.lean").write_text("import N.A\n", encoding="utf-8")
    (tmp_path / "N.lean").write_text("import N.A\nimport N.A.B\n", encoding="utf-8")
    graph = corpus_graph(tmp_path, "N")
    assert graph["N"] == ["N.A", "N.A.B"]
    assert build_levels(graph, "N") == [["N.A"], ["N.A.B"], ["N"]]


def test_import_cycle_is_an_error() -> None:
    with pytest.raises(ValueError, match="cycle"):
        build_levels({"N.A": ["N.B"], "N.B": ["N.A"]}, "N")


def test_scripts_compile_with_the_lakefile_option_and_stop_on_failure() -> None:
    one = module_script()
    assert "-D autoImplicit=false" in one
    assert "-R /src" in one
    assert '-o "$out.olean"' in one
    script = build_script([["N"], ["N.A", "N.B"]], jobs=3)
    assert script.splitlines()[1] == "set -eu"
    assert "printf '%s\\n' N.A N.B | xargs -P 3 -n 1 sh /build/module.sh" in script
    with pytest.raises(ValueError):
        build_script([["N"]], jobs=0)


def test_only_the_output_is_writable(tmp_path: Path) -> None:
    packages = tmp_path / "packages"
    (packages / "mathlib" / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
    argv = build_argv(tmp_path / "src", packages, tmp_path / "out", tmp_path / "scripts", Limits(seconds=60))
    assert f"--volume={packages}:/deps:ro" in argv
    assert f"--volume={tmp_path / 'src'}:/src:ro" in argv
    assert f"--volume={tmp_path / 'scripts'}:/build:ro" in argv
    assert f"--volume={tmp_path / 'out'}:/corpus:rw" in argv
    assert "--network=none" in argv
    assert "--env=LEAN_PATH=/deps/mathlib/.lake/build/lib/lean:/corpus/lib/lean" in argv


def test_stamp_must_match_exactly(tmp_path: Path) -> None:
    expected = {"corpus_revision": "abc", "modules": 2}
    assert not is_built(tmp_path, expected)
    (tmp_path / STAMP).write_text(json.dumps({"corpus_revision": "abc", "modules": 1}), encoding="utf-8")
    assert not is_built(tmp_path, expected)
    (tmp_path / STAMP).write_text(json.dumps(expected), encoding="utf-8")
    assert is_built(tmp_path, expected)


def test_setup_is_a_subcommand() -> None:
    with pytest.raises(SystemExit) as stop:
        main(["setup", "--help"])
    assert stop.value.code == 0


@pytest.mark.skipif(not (CORPUS / STAMP).is_file(), reason="run `uv run consilean-sprint3 setup` first")
def test_endpoint_module_imports_from_the_read_only_corpus(tmp_path: Path) -> None:
    packages = mathlib_packages(ROOT).resolve()
    (tmp_path / "Probe.lean").write_text(
        "import LeanFrontier.NumberTheory.MarkovTree.QuadraticResidue\n"
        "#print axioms LeanFrontier.MarkovTree.isSquare_neg_one_mod_markovNumber\n",
        encoding="utf-8",
    )
    argv = podman_argv(
        ["lean", "/work/Probe.lean"],
        [Mount(packages, "/deps"), Mount(CORPUS.resolve(), "/corpus"), Mount(tmp_path, "/work")],
        limits=Limits(seconds=600),
        env={"LEAN_PATH": lean_path(package_names(packages))},
    )
    result = subprocess.run(argv, capture_output=True, text=True, check=False)
    assert result.returncode == 0, result.stdout + result.stderr
    assert "[propext, Classical.choice, Quot.sound]" in result.stdout
