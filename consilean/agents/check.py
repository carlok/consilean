"""Check one model-written Lean file against the pinned corpus.

Three containers, each locked down as in `sandbox.py`:

1. compile: `lean` on the file. Model code may run here. Its output is shown
   to the model and never trusted for axioms.
2. replay: `leanchecker` re-adds every declaration of the compiled module
   through the kernel, on top of its imports. A forged olean fails here.
3. facts: `consilean-check` reads the compiled module and prints facts as JSON.

Steps 2 and 3 see the compiled module read-only. The verdict is `rules.py`.
"""

from __future__ import annotations

import json
import shutil
import subprocess
import tempfile
import uuid
from dataclasses import dataclass, field
from pathlib import Path

from consilean.agents.sandbox import (
    CORPUS,
    DEPS,
    IMAGE,
    OUT,
    WORK,
    Limits,
    Mount,
    lean_path,
    package_names,
    podman_argv,
)

BRIDGE_MODULE = "ConsileanBridge"
KILLED = 137
MESSAGE_CHARS = 500
MAX_MESSAGES = 40
FACTS_BYTES = 1_000_000
OLEAN_BYTES = 64 * 1024 * 1024


@dataclass(frozen=True)
class CheckJob:
    left: str
    right: str


@dataclass
class CheckRun:
    compiled: bool
    killed: bool = False
    messages: list[dict] = field(default_factory=list)
    replay_ok: bool | None = None
    replay_detail: str = ""
    facts: dict | None = None
    error: str | None = None


class PodmanSandbox:
    """Runs the three steps. `packages` and `corpus` are mounted read-only."""

    def __init__(self, packages: Path, corpus: Path, *, limits: Limits = Limits(), image: str = IMAGE, scratch: Path | None = None):
        self.packages = packages.resolve()
        self.corpus = corpus.resolve()
        self.limits = limits
        self.image = image
        self.scratch = scratch
        self.lean_path = lean_path(package_names(self.packages))

    def check(self, source: str, job: CheckJob) -> CheckRun:
        base = Path(tempfile.mkdtemp(prefix="consilean-check-", dir=self.scratch))
        try:
            return self._check(base, source, job)
        finally:
            shutil.rmtree(base, ignore_errors=True)

    def _check(self, base: Path, source: str, job: CheckJob) -> CheckRun:
        work = base / "work"
        out = base / "out"
        work.mkdir()
        out.mkdir()
        (work / f"{BRIDGE_MODULE}.lean").write_text(source, encoding="utf-8")
        compile_ = self._run(
            [
                "lean",
                "--json",
                f"--root={WORK}",
                f"--o={OUT}/{BRIDGE_MODULE}.olean",
                f"--i={OUT}/{BRIDGE_MODULE}.ilean",
                f"{WORK}/{BRIDGE_MODULE}.lean",
            ],
            work,
            out,
            out_writable=True,
        )
        run = CheckRun(compiled=compile_.returncode == 0, killed=compile_.returncode == KILLED)
        run.messages = parse_messages(compile_.stdout)
        olean = out / f"{BRIDGE_MODULE}.olean"
        if not run.compiled or not olean.is_file() or olean.is_symlink():
            run.compiled = False
            return run
        if olean.stat().st_size > OLEAN_BYTES:
            run.error = f"compiled module is larger than {OLEAN_BYTES} bytes"
            return run
        # Model code could write anything into `out`. Only the module's own files go on.
        checked = base / "checked"
        checked.mkdir()
        shutil.copyfile(olean, checked / olean.name)
        run_out = checked
        replay = self._run(["leanchecker", BRIDGE_MODULE], work, run_out)
        run.replay_ok = replay.returncode == 0
        run.replay_detail = _tail(replay.stderr or replay.stdout)
        if not run.replay_ok:
            return run
        facts = self._run(["consilean-check", BRIDGE_MODULE, job.left, job.right], work, run_out)
        if facts.returncode != 0:
            run.error = f"consilean-check exited {facts.returncode}: {_tail(facts.stdout + facts.stderr)}"
            return run
        run.facts = parse_facts(facts.stdout)
        if run.facts is None:
            run.error = "consilean-check printed no JSON object"
        return run

    def _run(self, command: list[str], work: Path, out: Path, *, out_writable: bool = False) -> subprocess.CompletedProcess[str]:
        name = f"consilean-{uuid.uuid4().hex[:12]}"
        argv = podman_argv(
            command,
            [
                Mount(self.packages, DEPS),
                Mount(self.corpus, CORPUS),
                Mount(work, WORK),
                Mount(out, OUT, read_only=not out_writable),
            ],
            limits=self.limits,
            image=self.image,
            env={"LEAN_PATH": f"{self.lean_path}:{OUT}"},
            name=name,
        )
        try:
            return subprocess.run(argv, capture_output=True, text=True, check=False, timeout=self.limits.seconds + 60)
        except subprocess.TimeoutExpired:
            subprocess.run(["podman", "kill", name], capture_output=True, check=False)
            return subprocess.CompletedProcess(argv, KILLED, "", "killed by the host wall clock")


def parse_messages(stdout: str) -> list[dict]:
    """`lean --json` prints one message object per line. Keep severity, line, and text."""
    messages = []
    for line in stdout.splitlines():
        try:
            item = json.loads(line)
        except json.JSONDecodeError:
            continue
        if not isinstance(item, dict) or "severity" not in item:
            continue
        pos = item.get("pos") or {}
        messages.append(
            {
                "severity": str(item.get("severity")),
                "line": pos.get("line") if isinstance(pos, dict) else None,
                "text": str(item.get("data", ""))[:MESSAGE_CHARS],
            }
        )
    return messages[:MAX_MESSAGES]


def parse_facts(stdout: str) -> dict | None:
    """The last non-empty stdout line is the facts object. Anything else is ignored."""
    if len(stdout.encode()) > FACTS_BYTES:
        return None
    lines = [line for line in stdout.splitlines() if line.strip()]
    if not lines:
        return None
    try:
        facts = json.loads(lines[-1])
    except json.JSONDecodeError:
        return None
    return facts if isinstance(facts, dict) else None


def _tail(text: str, chars: int = 600) -> str:
    return text.strip()[-chars:]
