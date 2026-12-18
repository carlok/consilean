"""Markdown for the Sprint 10 tables."""

from __future__ import annotations

from consilean.anonhash import render
from consilean.anonhash.score import CAP
from consilean.anonhash.sprint10 import FILLED, FOUND, TRIED

LABELS = ("worth having", "there in another form", "trivial", "wrong theory", "unclear")
THEORIES = 40


def _header(title: str, meta: dict, command: str) -> list[str]:
    return render.header(title, {**meta, "command": f"sh container/sprint7.sh {command}", "hypothesis": "H8", "sprint": 10})


def _kernel(check: dict) -> list[str]:
    return [
        f"A second process gave all {check['declarations']} recorded declarations to the kernel again. "
        f"Refused: {len(check['refused'])}. Filled holes: {check['filled']}. "
        f"With an axiom their source does not use: {len(check['more_axioms'])}. With `sorryAx`: {check['sorry']}."
    ]


def _counts(head: str, counts: dict[str, int]) -> list[str]:
    return [f"| {head} | count |", "|---|---:|", *(f"| {key} | {n} |" for key, n in counts.items())]


def _steps(steps: list) -> list[str]:
    lines = ["Wall clock and peak resident memory, `.olean` files included. They change from run to run.", "", "| step | seconds | peak GiB |", "|---|---:|---:|"]
    return lines + [f"| {step.name} | {step.seconds:.1f} | {step.peak_bytes / 2**30:.2f} |" for step in steps]


def gates(data: dict, meta: dict) -> str:
    lines = _header("Sprint 10 gates", meta, "gates10")
    lines += [
        f"Run before any twin is hidden. **{'Every gate here passed.' if data['passed'] else 'A gate failed.'}** "
        "The renaming gate is in `tests/test_sprint10.py`. The planted theories are in `tests/fixtures/sprint10/Planted.lean`.",
        "",
        "| run | hole from | expected | found |",
        "|---|---|---|---|",
        *(f"| {r['run']} | `{r['source']}` | {r['expected']} | {r['found']} |" for r in data["rows"]),
        "",
        "## Kernel",
        "",
    ]
    for check in data["checks"]:
        lines += [f"Run with {check['run']}. {_kernel(check)[0]}", ""]
    return "\n".join(lines).rstrip() + "\n"


def hidden(data: dict, meta: dict) -> str:
    lines = _header("Sprint 10 hidden twins", meta, "measure10")
    word = {True: "held", False: "missed"}
    seen = data["recovered"]
    lines += [
        f"{data['pairs']} twins drawn from {data['population']} pairs of theorems were hidden, and the finder ran once. "
        f"With every theorem of the same statement and their auxiliary theorems, {data['hidden']} theorems were hidden.",
        "",
        "| | twins | share | prediction | result |",
        "|---|---:|---:|---:|---|",
        f"| found | {data['found']} of {data['pairs']} | {data['found_share']:.4f} | at least {FOUND:.2f} | {word[data['held_found']]} |",
        f"| found and filled | {data['filled']} of {data['found']} | {data['filled_share']:.4f} | at least {FILLED:.2f} | {word[data['held_filled']]} |",
        "",
        "The thresholds were guesses, written before any translation existed. The H7 recipe was chosen on these same pairs.",
        "",
        *_kernel(data["check"]),
        "",
        "## Twins with one H7 hash, and the rest",
        "",
        "| | twins | found |",
        "|---|---:|---:|",
        f"| one hash before hiding | {seen['pairs']} | {seen['found']} |",
        f"| different hashes | {seen['other_pairs']} | {seen['other_found']} |",
        "",
        "## Why a twin was not found",
        "",
        "The furthest step that the translation of its source reached.",
        "",
        *_counts("step", data["misses"]),
        "",
        "Constants without an entry, for the twins that stopped there. A twin can count under several.",
        "",
        *_counts("constant", {f"`{name}`": n for name, n in data["blockers"]}),
        "",
        "## Why a found twin was not filled",
        "",
        *_counts("reason", data["reasons"]),
        "",
        "## Run",
        "",
        *_steps(data["steps"]),
    ]
    return "\n".join(lines) + "\n"


def _theories(rows: list[dict]) -> list[str]:
    lines = ["| from | to | pairs read | theorems tried | filled | open |", "|---|---|---:|---:|---:|---:|"]
    return lines + [f"| `{r['from']}` | `{r['to']}` | {r['read']} | {r['sources']} | {r['filled']} | {r['open']} |" for r in rows]


def exact(data: dict[str, dict[str, int]], meta: dict) -> str:
    answers = sorted({answer for counts in data.values() for answer in counts})
    lines = _header("Sprint 10 filled holes by kind", meta, "explore10")
    lines += [
        "Exploratory: made after the library run, from its recorded files. Filled statements by what `exact?` said of them.",
        "",
        "| theory pair | filled | " + " | ".join(answers) + " |",
        "|---|---:|" + "---:|" * len(answers),
    ]
    for side, title in (("linked", "linked by `to_additive` or `to_dual`"), ("other", "not linked")):
        counts = data[side]
        lines.append(f"| {title} | {sum(counts.values())} | " + " | ".join(str(counts.get(a, 0)) for a in answers) + " |")
    return "\n".join(lines) + "\n"


def library(data: dict, meta: dict) -> dict[str, str]:
    def top(title: str) -> list[str]:
        return _header(title, meta, "holes10")

    counts, exact = data["counts"], data["exact"]
    main = top("Sprint 10 holes in Mathlib")
    main += [
        f"The finder ran on the whole library with nothing hidden. {data['statements']} different statements are holes. No threshold applies. "
        "A filled hole is a true statement the library does not have in this form. It is not new mathematics, and nobody has reviewed it.",
        "",
        "| theory pair | filled | open |",
        "|---|---:|---:|",
        f"| linked by `to_additive` or `to_dual` | {counts['linked']['filled']} | {counts['linked']['open']} |",
        f"| not linked | {counts['other']['filled']} | {counts['other']['open']} |",
        "",
        *_kernel(data["check"]),
        "",
        "## What became of the theorems tried",
        "",
        "One theorem counts once for every theory pair that fits it.",
        "",
        *_counts("outcome", data["attempts"]),
        "",
        "## `exact?`",
        "",
        f"`exact?` ran for up to 60 seconds on {exact['tried']} of the {exact['filled']} filled statements"
        + (f", drawn at random (at most {TRIED})." if exact["tried"] < exact["filled"] else ".")
        + " A statement it closes is in the library in another form.",
        "",
        *_counts("answer", exact["answers"]),
        "",
        "## Why holes stay open",
        "",
        *_counts("reason", data["reasons"]),
        "",
        "| reason | constant | holes |",
        "|---|---|---:|",
        *(f"| {reason} | `{constant}` | {n} |" for reason, constant, n in data["blockers"]),
        "",
        "## Run",
        "",
        *_steps(data["steps"]),
    ]
    theories = top("Sprint 10 theory pairs")
    theories += [f"{len(data['theories'])} theory pairs. A statement counts under every pair that gives it. The first {THEORIES} of each kind, most filled holes first.", ""]
    for title, linked in (("Not linked by a key", False), ("Linked by `to_additive` or `to_dual`", True)):
        rows = [row for row in data["theories"] if row["linked"] is linked]
        theories += [f"## {title}", "", f"Pairs: {len(rows)}.", "", *_theories(rows[:THEORIES]), ""]
    still = top("Sprint 10 open holes")
    still += [
        f"Open holes: {len(data['open'])}. Shown: {min(len(data['open']), CAP)}, by source. An open hole may be false.",
        "",
        "| source | from | to | reason | constant |",
        "|---|---|---|---|---|",
        *(f"| `{r['source']}` | `{r['from']}` | `{r['to']}` | {r['reason']} | `{r['constant']}` |" for r in data["open"][:CAP]),
    ]
    sheet = top("Sprint 10 review sheet")
    sheet += [
        f"{len(data['sheet'])} filled holes that `exact?` did not close, drawn at random. The kernel accepts a proof of each. "
        "No program and no model fills in a label. Labels: " + ", ".join(f"*{label}*" for label in LABELS) + ".",
        "",
        "| # | label | from | to | theorem of the library | missing statement |",
        "|---:|---|---|---|---|---|",
        *(
            f"| {i} | | `{r['from']}` | `{r['to']}` | {render._code(r['signature'])} | {render._code(r['statement'])} |"
            for i, r in enumerate(data["sheet"], 1)
        ),
    ]
    return {
        name: "\n".join(lines).rstrip() + "\n"
        for name, lines in (
            ("sprint10-library.md", main),
            ("sprint10-theories.md", theories),
            ("sprint10-open.md", still),
            ("sprint10-review.md", sheet),
        )
    }
