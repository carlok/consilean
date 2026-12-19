"""Markdown for the Sprint 12 tables."""

from __future__ import annotations

from consilean.anonhash import lean, render, render10
from consilean.anonhash.sprint12 import LATER, THRESHOLDS, TRIAL

WORD = {True: "held", False: "missed"}
YES = {True: "yes", False: "no"}


def _header(title: str, meta: dict, command: str) -> list[str]:
    return render.header(title, {**meta, "command": f"sh container/sprint12.sh {command}", "hypothesis": "H10", "sprint": 12})


def gates(data: dict, meta: dict) -> str:
    lines = _header("Sprint 12 gates", meta, "gates")
    lines += [
        f"Run before either test. **{'Every gate passed.' if data['passed'] else 'A gate failed.'}**",
        "",
        "## Without a key, the finder is that of Sprint 10",
        "",
        "| file | same bytes |",
        "|---|---|",
        *(f"| `{name}` | {YES[same]} |" for name, same in data["learned"].items()),
        "",
        "## Planted theories with swapped arguments",
        "",
        "The source is `tests/fixtures/sprint12/Swapped.lean`.",
        "",
        "| run | hole from | expected | found |",
        "|---|---|---|---|",
        *(f"| {r['run']} | `{r['source']}` | {r['expected']} | {r['found']} |" for r in data["rows"]),
        "",
    ]
    for check in data["checks"]:
        lines += [f"Run with {check['run']}. {render10._kernel(check)[0]}", ""]
    lines += [
        "## The answers do not reach the finder",
        "",
        "The same run with a key file that has no theorem entries, on the planted theories and on the trial pairs.",
        "",
        "| run | theorem entries removed | same bytes |",
        "|---|---:|---|",
        f"| planted | {data['dropped']} | {YES[all(data['same'].values())]} |",
        *(f"| `{key}` | {part['dropped']} | {YES[all(part['same'].values())]} |" for key, part in data["bare"].items()),
        "",
        "## Trials",
        "",
        f"Every run on the {TRIAL} trial pairs of a key, in order. They are not scored, and the finder changed between them.",
        "",
        "| run | key | found | filled |",
        "|---:|---|---:|---:|",
        *(f"| {i} | `{t['key']}` | {t['found']} of {t['pairs']} | {t['filled']} |" for i, t in enumerate(data["trials"], 1)),
    ]
    return "\n".join(lines) + "\n"


def tests(data: dict, meta: dict) -> str:
    later = data["later"]
    lines = _header("Sprint 12 tests", meta, "measure")
    lines += [
        f"Each test ran once. The thresholds were guesses. **H10 {WORD[data['held']]}**: it holds only if all five do.",
        "",
        "| test | measured | prediction | result |",
        "|---|---:|---:|---|",
    ]
    for key, part in data["hidden"].items():
        found, filled = THRESHOLDS[key]
        lines += [
            f"| `{key}`: hidden twins found | {part['found']} of {part['pairs']}, {part['found_share']:.4f} | at least {found:.2f} | {WORD[part['held']['found']]} |",
            f"| `{key}`: filled, of those found | {part['filled']} of {part['found']}, {part['filled_share']:.4f} | at least {filled:.2f} | {WORD[part['held']['filled']]} |",
        ]
    lines += [
        f"| later twins listed | {later['listed']} of {later['twins']}, {later['share']:.4f} | at least {LATER:.2f} | {WORD[later['held']]} |",
        "",
    ]
    for key, part in data["hidden"].items():
        lines += [
            f"## Hidden twins, `{key}`",
            "",
            f"{part['pairs']} twins drawn from {part['population']} pairs. With every theorem of the same statement and their auxiliary theorems, "
            f"{part['hidden']} theorems were hidden.",
            "",
            *render10._kernel(part["check"]),
            "",
            *render10._counts("why a twin was not found", part["misses"]),
            "",
            "Constants that stopped a translation.",
            "",
            *render10._counts("constant", {f"`{name}`": n for name, n in part["blockers"]}),
            "",
            *render10._counts("why a found twin was not filled", part["reasons"]),
            "",
        ]
    lines += [
        "## Later twins",
        "",
        f"The older library is Mathlib `{meta['older']}`, with its own Lean and its own keys.",
        "",
        "| key | later twins | listed | filled |",
        "|---|---:|---:|---:|",
        *(f"| `{key}` | {part['twins']} | {part['listed']} | {part['filled']} |" for key, part in later["parts"].items()),
        "",
    ]
    for key, check in later["checks"].items():
        lines += [f"`{key}`: {render10._kernel(check)[0]}", ""]
    lines += ["| key | source | later twin | found |", "|---|---|---|---|"]
    lines += [f"| `{key}` | `{r['source']}` | `{r['target']}` | {r['found']} |" for key, part in later["parts"].items() for r in part["rows"]]
    steps = [lean.Step(**s) for part in (*data["hidden"].values(), later) for s in part["steps"]]
    return "\n".join([*lines, "", "## Run", "", *render10._steps(steps)]) + "\n"
