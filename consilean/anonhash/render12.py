"""Markdown for the Sprint 12 tables."""

from __future__ import annotations

from consilean.anonhash import lean, render, render10
from consilean.anonhash.sprint12 import LATER, THRESHOLDS, TRIAL

WORD = {True: "held", False: "missed"}
MODULES = 25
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
    lines = _header("Sprint 12 tests", meta, "later")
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


OUTCOMES = {
    "no entry": "a constant has no way to be translated",
    "not a statement": "the kernel refused the translation",
    "unchanged": "the older key changes nothing in the statement",
    "hole": "the translation is another statement",
    "known": "the translation is another theorem",
}


def missed(data: dict[str, list[dict]], meta: dict) -> str:
    rows = [(key, row) for key, part in data.items() for row in part]
    counts = {title: sum(row["outcome"] == name for _, row in rows) for name, title in OUTCOMES.items()}
    late = sum(row["later_entry"] for _, row in rows)
    lines = _header("Sprint 12 later twins that were not listed", meta, "tables")
    lines += [
        "Exploratory: made after the second test, from its recorded files.",
        "",
        *render10._counts("what stopped the translation", {title: n for title, n in counts.items() if n}),
        "",
        f"Stopped at a constant that has no entry in the older key and has one in the newer: {late} of {counts[OUTCOMES['no entry']]}.",
        "",
        "| key | source | later twin | stopped by | entry came later |",
        "|---|---|---|---|---|",
    ]
    for key, row in rows:
        detail = f"`{row['detail']}`" if row["outcome"] == "no entry" else row["detail"] if row["outcome"] == "not a statement" else OUTCOMES[row["outcome"]]
        lines.append(f"| `{key}` | `{row['source']}` | `{row['target']}` | {detail} | {'yes' if row['later_entry'] else ''} |")
    return "\n".join(lines) + "\n"


def library(data: dict[str, dict], meta: dict) -> dict[str, str]:
    """The main table, and for each key the list by module and the review sheet."""
    main = _header("Sprint 12 holes in Mathlib", meta, "library")
    main += [
        "The finder ran on the whole library with nothing hidden, once for each key. No threshold applies. "
        "A filled hole is a true statement the library does not have in this form. It is not new mathematics, and nobody has reviewed it.",
        "",
        "| key | statements | filled | open |",
        "|---|---:|---:|---:|",
        *(f"| `{key}` | {part['statements']} | {part['filled']} | {part['open']} |" for key, part in data.items()),
        "",
    ]
    files = {}
    for key, part in data.items():
        exact = part["exact"]
        main += [
            f"## `{key}`",
            "",
            *render10._kernel(part["check"]),
            "",
            *render10._counts("what became of the theorems that the key changes", part["attempts"]),
            "",
            f"`exact?` ran for up to 60 seconds on {exact['tried']} of the {part['filled']} filled statements"
            + (", drawn at random." if exact["tried"] < part["filled"] else ".")
            + " A statement it closes is in the library in another form.",
            "",
            *render10._counts("answer of `exact?`", exact["answers"]),
            "",
            *render10._counts("why holes stay open", part["reasons"]),
            "",
            "| reason | constant | holes |",
            "|---|---|---:|",
            *(f"| {reason} | `{constant}` | {n} |" for reason, constant, n in part["blockers"]),
            "",
            "| module | filled holes |",
            "|---|---:|",
            *(f"| `{name}` | {len(sources)} |" for name, sources in part["modules"][:MODULES]),
            "",
        ]
        short = key.removeprefix("to_")
        listed = _header(f"Sprint 12 filled holes by module, {key}", meta, "library")
        listed += [f"Every theorem with a filled hole: {part['filled']}, in {len(part['modules'])} modules. Modules with the most come first.", ""]
        for name, sources in part["modules"]:
            listed += [f"`{name}` ({len(sources)}): " + ", ".join(f"`{source}`" for source in sources), ""]
        sheet = _header(f"Sprint 12 review sheet, {key}", meta, "library")
        sheet += [
            f"{len(part['sheet'])} filled holes that `exact?` did not close, drawn at random. The kernel accepts a proof of each. "
            "No program and no model fills in a label. Labels: " + ", ".join(f"*{label}*" for label in render10.LABELS) + ".",
            "",
            "| # | label | source | theorem of the library | missing statement |",
            "|---:|---|---|---|---|",
            *(
                f"| {i} | | `{r['source']}` | {render._code(r['signature'])} | {render._code(r['statement'])} |"
                for i, r in enumerate(part["sheet"], 1)
            ),
        ]
        files[f"sprint12-filled-{short}.md"], files[f"sprint12-review-{short}.md"] = listed, sheet
    steps = [lean.Step(**s) for part in data.values() for s in part["steps"]]
    files["sprint12-library.md"] = [*main, "## Run", "", *render10._steps(steps)]
    return {name: "\n".join(lines).rstrip() + "\n" for name, lines in files.items()}
