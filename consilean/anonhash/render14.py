"""Markdown for the Sprint 14 tables."""

from __future__ import annotations

from collections import Counter

from consilean.anonhash import lean, render, render10
from consilean.anonhash.render12 import WORD, YES
from consilean.anonhash.sprint14 import ACCEPTED, REGENERATED, SEED


def _header(title: str, meta: dict, command: str) -> list[str]:
    return render.header(title, {**meta, "command": f"sh container/sprint14.sh {command}", "hypothesis": "H12", "seed": SEED})


def _part(part: int, whole: int) -> str:
    return f"{part} of {whole}, {part / whole:.4f}" if whole else "0 of 0"


def _kernel(check: dict) -> str:
    return (
        f"{check['declarations']} declarations, {check['filled']} of them duals under a fresh name. Refused: {len(check['refused'])}. "
        f"With an axiom their source does not use: {len(check['more_axioms'])}. With `sorryAx`: {check['sorry']}."
    )


def _failures(title: str, rows: list[dict]) -> list[str]:
    """Reasons first, then every item."""
    if not rows:
        return []
    return [
        *render10._counts(title, dict(Counter(row["reason"] for row in rows))), "",
        "| source | target | reason |", "|---|---|---|", *(f"| `{r['source']}` | `{r['target']}` | {r['reason']} |" for r in rows), "",
    ]


def gates(data: dict, meta: dict) -> str:
    links = data["development"]
    lines = _header("Sprint 14 gates", meta, "gates")
    lines += [
        f"Run before either test. **{'Every gate passed.' if data['passed'] else 'A gate failed.'}**", "",
        "## Planted cases", "", "The source is `tests/fixtures/sprint14/Dualized.lean`. In the run `alone` no theorem helps another.", "",
        "| run | case | expected | found |", "|---|---|---|---|", *(f"| {r['run']} | `{r['case']}` | {r['expected']} | {r['found']} |" for r in data["rows"]), "",
        "## Two runs agree", "", "| run | same bytes |", "|---|---|", *(f"| {name} | {YES[same]} |" for name, same in data["same"].items()), "",
        "## A second process gives every generated declaration to the kernel", "",
    ]
    for name, check in data["checks"].items():
        lines += [f"Run `{name}`.", "", _kernel(check), ""]
    lines += [
        "## Development links, in no score", "",
        f"Accepted: {links['accepted']} of {links['links']}. Pairs of theorems regenerated: {len(links['use']['regenerated'])} of {links['use']['pairs']}.", "",
        *_failures("why a development link was refused", links["refused"]),
    ]
    return "\n".join(lines).rstrip() + "\n"


def tests(data: dict, meta: dict) -> dict[str, str]:
    accept, use, shares = data["accept"], data["use"], data["shares"]
    valid = data["checks"]["main"]["passed"]
    held = {"A": (shares["A"] or 0) >= ACCEPTED, "B": valid and (shares["B"] or 0) >= REGENERATED}
    regenerated = lambda name: _part(len(use[name]["regenerated"]), use[name]["pairs"])  # noqa: E731
    taken = lambda name: _part(accept[name]["accepted"], accept[name]["links"])  # noqa: E731
    noise, holes = accept["random"], data["holes"]
    lines = _header("Sprint 14 tests", meta, "tables")
    lines += [
        "Each test ran once. The thresholds were guesses. Acceptance compares types and not values, so an accepted link can be wrong.", "",
        "| test | measured | prediction | result |", "|---|---:|---:|---|",
        f"| A: clean links that `to_dual` accepts | {taken('clean')} | at least {ACCEPTED:.2f} | {WORD[held['A']]} |",
        f"| B: pairs of theorems that `to_dual` regenerates | {regenerated('main')} | at least {REGENERATED:.2f} | {WORD[held['B']] if valid else 'void'} |", "",
        "## Controls, without a threshold", "",
        "| control | accepted | regenerated |", "|---|---:|---:|",
        f"| doubtful links | {taken('doubtful')} | {regenerated('doubtful')} |",
        f"| random links whose types match | {taken('random')} | not run |",
        f"| no learned links, pairs of test B | not run | {regenerated('none')} |",
        f"| definitions alone, pairs of test B | as test A | {regenerated('alone')} |", "",
        f"To reach {noise['links']} random links with other values, {noise['equal']} pairs with equal values were passed over. "
        f"The kernel's answers for those used: {', '.join(f'{n} {what}' for what, n in sorted(noise['values'].items()))}.", "",
        "## Links", "",
        f"The 573 links of Sprint 13 split into {', '.join(f'{n} {name}' for name, n in data['groups'].items())}. "
        f"An earlier structure had already made {accept['clean']['by_structure']} of the accepted clean links.", "",
        *_failures("why a clean link was refused", accept["clean"]["refused"]),
        *_failures("why a doubtful link was refused", accept["doubtful"]["refused"]),
        "| supporting entry | order | command |", "|---|---|---|", *(f"| `{r['source']}` | {r['order']} | {r['command']} |" for r in data["support"]), "",
        "## Theorems", "",
        *render10._counts("why a pair was not regenerated", dict(Counter(r["reason"] for r in use["main"]["failed"]))), "",
        *render10._counts("the same, for doubtful links", dict(Counter(r["reason"] for r in use["doubtful"]["failed"]))), "",
        "## Statements that the library lacks", "",
        f"The finder calls {holes['tried']} theorems holes with the clean links and did not before. `to_dual` made a dual for {len(holes['made'])} of them. Nothing says that anybody wants them.", "",
        *render10._counts("why no dual was made", holes["failed"]), "",
        "## A second process gives every generated declaration to the kernel", "",
    ]
    for name, check in data["checks"].items():
        lines += [f"Run `{name}`.", "", _kernel(check), ""]
    lines += render10._steps([lean.Step(**step) for step in data["steps"]])
    listed = _header("Sprint 14: theorems that `to_dual` regenerates", meta, "tables")
    listed += [
        "Both theorems are in Mathlib and neither has an entry. With the clean links, `to_dual` makes the second from the first. "
        "These are duplicates that were found, not new theorems. No person has reviewed the list.", "",
        "| first | second |", "|---|---|", *(f"| `{a}` | `{b}` |" for a, b in use["main"]["regenerated"]), "",
        "## Not regenerated", "", "| first | second | reason |", "|---|---|---|", *(f"| `{r['source']}` | `{r['target']}` | {r['reason']} |" for r in use["main"]["failed"]), "",
    ]
    return {"sprint14-tests.md": "\n".join(lines).rstrip() + "\n", "sprint14-regenerated.md": "\n".join(listed).rstrip() + "\n"}
