"""Markdown for the Sprint 11 tables."""

from __future__ import annotations

from consilean.anonhash import render, render10
from consilean.anonhash.score import CAP
from consilean.anonhash.sprint11 import LIFT, LISTED

WORD = {True: "held", False: "missed", None: "not decided"}
SIDES = (("linked", "linked by a key"), ("other", "not linked"))


def _header(title: str, meta: dict, command: str) -> list[str]:
    lines = render.header(title, {**meta, "command": f"sh container/sprint11.sh {command}", "hypothesis": "H9", "sprint": 11})
    return [*lines, f"The older library is Mathlib `{meta['older']}`, with its own Lean.", ""]


def gates(data: dict, meta: dict) -> str:
    lines = _header("Sprint 11 gates", meta, "gates")
    lines += [
        f"Run before the finder sees the older library. **{'Every gate passed.' if data['passed'] else 'A gate failed.'}**",
        "",
        "## The finder is that of Sprint 10",
        "",
        "Its output on the newer library against the files recorded in Sprint 10.",
        "",
        "| file | same bytes |",
        "|---|---|",
        *(f"| `{name}` | {'yes' if same else 'no'} |" for name, same in data["same"].items()),
        "",
        "## Planted theories on the older Lean",
        "",
        "| run | hole from | expected | found |",
        "|---|---|---|---|",
        *(f"| {r['run']} | `{r['source']}` | {r['expected']} | {r['found']} |" for r in data["planted"]),
        "",
        "## Older statements written as text and read back",
        "",
        *render10._counts("outcome", data["read_back"]),
    ]
    return "\n".join(lines) + "\n"


def foresight(data: dict, meta: dict) -> str:
    whole, point = data["all"], data["pointing"]
    low, high = data["interval"]
    ratio = "no twin among the others" if point["ratio"] is None else f"{point['ratio']:.1f}"
    lines = _header("Sprint 11 foresight", meta, "measure")
    lines += [
        "The finder ran once on the older library. Both thresholds were guesses.",
        "",
        "| | measured | prediction | result |",
        "|---|---:|---:|---|",
        f"| later twins listed as holes | {whole['listed']} of {whole['twins']}, {whole['share']:.4f} | at least {LISTED:.2f} | {WORD[data['held_listed']]} |",
        f"| how much more often a theorem with a filled hole gained a twin | {ratio} | at least {LIFT} | {WORD[data['held_pointing']]} |",
        "",
        f"95% interval for the first share, if the twins were a random sample: {low:.2f} to {high:.2f}.",
        "",
        *render10._kernel(data["check"]),
        "",
        "## Later twins by key",
        "",
        "| key | later twins | listed | filled |",
        "|---|---:|---:|---:|",
        *(f"| `{title}` | {part['twins']} | {part['listed']} | {part['filled']} |" for title, part in data["parts"].items()),
        "",
        "Twins that the newer key has and this test leaves out.",
        "",
        "| reason | " + " | ".join(f"`{title}`" for title in data["dropped"]) + " |",
        "|---|" + "---:|" * len(data["dropped"]),
    ]
    reasons = sorted({reason for dropped in data["dropped"].values() for reason in dropped})
    lines += [f"| {reason} | " + " | ".join(str(dropped.get(reason, 0)) for dropped in data["dropped"].values()) + " |" for reason in reasons]
    lines += [
        "",
        "## Why a later twin was not listed",
        "",
        "The furthest step that the translation of its source reached.",
        "",
        *render10._counts("step", whole["misses"]),
        "",
        "## Where the finder points",
        "",
        f"Older theorems tried in a linked theory pair: {point['tried']}. Left out, because such a pair already has their translation: {point['already_there']}.",
        "",
        "| theorem | count | gained a later twin | share |",
        "|---|---:|---:|---:|",
        f"| with a filled hole | {point['flagged']} | {point['flagged_gained']} | {point['flagged_share']:.4f} |",
        f"| the others | {point['others']} | {point['others_gained']} | {point['others_share']:.4f} |",
        "",
        "## Filled holes that the newer library states",
        "",
        "With or without a key entry. A new name is one that the older library does not have.",
        "",
        "| theory pair | filled | stated | stated under a new name | cannot be compared |",
        "|---|---:|---:|---:|---:|",
    ]
    for side, title in SIDES:
        c = data["came_true"]["counts"][side]
        lines.append(
            f"| {title} | {c.get('filled', 0)} | {c.get('there', 0)} | {c.get('there, under a new name', 0)} | {c.get('cannot be compared', 0)} |"
        )
    lines += ["", "## Every later twin", "", "| source | later twin | found |", "|---|---|---|"]
    lines += [f"| `{r['source']}` | `{r['target']}` | {r['found']} |" for r in whole["rows"]]
    lines += ["", "## Run", "", *render10._steps(data["steps"])]
    return "\n".join(lines) + "\n"


def came_true(data: dict, meta: dict) -> str:
    rows = data["came_true"]["rows"]
    lines = _header("Sprint 11 filled holes that Mathlib now states", meta, "measure")
    lines += [
        f"Filled holes of the older library that state a theorem of the newer one: {len(rows)}. Shown: {min(len(rows), CAP)}, new names first.",
        "",
        "| hole from | from | to | theorem now | new name |",
        "|---|---|---|---|---|",
        *(f"| `{r['source']}` | `{r['from']}` | `{r['to']}` | `{r['theorem']}` | {'yes' if r['new'] else 'no'} |" for r in rows[:CAP]),
    ]
    return "\n".join(lines) + "\n"
