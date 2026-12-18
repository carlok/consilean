"""Markdown for the Sprint 8 tables."""

from __future__ import annotations

from consilean.anonhash import render
from consilean.anonhash.score import CAP
from consilean.anonhash.sprint8 import CHANCE, RECALL, RECIPE

GATES_COMMAND = "sh container/sprint7.sh gates8"
MEASURE_COMMAND = "sh container/sprint7.sh measure8"


def _meta(meta: dict, command: str) -> dict:
    return {**meta, "command": command, "hypothesis": "H6", "sprint": 8}


def _recipe(recipe: str) -> str:
    return f"`{recipe}`" if recipe else "empty (H5)"


def _soundness(data: dict) -> list[str]:
    lines = ["| kernel verdict | declarations |", "|---|---:|"]
    lines += [f"| {verdict} | {count} |" for verdict, count in data["verdicts"].items()]
    lines += ["", f"Checked: {data['checked']}. Rejected: {len(data['rejected'])}. Undecided: {len(data['undecided'])}."]
    for label in ("rejected", "undecided"):
        if data[label]:
            lines += ["", f"First {label}, at most 20:", "", *(f"- `{name}`" for name in data[label][:20])]
    return lines


def gates(data: dict, meta: dict) -> str:
    lines = render.header("Sprint 8 gates", _meta(meta, GATES_COMMAND))
    lines += [
        f"Recipe `{RECIPE}`. Run before any gold pair is scored. **{'Every gate here passed.' if data['passed'] else 'A gate failed.'}** "
        "The renaming gate is in `tests/test_sprint8.py`.",
        "",
        f"Empty recipe: the table is {'byte-identical to' if data['empty_recipe_identical'] else 'different from'} the H5 table.",
        "",
        "| left | right | expected | found |",
        "|---|---|---|---|",
    ]
    word = {True: "collide", False: "differ"}
    lines += [f"| `{p['left']}` | `{p['right']}` | {word[p['expected']]} | {word[p['collide']]} |" for p in data["pairs"]]
    lines += ["", "## Soundness", "", "A random sample of non-auxiliary declarations, original terms against rewritten terms.", ""]
    return "\n".join([*lines, *_soundness(data["soundness"])]) + "\n"


def _share(value: float | None) -> str:
    return "" if value is None else f"{value:.4f}"


def control(data: dict, meta: dict) -> str:
    main = data["recipes"][-1]
    lines = render.header("Sprint 8 control", meta)
    lines += [
        f"Prediction: exact-collision recall on non-reorder pairs at least {RECALL:.2f}, chance rate at most {CHANCE}, and no pair "
        f"gained by a rewriting the kernel rejects. **The prediction {'held' if data['held'] else 'missed'}.**",
        "",
        "The rules were chosen after looking at the H5 misses on these same pairs, so this test is not blind.",
        "",
        "| recipe | pairs | recovered | recall | reorder pairs | reorder recovered | chance rate | over budget |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    lines += [
        f"| {_recipe(r['recipe'])} | {r['pairs']} | {r['recovered']} | {_share(r['recall'])} | {r['reorder_pairs']} "
        f"| {r['reorder_recovered']} | {_share(r['chance'])} | {r['over']} |"
        for r in data["recipes"]
    ]
    without = [r["recall"] for r in data["recipes"] if "U" not in r["recipe"]]
    lines += [
        "",
        f"Only `{main['recipe']}` tests H6. Prediction: no recipe without `U` reaches 0.40. It {'held' if max(without) < 0.40 else 'missed'}.",
        "",
        "## Against H5",
        "",
        f"Pairs H6 recovers and H5 does not: {data['gained']}. Pairs H5 recovers and H6 does not: {len(data['lost'])}.",
    ]
    if data["lost"]:
        lines += ["", "| source | target |", "|---|---|"]
        lines += [f"| {render._code(a)} | {render._code(b)} |" for a, b in data["lost"][:CAP]]
    lines += ["", "## Soundness of the gained pairs", "", "Both sides of every gained pair.", "", *_soundness(data["soundness"])]
    lines += [
        "",
        "## `to_dual`",
        "",
        "Each unordered pair once. No threshold.",
        "",
        "| set | hash | pairs | recovered | recall |",
        "|---|---|---:|---:|---:|",
    ]
    for label, name in (("dual_h5", "H5"), ("dual_h6", "H6")):
        for group in ("non_reorder", "reorder"):
            row = data[label][group]
            lines.append(f"| {group.replace('_', '-')} | {name} | {row['pairs']} | {row['recovered']} | {_share(row['recall'])} |")
    lines += ["", "| set | reason excluded | entries |", "|---|---|---:|"]
    for group in ("non_reorder", "reorder"):
        lines += [f"| {group.replace('_', '-')} | {reason} | {n} |" for reason, n in data["dual_h6"][group]["excluded"].items()]
    misses = data["report"]["control"]
    lines += ["", "## Misses", "", "| set | local | inherited |", "|---|---:|---:|"]
    lines += [
        f"| {group.replace('_', '-')} | {misses[group]['misses']['local']} | {misses[group]['misses']['inherited']} |"
        for group in ("non_reorder", "reorder")
    ]
    lines += ["", "Local non-reorder misses, by how many constants refer to the source:", "", "| source | target | referring constants |", "|---|---|---:|"]
    lines += [f"| {render._code(p['source'])} | {render._code(p['target'])} | {p['used_by']} |" for p in misses["non_reorder"]["local_pairs"]]
    if data["over"]:
        lines += ["", "## Over budget", "", *(f"- {render._code(name)}" for name in data["over"][:CAP])]
    return "\n".join(lines) + "\n"


def tables(data: dict, steps: list, meta: dict) -> dict[str, str]:
    meta = _meta(meta, MEASURE_COMMAND)
    report = data["report"]
    h5 = data["h5_classes"]
    classes = render.classes(report, meta) + f"\nUnder H5: {h5['total']} classes, {h5['explained']} fully explained, {h5['unexplained']} not.\n"
    return {
        "sprint8-control.md": control(data, meta),
        "sprint8-classes.md": classes,
        "sprint8-unlabelled.md": render.unlabelled(report, meta),
        "sprint8-missing-twins.md": render.missing_twins(report, meta),
        "sprint8-run.md": render.run_table(steps, meta),
    }
