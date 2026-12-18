"""Markdown for the Sprint 9 tables."""

from __future__ import annotations

from collections import Counter

from consilean.anonhash import render
from consilean.anonhash.render8 import _share, _soundness
from consilean.anonhash.score import CAP
from consilean.anonhash.sprint9 import CHANCE, HINT_SHARE, RECALL, SHEET_MEMBERS, rules

GATES_COMMAND = "sh container/sprint7.sh gates9"
MEASURE_COMMAND = "sh container/sprint7.sh measure9"
EXPLORE_COMMAND = "sh container/sprint7.sh explore9"
LABELS = ("twin worth having", "same shape only", "deliberate", "unclear")


def _meta(meta: dict, command: str) -> dict:
    return {**meta, "command": command, "hypothesis": "H7", "sprint": 9}


def _recipe(text: str) -> list[str]:
    return ["```text", *rules(text), "```"]


def _both(data: dict) -> list[str]:
    """The kernel's verdicts on the definitional rules, then the undoing of the order."""
    lines = _soundness(data["kernel"])
    lines += ["", "| order undone | declarations |", "|---|---:|"]
    lines += [f"| {verdict} | {count} |" for verdict, count in data["order"].items()]
    lines += ["", f"Terms that did not come back: {len(data['order_failed'])}."]
    if data["order_failed"]:
        lines += ["", "First failures, at most 20:", "", *(f"- {render._code(name)}" for name in data["order_failed"][:20])]
    return lines


def gates(data: dict, meta: dict) -> str:
    lines = render.header("Sprint 9 gates", _meta(meta, GATES_COMMAND))
    lines += [
        f"Run before any gold pair is scored. **{'Every gate here passed.' if data['passed'] else 'A gate failed.'}** "
        "The renaming gate is in `tests/test_sprint9.py`. The recipe:",
        "",
        *_recipe(data["recipe"]),
        "",
        "| recipe | whole table against the recorded one |",
        "|---|---|",
    ]
    lines += [f"| {row['recipe']} | {'byte-identical' if row['identical'] else 'different'} |" for row in data["same"]]
    word = {True: "collide", False: "differ"}
    lines += ["", "| left | right | expected | found |", "|---|---|---|---|"]
    lines += [f"| `{p['left']}` | `{p['right']}` | {word[p['expected']]} | {word[p['collide']]} |" for p in data["pairs"]]
    lines += ["", "| bad recipe | result |", "|---|---|"]
    lines += [f"| {row['case']} | {'refused' if row['refused'] else 'accepted'} |" for row in data["bad"]]
    lines += ["", "## Soundness", "", "The random sample of H6.", "", *_both(data["soundness"])]
    return "\n".join(lines) + "\n"


def control(data: dict, meta: dict) -> str:
    lines = render.header("Sprint 9 control", meta)
    hint = data["hint"]
    lines += [
        f"Prediction: exact-collision recall on non-reorder pairs at least {RECALL:.2f}, chance rate at most {CHANCE}, and no gained "
        f"pair that fails a soundness check. **The prediction {'held' if data['held'] else 'missed'}.**",
        "",
        "The rule was chosen after looking at the H6 misses on these same pairs, so this test is not blind.",
        "",
        "| recipe | lines naming a declaration | gold entries left out | pairs | recovered | recall | reorder pairs | reorder recovered | chance rate |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for name, row in data["recipes"].items():
        main, reorder = row["non_reorder"], row["reorder"]
        lines.append(
            f"| {name} | {len(row['named'])} | {row['left_out']} | {main['pairs']} | {main['recovered']} | {_share(main['recall'])} "
            f"| {reorder['pairs']} | {reorder['recovered']} | {_share(row['chance'])} |"
        )
    lines += ["", "Only `h7` tests H7. The recipes:"]
    for name, text in data["texts"].items():
        lines += ["", f"`{name}`" + ("" if rules(text) else ": empty")]
        if rules(text):
            lines += ["", *_recipe(text)]
    lines += [
        "",
        "## A hint against the rule",
        "",
        f"Non-reorder pairs that rule O adds to H6, less those with a side the hint names: {hint['added']}. The hint recovers {hint['again']} of them"
        + (f", a share of {_share(hint['share'])}" if hint["share"] is not None else "")
        + f". Prediction: at least {HINT_SHARE:.2f}. It {'held' if hint['held'] else 'missed'}.",
        "",
        "## Against H6",
        "",
        f"Pairs H7 recovers and H6 does not: {data['gained']}. Pairs H6 recovers and H7 does not: {len(data['lost'])}.",
    ]
    if data["lost"]:
        lines += ["", "| source | target |", "|---|---|"]
        lines += [f"| {render._code(a)} | {render._code(b)} |" for a, b in data["lost"][:CAP]]
    lines += ["", "## Soundness of the gained pairs", "", "Both sides of every gained pair.", "", *_both(data["soundness"])]
    misses = data["report"]["control"]
    lines += ["", "## Misses", "", "| set | local | inherited |", "|---|---:|---:|"]
    lines += [
        f"| {group.replace('_', '-')} | {misses[group]['misses']['local']} | {misses[group]['misses']['inherited']} |"
        for group in ("non_reorder", "reorder")
    ]
    lines += ["", "Local non-reorder misses, by how many constants refer to the source:", "", "| source | target | referring constants |", "|---|---|---:|"]
    lines += [f"| {render._code(p['source'])} | {render._code(p['target'])} | {p['used_by']} |" for p in misses["non_reorder"]["local_pairs"]]
    return "\n".join(lines) + "\n"


def operations(data: dict, meta: dict) -> str:
    ops = data["operations"]
    lines = render.header("Sprint 9 operation classes", meta)
    lines += [
        f"Operation classes: {ops['classes']}. In a new order, universes included: {ops['moved']}. "
        f"Constants that use a recursor of one of those: {ops['recursors']}. Constants over the step limit: {len(ops['over'])}.",
        "",
        f"Groups of operation classes with one hash under H7 and more than one under H6, in full: {len(ops['groups'])}.",
        "",
        "| classes | names |",
        "|---:|---|",
    ]
    lines += [f"| {len(names)} | {', '.join(render._code(name) for name in names)} |" for names in ops["groups"]]
    return "\n".join(lines) + "\n"


def theorem_split(data: dict) -> str:
    t = data["theorems"]
    return (
        "\n## Unexplained classes of theorems\n\n"
        "A restatement class has two members with the same statement, names of constants included. Any other class is an analogy.\n\n"
        "| | count |\n|---|---:|\n"
        f"| unexplained classes of theorems | {t['classes']} |\n"
        f"| restatement classes | {t['restatement']} |\n"
        f"| analogy classes | {t['analogy']} |\n"
        f"| restatement pairs | {t['pairs']} |\n"
        f"| restatement pairs that `Mathlib.Tactic.DuplicateDecls` also reports | {t['reported']} |\n"
        f"| groups of theorems that tool reports in all | {t['groups']} |\n"
    )


def review(data: dict, meta: dict) -> str:
    lines = render.header("Sprint 9 review sheet", meta)
    lines += [
        f"{len(data['sheet'])} analogy classes, drawn at random. At most {SHEET_MEMBERS} members of a class are shown. No program and no model fills in a label. "
        f"Labels: {', '.join(f'*{label}*' for label in LABELS)}.",
        "",
        "| # | label | members | declarations |",
        "|---:|---|---:|---|",
    ]
    for number, row in enumerate(data["sheet"], start=1):
        cell = "<br>".join(render._code(member["signature"]) for member in row["members"])
        lines.append(f"| {number} | | {row['size']} | {cell} |")
    return "\n".join(lines) + "\n"


def _fun_form(row: dict) -> bool:
    """`A.fun_x` next to `A.x`: Mathlib states many lemmas for `fun i => f i * g i` as well as for `f * g`."""
    left, right = (row[side].rpartition(".") for side in ("left", "right"))
    return left[0] == right[0] and left[2] != right[2] and left[2].removeprefix("fun_") == right[2].removeprefix("fun_")


def restatements(rows: list[dict], meta: dict) -> str:
    """Exploratory. Pairs with one statement, by the filter that explains them."""
    counts = Counter((row["statements"], row["reason"], row["reported"]) for row in rows)
    open_ = [row for row in rows if row["reason"] == "none" and not row["reported"]]
    kept = [row for row in open_ if not _fun_form(row)]
    lines = render.header("Sprint 9 restatement pairs", _meta(meta, EXPLORE_COMMAND))
    lines += [
        f"Exploratory, made after scoring, from the recorded hashes. {len(rows)} pairs of theorems in unexplained classes have one statement "
        "after the definitional rules. Lean compares the original statements again here.",
        "",
        "| original statements | filter that applies | reported by `Mathlib.Tactic.DuplicateDecls` | pairs |",
        "|---|---|---|---:|",
    ]
    lines += [f"| {same} | {reason} | {'yes' if seen else 'no'} | {n} |" for (same, reason, seen), n in sorted(counts.items())]
    lines += [
        "",
        "## No filter applies, and the tool does not report the pair",
        "",
        f"Pairs: {len(open_)}. Of these, {len(open_) - len(kept)} are a lemma `x` and its form `fun_x`, which Mathlib keeps on purpose. "
        f"Left: {len(kept)}. Shown: {min(len(kept), CAP)}, in alphabetical order. Others are deliberate too, such as a lemma stated once for a "
        "structure and once for its coercion. Nobody has reviewed them.",
        "",
        "| theorem | theorem | statement of the first |",
        "|---|---|---|",
    ]
    lines += [f"| {render._code(r['left'])} | {render._code(r['right'])} | {render._code(r['signature'])} |" for r in kept[:CAP]]
    return "\n".join(lines) + "\n"


def tables(data: dict, meta: dict) -> dict[str, str]:
    meta = _meta(meta, MEASURE_COMMAND)
    report = data["report"]
    return {
        "sprint9-control.md": control(data, meta),
        "sprint9-operations.md": operations(data, meta),
        "sprint9-classes.md": render.classes(report, meta) + theorem_split(data),
        "sprint9-review.md": review(data, meta),
        "sprint9-unlabelled.md": render.unlabelled(report, meta),
        "sprint9-missing-twins.md": render.missing_twins(report, meta),
        "sprint9-run.md": render.run_table(data["steps"], meta),
    }
