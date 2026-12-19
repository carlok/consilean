"""Markdown for the Sprint 13 tables."""

from __future__ import annotations

from consilean.anonhash import lean, render, render10
from consilean.anonhash.render12 import WORD, YES
from consilean.anonhash.sprint13 import FOUND, PRECISION, RECALL


def _header(title: str, meta: dict, command: str) -> list[str]:
    return render.header(title, {**meta, "command": f"sh container/sprint13.sh {command}", "hypothesis": "H11", "sprint": 13})


def _pair(pair: list[str]) -> str:
    """Two names, and where the arguments go when they move."""
    order = pair[2] if len(pair) > 2 else ""
    return f"| `{pair[0]}` | `{pair[1]}` | {order} |"


def gates(data: dict, meta: dict) -> str:
    bare = data["bare"]
    lines = _header("Sprint 13 gates", meta, "gates")
    lines += [
        f"Run before either test. **{'Every gate passed.' if data['passed'] else 'A gate failed.'}**",
        "",
        "## Without learning, the finder is that of Sprint 12",
        "",
        "| key | file | same bytes |",
        "|---|---|---|",
        *(f"| `{key}` | `{name}` | {YES[same]} |" for key, part in data["finder"].items() for name, same in part.items()),
        "",
        "## Planted definitions",
        "",
        "The source is `tests/fixtures/sprint13/Linked.lean`.",
        "",
        "| definition | expected | found |",
        "|---|---|---|",
        *(f"| `{r['source']}` | {r['expected']} | {r['found']} |" for r in data["planted"]["rows"]),
        "",
        "## The theorem entries do not reach the learner",
        "",
        "| run | theorem entries removed | same bytes |",
        "|---|---:|---|",
        f"| planted | {data['planted']['dropped']} | {YES[all(data['planted']['same'].values())]} |",
        f"| trial with seed {bare['seed']} | {bare['dropped']} | {YES[all(bare['same'].values())]} |",
        "",
        "## Trials",
        "",
        f"Every finished trial on Mathlib `{meta['older']}`, in order. The rules changed between them, and the second column counts the versions. "
        "In a strict trial, definitions of the drawn modules that are linked to themselves lose their entries too.",
        "",
        "| run | rules | seed | strict | learned back | judged links that are right |",
        "|---:|---:|---:|---|---:|---:|",
        *(
            f"| {i} | {t['rules']} | {t['seed']} | {YES[bool(t.get('strict'))]} | {t['hit']} of {t['answers']}, {t['recall']:.4f} | {t['right']} of {t['judged']} |"
            for i, t in enumerate(data["trials"], 1)
        ),
    ]
    return "\n".join(lines) + "\n"


def tests(data: dict, meta: dict) -> dict[str, str]:
    links, holes, twins, held = (data[name] for name in ("links", "holes", "twins", "held"))
    learned, bare = holes["with"], holes["without"]
    lines = _header("Sprint 13 tests", meta, "tables")
    lines += [
        f"Each test ran once. The thresholds were guesses. **H11 {WORD[data['all_held']]}**: it holds only if all three do.",
        "",
        "| test | measured | prediction | result |",
        "|---|---:|---:|---|",
        f"| later entries learned | {links['hit']} of {links['answers']}, {links['recall']:.4f} | at least {RECALL:.2f} | {WORD[held['recall']]} |",
        f"| judged links that are right | {links['right']} of {links['judged']}, {links['precision']:.4f} | at least {PRECISION:.2f} | {WORD[held['precision']]} |",
        f"| hidden twins found with learned entries | {learned['found']} of {learned['pairs']}, {learned['found_share']:.4f} | at least {FOUND:.2f} | {WORD[held['found']]} |",
        "",
        "## Later entries",
        "",
        f"The learner ran on Mathlib `{meta['older']}` with its own `to_dual` key. It learned {links['learned']} pairs in {links['rounds']} round{'' if links['rounds'] == 1 else 's'}. "
        f"The newer key says nothing about {len(links['unjudged'])} of them. "
        f"{links['swapped']} of the {links['answers']} answers move arguments, and {links['swapped_hit']} of those were learned.",
        "",
        *render10._counts("what became of the two sides of a pair that was not learned", links["lost"]),
        "",
        "## Hidden twins that need a removed entry",
        "",
        f"{holes['definitions']} pairs of definitions lost their entries, {holes['entries_removed']} entries in all. "
        f"{learned['pairs']} twins were drawn from {holes['population']} whose source speaks of one of those definitions. "
        f"The learner brought back {holes['links']['hit']} of the {holes['links']['answers']} pairs. "
        f"Of its {holes['links']['judged']} judged links, {holes['links']['right']} are right.",
        "",
        "| key | found | filled, of those found |",
        "|---|---:|---:|",
        f"| with learned entries | {learned['found']} of {learned['pairs']}, {learned['found_share']:.4f} | {learned['filled']}, {learned['filled_share']:.4f} |",
        f"| without | {bare['found']} of {bare['pairs']}, {bare['found_share']:.4f} | {bare['filled']}, {bare['filled_share']:.4f} |",
        "",
        *render10._kernel(learned["check"]),
        "",
        *render10._counts("why a twin was not found, with learned entries", learned["misses"]),
        "",
        *render10._counts("constant that stopped a translation", {f"`{name}`": n for name, n in learned["blockers"]}),
        "",
        "## Later twins of Sprint 11, no threshold",
        "",
        "The learner read the `to_dual` key only, so the `to_additive` row is that of Sprint 12.",
        "",
        "| key | later twins | listed in Sprint 12 | listed now | filled now |",
        "|---|---:|---:|---:|---:|",
        *(
            f"| `{key}` | {was['twins']} | {was['listed']} | {(twins if key == 'to_dual' else was)['listed']} | {(twins if key == 'to_dual' else was)['filled']} |"
            for key, was in twins["before"].items()
        ),
        "",
        *render10._kernel(twins["check"]),
        "",
        "## Run",
        "",
        *render10._steps([lean.Step(**s) for s in (*links["steps"], *twins["steps"], holes["learner"], *learned["steps"], *bare["steps"])]),
    ]
    listed = _header("Sprint 13 later entries, pair by pair", meta, "tables")
    listed += ["The last column gives the new place of each argument, when arguments move.", ""]
    parts = (("Wrong", "wrong", "The newer key links a side in another way."), ("Not judged", "unjudged", "The newer key says nothing about either side."))
    for title, name, text in parts:
        listed += [f"## {title}: {len(links[name])}", "", text, "", "| definition | learned | order |", "|---|---|---|", *map(_pair, links[name]), ""]
    listed += [
        f"## Not learned: {len(links['rows'])}", "",
        "| definition | entry of the newer key | outcomes |", "|---|---|---|",
        *(f"| `{row['pair'][0]}` | `{row['pair'][1]}` | {', '.join(row['outcomes'])} |" for row in links["rows"]),
    ]
    return {"sprint13-tests.md": "\n".join(lines) + "\n", "sprint13-links.md": "\n".join(listed) + "\n"}


def missed(data: dict, meta: dict) -> str:
    wrong, roots, reach = data["wrong"], data["roots"], data["reach"]
    same = [row for row in wrong if row["same_dual"]]
    changed = [row for row in same if row["changed"]]
    lines = _header("Sprint 13, why links and twins were missed", meta, "explain")
    lines += [
        "Exploratory: made after both tests, from their recorded files. It changes no score.",
        "",
        "## Links counted as wrong",
        "",
        f"{len(wrong)} links. In {len(same)} the learner names the dual that Mathlib names, with other moves of arguments. "
        f"In {len(changed)} of those, a side has another signature in the newer library than in the older one, where the kernel accepted the link.",
        "",
        "| definition | learned | dual that Mathlib names | signature changed |",
        "|---|---|---|---|",
        *(f"| `{r['pair'][0]}` | `{r['pair'][1]}` | {YES[r['same_dual']]} | {', '.join(f'`{name}`' for name in r['changed'])} |" for r in wrong),
        "",
        "## Where the blocked pairs end",
        "",
        f"{data['blocked']} pairs were never compared, because their definition uses another one that has no entry. Followed to its end from the first side, each chain stops at one of these.",
        "",
        "| definition | what happened to it | pairs |",
        "|---|---|---:|",
        *(f"| `{name}` | {outcome} | {n} |" for name, outcome, n in roots),
        "",
        "## Twins of test 2 that no finder could reach",
        "",
        "The key lists most pairs in both directions. The draw often took both, and then each hid the source of the other. "
        "The last column leaves those out. It was not preregistered.",
        "",
        "| key | drawn | source hidden too | found | found, of the rest |",
        "|---|---:|---:|---:|---:|",
        *(
            f"| {title} | {r['pairs']} | {r['source_hidden']} | {r['found']} | {r['found'] / (r['pairs'] - r['source_hidden']):.4f} |"
            for title, r in (("with learned entries", reach["with"]), ("without", reach["without"]))
        ),
    ]
    return "\n".join(lines) + "\n"


def library(data: dict[str, dict], meta: dict) -> dict[str, str]:
    main = _header("Sprint 13 links and holes in Mathlib", meta, "library")
    main += [
        "The learner ran on the whole library with Mathlib's own key, and the finder ran with the result. No threshold applies. "
        "A link is a suggestion: Mathlib may leave it out on purpose. A filled hole is not new mathematics. Nobody has reviewed either list.",
        "",
        "| key | pairs of definitions without a link | definitions linked to themselves with arguments that move | new statements | filled | open |",
        "|---|---:|---:|---:|---:|---:|",
        *(f"| `{key}` | {len(p['pairs'])} | {len(p['turned'])} | {p['statements']} | {p['filled']} | {p['open']} |" for key, p in data.items()),
        "",
    ]
    files = {}
    for key, part in data.items():
        exact, short = part["exact"], key.removeprefix("to_")
        main += [
            f"## `{key}`", "",
            *render10._kernel(part["check"]), "",
            *render10._counts("what became of the definitions without an entry", part["outcomes"]), "",
            f"`exact?` ran for up to 60 seconds on {exact['tried']} of the {part['filled']} new filled statements. A statement it closes is in the library in another form.", "",
            *render10._counts("answer of `exact?`", exact["answers"]), "",
        ]
        listed = _header(f"Sprint 13 links that Mathlib does not record, {key}", meta, "library")
        listed += ["| definition | learned | order |", "|---|---|---|", *map(_pair, part["pairs"]), ""]
        listed += [f"New filled holes come from {len(part['sources'])} theorems: " + ", ".join(f"`{name}`" for name in part["sources"])]
        sheet = _header(f"Sprint 13 review sheet, {key}", meta, "library")
        sheet += [
            "Drawn at random. No program and no model fills in a label. "
            "Labels for links: *useful*, *true but unwanted*, *wrong*. Labels for holes: " + ", ".join(f"*{label}*" for label in render10.LABELS) + ".",
            "", "## Links", "", "| # | label | definition | dual or twin | order |", "|---:|---|---|---|---|",
            *(f"| {i} | | `{r['pair'][0]}` {render._code(r['signatures'][0])} | `{r['pair'][1]}` {render._code(r['signatures'][1])} | {r['order']} |" for i, r in enumerate(exact["links"], 1)),
            "", "## Holes that `exact?` did not close", "", "| # | label | source | theorem of the library | missing statement |", "|---:|---|---|---|---|",
            *(f"| {i} | | `{r['source']}` | {render._code(r['signature'])} | {render._code(r['statement'])} |" for i, r in enumerate(exact["sheet"], 1)),
        ]
        files[f"sprint13-links-{short}.md"], files[f"sprint13-review-{short}.md"] = listed, sheet
    files["sprint13-library.md"] = [*main, "## Run", "", *render10._steps([lean.Step(**s) for p in data.values() for s in p["steps"]])]
    return {name: "\n".join(lines).rstrip() + "\n" for name, lines in files.items()}
