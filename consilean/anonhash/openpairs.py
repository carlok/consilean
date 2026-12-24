"""Which clean links are still open, in two sections for people who add `to_dual` tags. No model calls.

`sprint13-clean-dual.md` is the list at the pin. Since then Mathlib may have tagged a pair, removed
one of its names, or have an open pull request that tags it. `fetch` reads the public pages of
GitHub and keeps what it found, with the date, in `docs/generated/open-pairs.json`. `table` writes
`docs/generated/open-pairs.md` from that record and the clean list. It needs no network.

Both look at the text of changes, not at Lean's environment:

* A change *tags* a pair if it adds `to_dual` to a declaration of one of the two names, in a file that
  defines one of them. A declaration inside a namespace shows only the end of its name, and any name
  with that end counts.
* A change *removes* a name if it deletes its declaration and adds none anywhere.

So a tag on an instance without a name is missed, and so is a pull request that never says `to_dual`.

From the host: `sh container/open-pairs.sh fetch`, then `sh container/open-pairs.sh table`.
"""

from __future__ import annotations

import argparse
import datetime
import json
import os
import re
import time
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter
from pathlib import Path

from consilean.anonhash.sift import READ
from consilean.ingest.corpus import load_spec, repo_root

WEB = "https://github.com/leanprover-community/mathlib4"
API = "https://api.github.com/repos/leanprover-community/mathlib4"
SEARCH = "https://api.github.com/search/issues"
PAUSE, TRIES = 4, 5  # Seconds before each page, and how often a page is asked for.
AGAIN = {429, 500, 502, 503, 504}  # Answers that say to ask again later.
CLEAN, RECORD, LIST = "sprint13-clean-dual.md", "open-pairs.json", "open-pairs.md"

# A section is a matter of the module alone. Whatever Mathlib does not define cannot be tagged there
# in place, so it is kept apart. The rest of Mathlib in this list is about orders.
CATEGORY = ("Mathlib.CategoryTheory", "Mathlib.AlgebraicTopology", "Mathlib.Algebra.Homology", "Mathlib.Combinatorics.Quiver")
SECTIONS = ("Order theory", "Category theory", "Lean core and Batteries")

# A declaration starts its line, or follows its attributes and modifiers.
DECLARES = re.compile(
    r"(?:^|\]|\b(?:public|private|protected|noncomputable|nonrec|partial|unsafe|scoped|local|meta))\s*"
    r"\b(?:theorem|lemma|def|abbrev|instance|class|structure|inductive|alias)\s+(?:\(priority[^)]*\)\s*)?([^\s:({\[⦃]+)"
)
ATTRIBUTE = re.compile(r"^\s*attribute\s*\[(.*)\]\s*(.*)$")
TAG = re.compile(r"\bto_dual\b")


def read_clean(text: str) -> list[dict]:
    """The pairs of the clean list, each with the module of its first name."""
    rows, module = [], ""
    for line in text.splitlines():
        if line.startswith("## `"):
            module = line[4:-1]
        elif line.startswith("| `"):
            first, second, order = (cell.strip() for cell in line[1:-1].split(" |"))
            rows.append({"pair": [first.strip("`"), second.strip("`")], "order": order, "module": module})
    return rows


def section(module: str) -> str:
    if not module.startswith("Mathlib."):
        return SECTIONS[2]
    return SECTIONS[1] if any(module == top or module.startswith(top + ".") for top in CATEGORY) else SECTIONS[0]


def cycles(order: str) -> str:
    """The argument of `reorder`, from where each argument goes. The inverse of `sprint13.order_of`."""
    place = {k: int(word) for k, word in enumerate(order.split(), start=1)}
    found, seen = [], set()
    for start in place:
        cycle, at = [], start
        while at not in seen:
            seen.add(at)
            cycle.append(at)
            at = place[at]
        if len(cycle) > 1:
            found.append(" ".join(map(str, cycle)))
    return ", ".join(found)


def files_of(diff: str) -> dict[str, list[str]]:
    """The lines of each file after its first hunk header, by new path, or old path if it was deleted."""
    found: dict[str, list[str]] = {}
    for part in re.split(r"^diff --git ", diff, flags=re.M)[1:]:
        lines = part.split("\n")
        path = re.search(r" b/(\S+)$", lines[0])
        start = next((k for k, line in enumerate(lines) if line.startswith("@@")), len(lines))
        if path:
            found[path[1]] = lines[start:]
    return found


def code_of(lines: list[str], sign: str) -> list[tuple[bool, str]]:
    """The lines on one side of a change, without comments, each with whether the change brought it.

    An empty line stands for the start of a hunk. A hunk that starts inside a comment is read wrongly
    up to the end of that comment.
    """
    found, inside = [], False
    for line in lines:
        if line.startswith("@@"):
            inside = False
            found.append((False, "@@"))
        if line[:1] not in (sign, " "):
            continue
        rest, kept = line[1:], ""
        while rest:
            head, mark, rest = rest.partition("-/" if inside else "/-")
            kept += "" if inside else head
            inside = inside != bool(mark)
        found.append((line[0] == sign, kept.split("--", 1)[0]))
    return found


def tagged(lines: list[str]) -> set[str]:
    """Names, as written, that added `to_dual` lines belong to."""
    found: set[str] = set()
    waiting = listing = False
    for added, line in code_of(lines, "+"):
        here = added and bool(TAG.search(line))
        attribute = ATTRIBUTE.match(line)
        listing = listing and line.startswith("  ")  # The names of an `attribute` can go on for lines.
        if line == "@@":
            waiting = False
        elif listing:
            found |= set(line.split())
        elif attribute:
            if here:
                listing = True
                found |= set(attribute[2].split()) | set(re.findall(r"to_dual existing (?:\([^)]*\)\s*)?([^\s,\]]+)", attribute[1]))
        else:
            waiting |= here
            name = DECLARES.search(line)
            if name and waiting:
                found.add(name[1])
                waiting = False
    return found


def declared(lines: list[str], sign: str) -> set[str]:
    return {name[1] for new, line in code_of(lines, sign) if new and (name := DECLARES.search(line))}


def fits(name: str, written: str) -> bool:
    """Whether a name can be written so inside some namespace."""
    written = written.removeprefix("_root_.")
    return name == written or name.endswith("." + written)


def path_of(module: str) -> str:
    return module.replace(".", "/") + ".lean"


def pairs_tagged(diff: str, rows: list[dict]) -> list[list[str]]:
    """Pairs that a change tags. A row needs `modules`, those of both names."""
    tags = {path: tagged(lines) for path, lines in files_of(diff).items()}
    return [row["pair"] for row in rows if any(fits(name, word) for module in row["modules"] for word in tags.get(path_of(module), ()) for name in row["pair"])]


def names_removed(diff: str, rows: list[dict]) -> list[str]:
    files = files_of(diff)
    added = {word for lines in files.values() for word in declared(lines, "+")}
    gone = {path: declared(lines, "-") for path, lines in files.items()}
    return sorted({
        name for row in rows for name, module in zip(row["pair"], row["modules"], strict=True)
        if any(fits(name, word) for word in gone.get(path_of(module), ())) and not any(fits(name, word) for word in added)
    })


def pairs_touched(diff: str, rows: list[dict]) -> list[list[str]]:
    """Pairs that a change tags, or of which it removes a name."""
    pairs, gone = pairs_tagged(diff, rows), set(names_removed(diff, rows))
    return [row["pair"] for row in rows if row["pair"] in pairs or gone & set(row["pair"])]


def get(url: str) -> str:
    """One public page. No account and no detail of this project is sent. Waits when GitHub asks for it or is not available."""
    request = urllib.request.Request(url, headers={"User-Agent": "python-urllib"})
    for attempt in range(1, TRIES + 1):
        time.sleep(PAUSE)
        try:
            with urllib.request.urlopen(request, timeout=120) as answer:
                return answer.read().decode("utf-8")
        except urllib.error.HTTPError as error:
            if error.code not in AGAIN or attempt == TRIES:
                raise
            wait = int(error.headers.get("Retry-After") or 60)
            print(f"GitHub answers {error.code}, next try in {wait} s", flush=True)
            time.sleep(wait)
    raise AssertionError("unreachable")


def tree(revision: str) -> dict[str, str]:
    data = json.loads(get(f"{API}/git/trees/{revision}?recursive=1"))
    if data["truncated"]:
        raise SystemExit("GitHub cut the list of files short")
    return {entry["path"]: entry["sha"] for entry in data["tree"] if entry["type"] == "blob"}


def fetch(cache: Path, generated: Path) -> dict:
    rows = read_clean((generated / CLEAN).read_text(encoding="utf-8"))
    wanted = {name for row in rows for name in row["pair"]}
    module: dict[str, str] = {}
    with (cache / "h7.tsv").open(encoding="utf-8") as table:
        for line in table:
            name, home, _ = line.split("\t", 2)
            if name in wanted:
                module[name] = home
    for row in rows:
        row["modules"] = [module[name] for name in row["pair"]]
        if row["modules"][0] != row["module"]:
            raise SystemExit(f"{row['pair'][0]} is not where the clean list says")

    pin = load_spec(repo_root() / "corpora" / "mathlib-sprint7.toml").revision
    master = json.loads(get(f"{API}/commits/master"))
    since = json.loads(get(f"{API}/compare/{pin}...{master['sha']}?per_page=1"))
    start = since["merge_base_commit"]["sha"]
    diff = get(f"{WEB}/compare/{start}...{master['sha']}.diff")
    # A cut diff would hide tags, so its files must be exactly those that differ between the two trees.
    old, new = tree(start), tree(master["sha"])
    changed = {path for path in old.keys() | new.keys() if path.endswith(".lean") and old.get(path) != new.get(path)}
    seen = {path for path in files_of(diff) if path.endswith(".lean")}
    renamed = set(re.findall(r"^rename from (\S+)$", diff, flags=re.M))
    if changed - seen - renamed:
        raise SystemExit(f"the diff misses {len(changed - seen - renamed)} changed files")

    query = urllib.parse.urlencode({"q": "repo:leanprover-community/mathlib4 is:pr is:open to_dual", "per_page": 100})
    found = json.loads(get(f"{SEARCH}?{query}"))
    if found["incomplete_results"] or found["total_count"] > len(found["items"]):
        raise SystemExit("the search for pull requests is not complete")
    numbers = sorted(item["number"] for item in found["items"])
    diffs = {n: get(f"{WEB}/pull/{n}.diff") for n in numbers}
    return {
        "read_on": datetime.datetime.now(datetime.UTC).date().isoformat(),
        "master": master["sha"], "commits_since": since["ahead_by"],
        "tagged_on_master": pairs_tagged(diff, rows), "removed_on_master": names_removed(diff, rows),
        "pulls_read": numbers,
        "pulls": {str(n): pairs for n in numbers if (pairs := pairs_touched(diffs[n], rows))},
    }


def tried(tests: dict) -> dict[tuple[str, str], dict]:
    """What Sprint 15 found out about each pair: theorems for and against it, and whether its tag works in Mathlib's source."""
    found = {(a, b): {"for": good, "against": bad, "place": ""} for group in ("clean", "doubtful") for a, b, good, bad in tests["votes"][group]}
    for name in ("second", "main", "wide"):
        run = tests["runs"].get(name, {"changes": [], "start": 0})
        for change in run["changes"][0 if name == "wide" else run["start"] :]:
            if change["kind"] == "tag":
                found[change["source"], change["target"]]["place"] = "no" if change["state"] == "out" else "yes"
    return found


def starts(tests: dict) -> list[tuple[str, int]]:
    """Files where theorems written by hand could be replaced, with their number, most first."""
    runs = tests["runs"]
    count = Counter(c["module"] for c in runs.get("wide", runs.get("main", {"changes": []}))["changes"] if c["state"] == "replace")
    return sorted(count.items(), key=lambda row: (-row[1], row[0]))


def render(rows: list[dict], record: dict, meta: dict, tests: dict | None = None) -> str:
    done = {tuple(pair) for pair in record["tagged_on_master"]}
    gone = set(record["removed_on_master"])
    pulls: dict[tuple[str, ...], list[str]] = {}
    for number, pairs in record["pulls"].items():
        for pair in pairs:
            pulls.setdefault(tuple(pair), []).append(f"[{number}]({WEB}/pull/{number})")
    left = [row for row in rows if tuple(row["pair"]) not in done and not gone & set(row["pair"])]
    free = {title: [row for row in left if section(row["module"]) == title and tuple(row["pair"]) not in pulls] for title in SECTIONS}
    busy = {title: [row for row in left if section(row["module"]) == title and tuple(row["pair"]) in pulls] for title in SECTIONS}
    lines = [
        "# Pairs of definitions without a `to_dual` link", "",
        "Generated by `sh container/open-pairs.sh table`. The program and this page were written by an AI (Claude) under the direction of the project's author.", "",
        f"The pairs come from Mathlib `{meta['mathlib']}`. They were compared on {record['read_on']} with "
        f"[master]({WEB}/commit/{record['master']}), {record['commits_since']} commits later, and with the {len(record['pulls_read'])} open pull requests that mention `to_dual`.", "",
        "A program translated each definition with the `to_dual` dictionary and found another definition equal to the result. Lean's kernel checked that they are equal. "
        f"That does not say that a tag is wanted. {READ['to_dual']}", "",
        f"The list is far from complete. In a test on Mathlib `{meta['older']}` the program found {meta['hit']} of the {meta['answers']} links that were added by `{meta['mathlib']}`. "
        "[Less certain pairs](sprint13-doubtful-dual.md) are on a page of their own.", "",
        "| section | free | in an open pull request |", "|---|---:|---:|",
        *(f"| [{title}](#{title.lower().replace(' ', '-')}) | {len(free[title])} | {len(busy[title])} |" for title in SECTIONS),
        f"| all | {sum(map(len, free.values()))} | {sum(map(len, busy.values()))} |", "",
        "`reorder` is what the attribute needs when the two sides take their arguments in a different order.", "",
    ]
    known = tried(tests) if tests else {}
    if tests:
        lines += [
            "*Theorems* counts pairs of theorems about the definitions, where `to_dual` makes the second from the first, and after the dash those where it fails. A failure can come from another link that is still missing. "
            "*In place* says whether all of Mathlib still builds with the tag in its own file. It was tried, with all the others together, wherever the file of one definition imports the other's; an empty cell means it was not. [How this was tested](../sprint-15.md).", "",
        ]
        if best := starts(tests)[:15]:
            lines += [
                "## Where to start", "", "In these files a second theorem could be deleted and made by `to_dual` instead, and all of Mathlib still built.", "",
                "| file | theorems replaced |", "|---|---:|", *(f"| [`{module}`]({WEB}/blob/{record['master']}/{path_of(module)}) | {count} |" for module, count in best), "",
            ]
    if done or gone:
        lines += [f"Left out because master has changed: {len(rows) - len(left)} pairs.", ""]
    for title in SECTIONS:
        lines += [f"## {title}", ""]
        if busy[title]:
            lines += ["An open pull request tags these, or removes one of the two names:", "", "| definition | dual | pull request |", "|---|---|---|"]
            lines += [f"| `{row['pair'][0]}` | `{row['pair'][1]}` | {', '.join(pulls[tuple(row['pair'])])} |" for row in busy[title]] + [""]
        for module in sorted({row["module"] for row in free[title]}):
            here = [row for row in free[title] if row["module"] == module]
            orders = any(row["order"] for row in here)
            name = f"[`{module}`]({WEB}/blob/{record['master']}/{path_of(module)})" if module.startswith("Mathlib.") else f"`{module}`"
            lines += [f"### {name}", "", "| definition | dual |" + " theorems | in place |" * bool(tests) + " reorder |" * orders, "|---|---|" + "---|---|" * bool(tests) + "---|" * orders]
            for row in here:
                order, seen = cycles(row["order"]), known.get(tuple(row["pair"]), {"for": 0, "against": 0, "place": ""})
                counts = f"{seen['for']} – {seen['against']}" if seen["for"] or seen["against"] else ""
                lines.append(f"| `{row['pair'][0]}` | `{row['pair'][1]}` |" + (f" {counts} | {seen['place']} |" if tests else "") + (f" {f'`{order}`' if order else ''} |" if orders else ""))
            lines.append("")
    return "\n".join(lines).rstrip() + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("fetch", "table"))
    command = parser.parse_args().command
    generated = repo_root() / "docs" / "generated"
    if command == "fetch":
        record = fetch(Path(os.environ["CONSILEAN_SPRINT7_CACHE"]), generated)
        (generated / RECORD).write_text(json.dumps(record, indent=1) + "\n", encoding="utf-8")
        print(json.dumps({**record, "pulls_read": len(record["pulls_read"])}, indent=1))
        return
    tests = json.loads((generated / "sprint13-tests.json").read_text(encoding="utf-8"))
    meta = {key: tests["config"][key] for key in ("mathlib", "older")} | {key: tests["links"][key] for key in ("hit", "answers")}
    rows = read_clean((generated / CLEAN).read_text(encoding="utf-8"))
    record = json.loads((generated / RECORD).read_text(encoding="utf-8"))
    later = generated / "sprint15-tests.json"
    (generated / LIST).write_text(render(rows, record, meta, json.loads(later.read_text(encoding="utf-8")) if later.is_file() else None), encoding="utf-8")


if __name__ == "__main__":
    main()
