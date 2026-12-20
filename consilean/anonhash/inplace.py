"""Changes to Mathlib's source for H15: where they go, and which one a failed build blames. No model calls.

This module works on text and tables only. `sprint15.py` builds. The rules are the H15 amendment in
`docs/PREREGISTRATION.md`.
"""

from __future__ import annotations

import re
from collections import defaultdict
from dataclasses import dataclass, field

TO_DUAL = "Mathlib.Tactic.ToDual"
REACH = 1000  # A file with this many dependent files or more is left alone.
IMPORT = re.compile(r"^(public )?(?:meta )?import (?:all )?(\S+)", flags=re.M)
ERROR = re.compile(r"^error: (\S+?)\.lean:(\d+):(\d+): (.*)$")
MODIFIERS = r"(?:(?:protected|public|nonrec|noncomputable)\s+)*"

# What a change does to the source. A replacement that is taken back still leaves a link.
REPLACE, IN, OUT = "replace", "in", "out"
KINDS = ("self", "tag", "link", "theorem")  # In this order after one declaration.


@dataclass(frozen=True)
class Place:
    module: str
    line: int
    column: int
    end_line: int
    end_column: int
    private: bool = False

    @property
    def start(self) -> tuple[int, int]:
        return self.line, self.column

    @property
    def end(self) -> tuple[int, int]:
        return self.end_line, self.end_column


@dataclass
class Change:
    """`first` and `second` are in the order of the source. The entry goes from `source` to `target`."""

    kind: str
    source: str
    target: str
    order: str
    module: str
    state: str = IN
    causes: list[str] = field(default_factory=list)

    @property
    def names(self) -> set[str]:
        return {self.source, self.target}


# The files


class Files:
    """Which file sees which. From the import lines of the source."""

    def __init__(self, texts: dict[str, str]) -> None:
        self.imports = {m: {name for _, name in IMPORT.findall(text)} for m, text in texts.items()}
        self.public = {m: {name for public, name in IMPORT.findall(text) if public or not re.search(r"^module\s*$", text, flags=re.M)} for m, text in texts.items()}
        self.importers: dict[str, set[str]] = defaultdict(set)
        for module, names in self.imports.items():
            for name in names:
                self.importers[name].add(module)
        self._above: dict[str, set[str]] = {}
        self._below: dict[str, set[str]] = {}

    @staticmethod
    def _close(start: set[str], step: dict[str, set[str]]) -> set[str]:
        seen, todo = set(start), list(start)
        while todo:
            for name in step.get(todo.pop(), ()):
                if name not in seen:
                    seen.add(name)
                    todo.append(name)
        return seen

    def above(self, module: str) -> set[str]:
        """Everything a file imports, directly or not."""
        if module not in self._above:
            self._above[module] = self._close(self.imports.get(module, set()), self.imports)
        return self._above[module]

    def below(self, module: str) -> set[str]:
        """Everything that imports a file, directly or not."""
        if module not in self._below:
            self._below[module] = self._close(self.importers.get(module, set()), self.importers)
        return self._below[module]

    def in_reach(self, module: str) -> bool:
        return len(self.below(module)) < REACH

    def sees(self, module: str, other: str) -> bool:
        """Whether the names of the other file can be used, so through public imports after the first step."""
        return other in self._close(self.imports.get(module, set()), self.public)


def later(first: str, second: str, places: dict[str, Place], files: Files) -> str | None:
    """The name that stands later, or None if neither file imports the other."""
    one, two = places[first], places[second]
    if one.module == two.module:
        return second if (two.start, two.end, second) > (one.start, one.end, first) else first
    if one.module in files.above(two.module):
        return second
    return first if two.module in files.above(one.module) else None


# The text


def _skip(text: str, at: int) -> int:
    """The end of the comment or string that starts here, or the same place."""
    if text.startswith("--", at):
        end = text.find("\n", at)
        return len(text) if end < 0 else end
    if text.startswith("/-", at):
        depth, at = 1, at + 2
        while depth and at < len(text):
            if text.startswith("/-", at):
                depth, at = depth + 1, at + 2
            elif text.startswith("-/", at):
                depth, at = depth - 1, at + 2
            else:
                at += 1
        return at
    if text[at : at + 1] == '"':
        at += 1
        while at < len(text) and text[at] != '"':
            at += 2 if text[at] == "\\" else 1
        return at + 1
    return at


def _bracket(text: str, at: int) -> int:
    """The place after the bracket that closes the one before `at`."""
    depth = 1
    while depth:
        if at >= len(text):
            raise ValueError("a bracket stays open")
        if (end := _skip(text, at)) != at:
            at = end
            continue
        depth += (text[at] in "([{") - (text[at] in ")]}")
        at += 1
    return at


def plain_theorem(block: str) -> tuple[list[str], str] | None:
    """The attributes of a theorem and its name as written, or None for anything else."""
    at, attributes = 0, []
    while True:
        while at < len(block) and block[at].isspace():
            at += 1
        if (end := _skip(block, at)) != at:
            at = end
        elif block.startswith("@[", at):
            end = _bracket(block, at + 2)
            attributes.append(block[at + 2 : end - 1].strip())
            at = end
        else:
            break
    found = re.match(MODIFIERS + r"(?:theorem|lemma)\s+([^\s:({\[⦃]+)", block[at:])
    return (attributes, found[1]) if found else None


def cut(lines: list[str], place: Place) -> str:
    """The source of a declaration."""
    part = lines[place.line - 1 : place.end_line]
    part = [*part[:-1], part[-1][: place.end_column]]
    return "\n".join([part[0][place.column :], *part[1:]])


def command(change: Change) -> str:
    order = f" (reorder := {change.order})" if change.order else ""
    if change.kind == "self":
        return f"attribute [to_dual self{order}] _root_.{change.source}"
    return f"attribute [to_dual existing{order} _root_.{change.target}] _root_.{change.source}"


def blocks(places: list[Place]) -> list[tuple[int, int]]:
    """First and last line of every stretch of source that declarations cover, joined where they overlap."""
    found: list[tuple[int, int]] = []
    for start, end in sorted({(p.line, p.end_line) for p in places}):
        if found and start <= found[-1][1]:
            found[-1] = (found[-1][0], max(found[-1][1], end))
        else:
            found.append((start, end))
    return found


@dataclass
class Written:
    """A changed file. Each line has its line in the original, and the change it belongs to."""

    lines: list[tuple[str, int | None, int | None]]

    @property
    def text(self) -> str:
        return "\n".join(line for line, _, _ in self.lines)


def write(text: str, changes: dict[int, Change], places: dict[str, Place], around: list[tuple[int, int]], add_import: bool) -> Written:
    """Puts the changes of one file into its source."""
    lines = text.split("\n")
    out: dict[int, list[tuple[str, int | None, int | None]]] = {k: [(line, k, None)] for k, line in enumerate(lines, start=1)}
    after: dict[int, list[tuple[int, str, int]]] = defaultdict(list)
    for number, change in changes.items():
        if change.state == OUT:
            continue
        if change.state == REPLACE:
            second = places[change.target]
            attributes, _ = plain_theorem(cut(lines, second)) or ([], "")
            new = [f"{lines[second.line - 1][: second.column]}attribute [to_dual _root_.{change.target}] _root_.{change.source}"]
            new += [line for each in attributes for line in f"attribute [{each}] _root_.{change.target}".split("\n")]
            for k in range(second.line, second.end_line + 1):
                out[k] = []
            out[second.line] = [(line, second.line, number) for line in new]
            if rest := lines[second.end_line - 1][second.end_column :].strip():
                out[second.end_line].append((rest, second.end_line, None))
            continue
        last = max((places[name] for name in change.names if places[name].module == change.module), key=lambda p: (p.start, p.end))
        line = next(end for start, end in around if start <= last.line <= end)
        after[line].append((KINDS.index(change.kind), command(change), number))
    for line, added in after.items():
        out[line] += [("", None, None)] + [(text, None, number) for _, text, number in sorted(added)]
    if add_import:
        imports = [k for k, line in enumerate(lines, start=1) if IMPORT.match(line)]
        out[imports[-1]].append((f"public meta import {TO_DUAL}" if "module" in lines[: imports[0]] else f"import {TO_DUAL}", None, None))
    return Written([row for k in sorted(out) for row in out[k]])


# Blame


def errors(log: str) -> dict[str, list[tuple[int, str]]]:
    """Lines with errors, by module."""
    found: dict[str, list[tuple[int, str]]] = defaultdict(list)
    for line in log.splitlines():
        if match := ERROR.match(line):
            found[match[1].removeprefix("./").replace("/", ".")].append((int(match[2]), match[4]))
    return dict(found)


def blame(
    module: str, lines: list[int], written: Written | None, changes: dict[int, Change], declared: list[tuple[int, int, set[str]]], files: Files
) -> tuple[int, set[int]]:
    """The rule that applies to a file with errors, and the changes it takes back.

    `declared` has the first and last line of each declaration of the original file with the names that it uses.
    """
    at = [(written.lines[k - 1][1:] if written else (k, None)) for k in lines if not written or k <= len(written.lines)]
    if hit := {number for _, number in at if number is not None and changes[number].state != OUT}:
        return 1, hit
    used: set[str] = set()
    for line in {line for line, _ in at if line is not None}:
        inside = [(end - start, names) for start, end, names in declared if start <= line <= end]
        if inside:
            size = max(width for width, _ in inside)
            used |= set().union(*(names for width, names in inside if width <= size))
    if hit := {n for n, c in changes.items() if c.state == REPLACE and c.target in used}:
        return 2, hit
    if hit := {n for n, c in changes.items() if c.state != OUT and c.names & used}:
        return 3, hit
    above = files.above(module)
    for wanted in (
        lambda c: c.state == REPLACE and c.module == module, lambda c: c.state == REPLACE and c.module in above,
        lambda c: c.state != OUT and (c.module == module or c.module in above),
    ):
        if hit := {n for n, c in changes.items() if wanted(c)}:
            return 4, hit
    raise RuntimeError(f"{module} fails and no change can be the cause")


def take_back(change: Change, why: str) -> None:
    change.state = IN if change.state == REPLACE else OUT
    change.causes.append(why)
