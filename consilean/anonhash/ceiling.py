"""Upper bounds on gold recall if a known difference between twins were removed.

Exploratory. It reads the recorded Sprint 7 hashes and the gold key, so it is not
a blind test, and it computes no new hash. A pair survives when its two sides have
the same size and the same dependencies up to other surviving pairs. The bound is
the largest set of pairs that is consistent in that sense. A difference that the
dependency list does not show is missed, so the true recall can only be lower.
"""

from __future__ import annotations

import re
from itertools import product

from consilean.anonhash.score import GoldEntry, Table, score_gold

DIFFERENCES = ("numerals", "argument order", "parent links")
TYPE_PARTS = ("casesOn", "recOn", "noConfusion", "noConfusionType", "below", "brecOn")
PARENT_LINK = re.compile(r"to[A-Z]\w*")


def candidate_pairs(table: Table, gold: list[GoldEntry]) -> dict[tuple[int, int], bool]:
    """Gold pairs, and the generated constants that follow them. The value says whether the pair is a reorder pair."""
    pairs = {}
    for entry in gold:
        a, b = table.index.get(entry.source), table.index.get(entry.target)
        if a is not None and b is not None and a != b:
            pairs[a, b] = bool(entry.reorder)
    children: dict[str, dict[str, int]] = {}
    for name, row in table.index.items():
        parent, dot, last = name.rpartition(".")
        if dot:
            children.setdefault(parent, {})[last] = row
    for a, b in list(pairs):
        is_type = table.kind[a] in ("structure", "inductive")
        right = children.get(table.name[b], {})
        for last, row in children.get(table.name[a], {}).items():
            generated = last.startswith("_") or (
                is_type and (last in TYPE_PARTS or table.kind[row] in ("constructor", "recursor"))
            )
            if generated and last in right and right[last] != row:
                pairs.setdefault((row, right[last]), False)
    return pairs


def parent_links(table: Table, numerals: set[tuple[int, int]]) -> set[int]:
    """Constants named `S.toT` for a structure `S`. Read off names, so approximate."""
    skip = {row for pair in numerals for row in pair}
    found = set()
    for name, row in table.index.items():
        parent, _, last = name.rpartition(".")
        owner = table.index.get(parent)
        if owner is not None and table.kind[owner] in ("structure", "inductive") and PARENT_LINK.fullmatch(last) and row not in skip:
            found.add(row)
    return found


def surviving(
    table: Table,
    pairs: dict[tuple[int, int], bool],
    numerals: set[tuple[int, int]],
    links: set[int],
    removed: frozenset[str],
) -> set[tuple[int, int]]:
    ignored = links if "parent links" in removed else set()
    forgiven = set()
    if "numerals" in removed:
        forgiven |= numerals
    if "argument order" in removed:
        forgiven |= {pair for pair, reorder in pairs.items() if reorder}
    alive = set()
    for pair, reorder in pairs.items():
        a, b = pair
        if pair in forgiven or table.hash[a] == table.hash[b]:
            alive.add(pair)
        elif not reorder and pair not in numerals and (ignored or table.size[a] == table.size[b]):
            alive.add(pair)
    while True:
        parent: dict[str, str] = {}

        def find(x: str) -> str:
            while parent.get(x, x) != x:
                parent[x] = parent.get(parent[x], parent[x])
                x = parent[x]
            return x

        for a, b in alive:
            x, y = find(table.hash[a]), find(table.hash[b])
            if x != y:
                parent[x] = y

        def view(row: int) -> set[str]:
            return {find(table.hash[dep]) for dep in table.deps[row] if dep not in ignored}

        dead = {
            (a, b)
            for a, b in alive
            if (a, b) not in forgiven and table.hash[a] != table.hash[b] and view(a) != view(b)
        }
        if not dead:
            return alive
        alive -= dead


def ceilings(table: Table, gold: list[GoldEntry]) -> dict:
    scored = score_gold(table, gold)
    main = scored["pairs"]["non_reorder"]
    numerals = {
        (a, b) for a, b in scored["non_reorder"]["local_rows"] if "OfNat" in table.name[a] and "OfNat" in table.name[b]
    }
    pairs = candidate_pairs(table, gold)
    links = parent_links(table, numerals)
    rows = []
    for flags in product((False, True), repeat=len(DIFFERENCES)):
        removed = frozenset(name for name, on in zip(DIFFERENCES, flags) if on)
        alive = surviving(table, pairs, numerals, links, removed)
        kept = sum(pair in alive for pair in main)
        rows.append({"removed": [name for name in DIFFERENCES if name in removed], "pairs": len(main), "kept": kept})
    rows.sort(key=lambda row: len(row["removed"]))
    return {"measured": scored["non_reorder"]["recovered"], "rows": rows, "candidates": len(pairs), "links": len(links)}
