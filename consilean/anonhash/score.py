"""Score the hash table against the gold key. Pure functions of two TSV files and a seed."""

from __future__ import annotations

import random
from bisect import bisect_left
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path

SEED = 0
THRESHOLD = 0.70
CAP = 200
LOCAL_CAP = 50
DRAWS = 100
GOLD_KINDS = ("theorem", "definition", "structure", "inductive")
COUNTED_KINDS = (*GOLD_KINDS, "axiom", "opaque")
HASH_COLUMNS = ["name", "module", "kind", "projection", "auxiliary", "size", "hash", "deps"]
GOLD_COLUMNS = ["source", "target", "reorder", "universe_reorder"]


@dataclass
class Table:
    """One row per constant of the environment."""

    name: list[str] = field(default_factory=list)
    module: list[str] = field(default_factory=list)
    kind: list[str] = field(default_factory=list)
    auxiliary: list[bool] = field(default_factory=list)
    size: list[int] = field(default_factory=list)
    hash: list[str] = field(default_factory=list)
    deps: list[tuple[int, ...]] = field(default_factory=list)
    index: dict[str, int] = field(default_factory=dict)

    def add(self, name: str, module: str, kind: str, auxiliary: bool, size: int, digest: str, deps: tuple[int, ...]) -> None:
        if name in self.index:
            raise ValueError(f"two constants print as {name}")
        self.index[name] = len(self.name)
        self.name.append(name)
        self.module.append(module)
        self.kind.append(kind)
        self.auxiliary.append(auxiliary)
        self.size.append(size)
        self.hash.append(digest)
        self.deps.append(deps)

    def counted(self, row: int) -> bool:
        return not self.auxiliary[row] and self.kind[row] in COUNTED_KINDS

    def dep_hashes(self, row: int) -> frozenset[str]:
        return frozenset(self.hash[dep] for dep in self.deps[row])


@dataclass(frozen=True)
class GoldEntry:
    source: str
    target: str
    reorder: str
    universe_reorder: bool


def _rows(path: Path, columns: list[str]):
    with path.open(encoding="utf-8", newline="\n") as handle:
        header = handle.readline().rstrip("\n").split("\t")
        if header != columns:
            raise ValueError(f"{path} has columns {header}")
        for number, line in enumerate(handle, start=2):
            cells = line.rstrip("\n").split("\t")
            if len(cells) != len(columns):
                raise ValueError(f"{path}:{number} has {len(cells)} cells")
            yield cells


def load_table(path: Path) -> Table:
    table = Table()
    for name, module, kind, _projection, auxiliary, size, digest, deps in _rows(path, HASH_COLUMNS):
        table.add(name, module, kind, auxiliary == "1", int(size), digest, tuple(map(int, deps.split(","))) if deps else ())
    return table


def load_gold(path: Path) -> list[GoldEntry]:
    entries = [GoldEntry(s, t, r, u == "1") for s, t, r, u in _rows(path, GOLD_COLUMNS)]
    return sorted(entries, key=lambda entry: (entry.source, entry.target))


def exclusion(table: Table, entry: GoldEntry) -> str | None:
    """Why an entry is not in the denominator, or None. The first reason that applies."""
    if entry.source == entry.target:
        return "maps a name to itself"
    rows = [table.index.get(name) for name in (entry.source, entry.target)]
    if None in rows:
        return "a side is not a constant of the environment"
    kinds = [table.kind[row] for row in rows]
    for kind in ("constructor", "recursor", "axiom", "opaque", "quotient"):
        if kind in kinds:
            return f"a side is {'an' if kind[0] in 'ao' else 'a'} {kind}"
    if any(table.auxiliary[row] for row in rows):
        return "a side is auxiliary"
    return None


def score_gold(table: Table, gold: list[GoldEntry]) -> dict:
    excluded: dict[str, Counter] = {"non_reorder": Counter(), "reorder": Counter()}
    pairs: dict[str, list[tuple[int, int]]] = {"non_reorder": [], "reorder": []}
    universe_only = 0
    for entry in gold:
        group = "reorder" if entry.reorder else "non_reorder"
        reason = exclusion(table, entry)
        if reason is not None:
            excluded[group][reason] += 1
            continue
        pairs[group].append((table.index[entry.source], table.index[entry.target]))
        universe_only += entry.universe_reorder and not entry.reorder
    result = {group: _recall(table, pairs[group]) for group in pairs}
    for group in pairs:
        result[group]["excluded"] = dict(sorted(excluded[group].items()))
    result["entries"] = len(gold)
    result["universe_only_reorder"] = universe_only
    result["pairs"] = pairs
    return result


def _recall(table: Table, pairs: list[tuple[int, int]]) -> dict:
    by_kind: dict[str, Counter] = defaultdict(Counter)
    misses = Counter()
    local: list[tuple[int, int]] = []
    for a, b in pairs:
        hit = table.hash[a] == table.hash[b]
        by_kind[table.kind[a]]["pairs"] += 1
        by_kind[table.kind[a]]["recovered"] += hit
        if hit:
            continue
        if table.dep_hashes(a) == table.dep_hashes(b):
            misses["local"] += 1
            local.append((a, b))
        else:
            misses["inherited"] += 1
    recovered = sum(row["recovered"] for row in by_kind.values())
    return {
        "pairs": len(pairs),
        "recovered": recovered,
        "recall": recovered / len(pairs) if pairs else None,
        "by_kind": {kind: dict(by_kind[kind]) for kind in GOLD_KINDS if kind in by_kind},
        "misses": {"local": misses["local"], "inherited": misses["inherited"]},
        "local_rows": local,
    }


def chance_baseline(table: Table, pairs: list[tuple[int, int]], gold: list[GoldEntry], seed: int = SEED) -> dict:
    """Random pairs with the kind and the exact term size of each gold source."""
    pools: dict[str, dict[int, list[int]]] = {kind: defaultdict(list) for kind in GOLD_KINDS}
    for row in range(len(table.name)):
        if not table.auxiliary[row] and table.kind[row] in pools:
            pools[table.kind[row]][table.size[row]].append(row)
    sizes = {kind: sorted(size for size, rows in pool.items() if len(rows) >= 2) for kind, pool in pools.items()}
    known = {frozenset((e.source, e.target)) for e in gold}
    rng = random.Random(seed)
    collisions = 0
    drawn = 0
    other_size = 0
    for source, _ in pairs:
        kind, size = table.kind[source], table.size[source]
        for candidate in _nearest(sizes[kind], size):
            pair = _draw(table, pools[kind][candidate], known, rng)
            if pair is not None:
                drawn += 1
                other_size += candidate != size
                collisions += table.hash[pair[0]] == table.hash[pair[1]]
                break
    return {
        "seed": seed,
        "pairs": drawn,
        "collisions": collisions,
        "rate": collisions / drawn if drawn else None,
        "other_size": other_size,
    }


def _nearest(sizes: list[int], size: int):
    """Sizes by distance, the smaller first on a tie."""
    right = bisect_left(sizes, size)
    left = right - 1
    while left >= 0 or right < len(sizes):
        if right >= len(sizes) or (left >= 0 and size - sizes[left] <= sizes[right] - size):
            yield sizes[left]
            left -= 1
        else:
            yield sizes[right]
            right += 1


def _draw(table: Table, pool: list[int], known: set[frozenset[str]], rng: random.Random) -> tuple[int, int] | None:
    for _ in range(DRAWS):
        a, b = rng.sample(pool, 2)
        if frozenset((table.name[a], table.name[b])) not in known:
            return a, b
    return None


def collision_classes(table: Table) -> list[list[int]]:
    """Two or more counted declarations with one hash. Largest first, then by first name."""
    groups: dict[str, list[int]] = defaultdict(list)
    for row in range(len(table.name)):
        if table.counted(row):
            groups[table.hash[row]].append(row)
    classes = [sorted(rows, key=table.name.__getitem__) for rows in groups.values() if len(rows) >= 2]
    return sorted(classes, key=lambda rows: (-len(rows), table.name[rows[0]]))


def split_explained(table: Table, classes: list[list[int]], gold: list[GoldEntry]) -> tuple[list[list[int]], list[list[int]]]:
    """A class is explained when gold pairs connect all its members."""
    links: dict[int, set[int]] = defaultdict(set)
    for entry in gold:
        a, b = table.index.get(entry.source), table.index.get(entry.target)
        if a is not None and b is not None and a != b:
            links[a].add(b)
            links[b].add(a)
    explained, unexplained = [], []
    for rows in classes:
        members = set(rows)
        seen = {rows[0]}
        stack = [rows[0]]
        while stack:
            for other in links[stack.pop()] & members - seen:
                seen.add(other)
                stack.append(other)
        (explained if seen == members else unexplained).append(rows)
    return explained, unexplained


def missing_twins(table: Table) -> list[int]:
    """No partner, at least one direct dependency, and a partner for every one of them."""
    count = Counter(table.hash)
    rows = [
        row
        for row in range(len(table.name))
        if table.counted(row)
        and count[table.hash[row]] == 1
        and table.deps[row]
        and all(count[table.hash[dep]] >= 2 for dep in table.deps[row])
    ]
    return sorted(rows, key=lambda row: (-len(table.deps[row]), table.name[row]))


def dependents(table: Table) -> Counter:
    return Counter(dep for deps in table.deps for dep in deps)


def build(table: Table, gold: list[GoldEntry], seed: int = SEED) -> dict:
    scored = score_gold(table, gold)
    pairs = scored.pop("pairs")
    users = dependents(table)
    for group in ("non_reorder", "reorder"):
        rows = scored[group].pop("local_rows")
        rows.sort(key=lambda pair: (-users[pair[0]], table.name[pair[0]]))
        scored[group]["local_pairs"] = [
            {"source": table.name[a], "target": table.name[b], "used_by": users[a]} for a, b in rows[:LOCAL_CAP]
        ]
    classes = collision_classes(table)
    explained, unexplained = split_explained(table, classes, gold)
    twins = missing_twins(table)
    recall = scored["non_reorder"]["recall"]
    return {
        "control": {
            **scored,
            "threshold": THRESHOLD,
            "held": recall is not None and recall >= THRESHOLD,
            "chance": chance_baseline(table, pairs["non_reorder"], gold, seed),
        },
        "population": {
            "constants": len(table.name),
            "counted": sum(map(table.counted, range(len(table.name)))),
            "by_kind": dict(sorted(Counter(table.kind).items())),
            "counted_by_kind": dict(sorted(Counter(k for i, k in enumerate(table.kind) if table.counted(i)).items())),
        },
        "classes": {
            "total": len(classes),
            "members": sum(map(len, classes)),
            "sizes": dict(sorted(Counter(map(len, classes)).items())),
            "explained": len(explained),
            "explained_sizes": dict(sorted(Counter(map(len, explained)).items())),
            "unexplained": len(unexplained),
        },
        "unlabelled": [
            [{"name": table.name[r], "module": table.module[r], "kind": table.kind[r]} for r in rows]
            for rows in unexplained[:CAP]
        ],
        "missing_twins_total": len(twins),
        "missing_twins": [
            {"name": table.name[r], "module": table.module[r], "kind": table.kind[r], "deps": len(table.deps[r])}
            for r in twins[:CAP]
        ],
    }
