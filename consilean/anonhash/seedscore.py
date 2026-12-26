"""H17 to H19: the scores of seeds and how hits rank among the others. No Lean, no model calls, no files."""

from __future__ import annotations

import math
from collections import Counter
from dataclasses import dataclass

FEATURES = ("surprise", "use", "bridge")
DULL = ("short", "common", "popular")
TOP = 0.10


@dataclass(frozen=True)
class Seed:
    """What the scores read. `parents` are rows of library theorems, the newest parent last."""

    name: str
    parents: tuple[int, ...]
    size: int
    spent: int
    constants: tuple[str, ...]


def rarity(statements: list[set[str]]) -> dict[str, float]:
    """How rare each constant is among the statements of the library."""
    seen = Counter(c for constants in statements for c in constants)
    return {c: math.log(len(statements) / n) for c, n in seen.items()}


def distance(a: set[str], b: set[str], rare: dict[str, float]) -> float:
    """1 when two statements share nothing, 0 when they have the same constants. Rare constants weigh more."""
    total = sum(rare.get(c, 0.0) for c in a | b)
    return 1.0 - sum(rare.get(c, 0.0) for c in a & b) / total if total else 0.0


def values(seed: Seed, users: dict[int, frozenset[int]], statements: list[set[str]], rare: dict[str, float]) -> dict[str, float]:
    """The three scores and the three dull ones. Higher is meant to be better for each."""
    *before, last = seed.parents
    none: frozenset[int] = frozenset()
    together = [len(users.get(p, none) & users.get(last, none)) for p in before]
    apart = [distance(statements[p], statements[last], rare) for p in before]
    weights = [rare.get(c, 0.0) for c in seed.constants]
    return {
        "surprise": math.log(1 + seed.spent) - math.log(seed.size),
        "use": math.log(1 + sum(together) / len(together)),
        "bridge": sum(apart) / len(apart),
        "short": -float(seed.size),
        "common": -sum(weights) / len(weights) if weights else 0.0,
        "popular": sum(math.log(1 + len(users.get(p, none))) for p in seed.parents) / len(seed.parents),
    }


def fit(rows: list[dict[str, float]], hit: list[bool], *, steps: int = 200, ridge: float = 1.0) -> dict:
    """Logistic regression by Newton's method on standardised features. Hits and others weigh the same in total."""
    n, k = len(rows), len(FEATURES)
    mean = [sum(r[f] for r in rows) / n for f in FEATURES]
    spread = [math.sqrt(sum((r[f] - m) ** 2 for r in rows) / n) or 1.0 for f, m in zip(FEATURES, mean, strict=True)]
    xs = [[(r[f] - m) / s for f, m, s in zip(FEATURES, mean, spread, strict=True)] + [1.0] for r in rows]
    hits = sum(hit)
    weight = [n / (2 * hits) if h else n / (2 * (n - hits)) for h in hit]
    beta = [0.0] * (k + 1)
    for _ in range(steps):
        gradient = [-ridge * b for b in beta[:k]] + [0.0]
        hessian = [[ridge if i == j and i < k else 0.0 for j in range(k + 1)] for i in range(k + 1)]
        for x, h, w in zip(xs, hit, weight, strict=True):
            p = 1 / (1 + math.exp(-max(-30.0, min(30.0, sum(b * v for b, v in zip(beta, x, strict=True))))))
            for i in range(k + 1):
                gradient[i] += w * (h - p) * x[i]
                for j in range(k + 1):
                    hessian[i][j] += w * p * (1 - p) * x[i] * x[j]
        step = solve(hessian, gradient)
        beta = [b + s for b, s in zip(beta, step, strict=True)]
        if max(map(abs, step)) < 1e-9:
            break
    return {"mean": mean, "spread": spread, "weights": beta[:k]}


def solve(a: list[list[float]], b: list[float]) -> list[float]:
    """Gaussian elimination with pivots."""
    m = [[*row, v] for row, v in zip(a, b, strict=True)]
    for i in range(len(m)):
        p = max(range(i, len(m)), key=lambda r: abs(m[r][i]))
        m[i], m[p] = m[p], m[i]
        for r in range(len(m)):
            if r != i:
                f = m[r][i] / m[i][i]
                m[r] = [x - f * y for x, y in zip(m[r], m[i], strict=True)]
    return [row[-1] / row[i] for i, row in enumerate(m)]


def combined(row: dict[str, float], model: dict) -> float:
    return sum(w * (row[f] - m) / s for f, w, m, s in zip(FEATURES, model["weights"], model["mean"], model["spread"], strict=True))


def share_on_top(hits: list[float], others: list[float]) -> float:
    """The share of hits that score higher than nine tenths of the others. An equal score is not higher."""
    line = sorted(others)[math.ceil(len(others) * (1 - TOP)) - 1]
    return sum(h > line for h in hits) / len(hits)


def interval(k: int, n: int, z: float = 1.96) -> tuple[float, float]:
    """Wilson's 95% interval for a share."""
    p, d = k / n, 1 + z * z / n
    middle, half = (p + z * z / (2 * n)) / d, z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return middle - half, middle + half
