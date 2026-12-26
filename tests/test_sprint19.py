"""Refused seeds are skipped, and nothing else moves."""

import random

from consilean.anonhash.sprint18 import Row, choose
from consilean.anonhash.sprint19 import refused

RULE = (1, "rewrite")


def test_an_axiom_too_many_counts_as_refused() -> None:
    lines = ["a\taccepted\tpropext Quot.sound", "b\trefused\t", "c\taccepted\tpropext sorryAx", "d\taccepted\t"]
    assert refused(lines) == ({"a", "b", "c", "d"}, {"b", "c"})


def test_the_next_seed_takes_the_place_of_a_refused_one() -> None:
    found = {h: [Row("Hit.0", RULE, ("a", "b"), "later")] for h in ("development", "test")}
    drawn = [Row(f"s{i}", RULE, ("a", "b")) for i in range(30)]

    def names(bad: frozenset[str]) -> list[str]:
        others = choose(found, drawn, 10, random.Random(0), bad)
        return [r.name for h in ("development", "test") for r in others[h]]

    before = names(frozenset())
    after = names(frozenset({before[3], before[12]}))
    kept = [n for n in before if n not in (before[3], before[12])]
    assert after[:18] == kept and len(set(after)) == 20 and not set(after[18:]) & set(before)
