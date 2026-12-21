"""Theorems as evidence for a link."""

from pathlib import Path

import pytest

from consilean.anonhash import evidence


class Library:
    def is_made(self, name: str) -> bool:
        return name.endswith(".mk")


LINKS = {("A", "B"), ("C", "D")}


def row(source: str, target: str, same: str) -> dict[str, str]:
    return {"kind": "pair", "source": source, "target": target, "same": same}


def test_votes_come_from_statements_and_skip_what_needs_no_link() -> None:
    inside = {"a1": {"A"}, "b1": {"B.mk"}, "a2": {"A", "C"}, "a3": {"B"}, "free": {"A"}, "x": {"A.other"}}
    of = evidence.owners(Library(), LINKS, {"A", "B", "B.mk", "C", "A.other"})
    assert of["B.mk"] == [("A", "B")] and of["A.other"] == []
    rows = [row("a1", "b1", "same"), row("a2", "q", "same"), row("a3", "q", ""), row("free", "q", "same"), row("x", "q", "same"), {**row("a1", "", ""), "kind": "hole"}]
    assert evidence.count(rows, {("free", "q")}, inside, of) == {("A", "B"): [2, 1], ("C", "D"): [1, 0]}


@pytest.mark.parametrize(("good", "bad", "result"), [(3, 0, True), (2, 0, False), (3, 3, False), (4, 3, True), (0, 5, False)])
def test_the_rule(good: int, bad: int, result: bool) -> None:
    assert evidence.supported(good, bad) is result


def test_summary_counts_every_link_once() -> None:
    table = evidence.summary({"g": {"links": [("A", "B"), ("C", "D"), ("E", "F"), ("G", "H")], "votes": {("A", "B"): [3, 1], ("C", "D"): [0, 2], ("E", "F"): [1, 1]}}})["g"]
    assert table == {"links": 4, "supported": 1, "too few or too mixed": 1, "only against": 1, "unmentioned": 1, "share": 0.25}


def test_links_are_written_both_ways(tmp_path: Path) -> None:
    evidence.write_links([{"source": "a", "target": "b", "found_order": "1 2"}], tmp_path / "x")
    assert (tmp_path / "x.links").read_text().splitlines()[1:] == ["a\tb\t1 2\t0", "b\ta\t1 2\t0"]


def test_slow_pairs_are_named_by_their_prefix() -> None:
    assert evidence.slow(["4", "pair", "WeierstrassCurve.a", "b", ""]) and evidence.slow(["4", "pair", "a", "FormalGroup.b", ""])
    assert not evidence.slow(["1", "link", "WeierstrassCurve.a", "b", ""]) and not evidence.slow(["4", "pair", "a", "b", ""])
