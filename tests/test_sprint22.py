"""The choices of Sprint 22: which seeds are looked at, which are read, and how two readers are counted."""

from pathlib import Path

import pytest

from consilean.anonhash.sprint16 import half
from consilean.anonhash.sprint22 import (
    KEPT_BACK,
    MATHLIB,
    RANDOM,
    SHORT,
    Seed,
    Shares,
    by_length,
    different,
    grades,
    is_listed,
    mark,
    parse,
    picked,
    shown,
    sound,
    tally,
)

ROW = "Seed.10000.1.3\tdischarge\tTopology\tOrder\t42\t77\tok\tA.b\tC.d|E.f\tCompactT2.Projective\t4\n"


def line(*items: tuple[str, str]) -> list[tuple[str, tuple[str, ...]]]:
    return [(name, tuple(notions.split("|"))) for name, notions in items]


def passing(*names: str) -> dict[str, tuple[str, str]]:
    return {n: ("kept", n) for n in names}


def test_a_row_is_read() -> None:
    s = parse(ROW)
    assert s == Seed("Seed.10000.1.3", ("Topology", "Order"), 42, "77", "ok", (("A.b",), ("C.d", "E.f")), ("CompactT2.Projective",), (4,))
    assert s.behind == ("A.b", "C.d", "E.f")
    assert not is_listed(s)


def test_every_notion_has_to_be_in_the_range() -> None:
    fields = ROW.rstrip("\n").split("\t")
    assert is_listed(parse("\t".join([*fields[:9], "X|Y", "5|59"])))
    assert not is_listed(parse("\t".join([*fields[:9], "X|Y", "5|60"])))


def test_a_statement_counts_once_and_not_if_a_lower_level_has_it() -> None:
    a = parse(ROW)
    b = parse(ROW.replace(".3\t", ".4\t"))
    c = parse(ROW.replace("\t77\t", "\t78\t"))
    assert list(different([a, b, c], {("78", 42)})) == [a]


def test_short_ones_come_first() -> None:
    a, b = parse(ROW), parse(ROW.replace("\t42\t", "\t41\t"))
    assert by_length([a, b]) == [b, a]


def test_a_notion_has_at_most_its_share() -> None:
    todo = line(("a", "X"), ("b", "X"), ("c", "X"), ("d", "Y"))
    assert Shares().take(todo, passing("a", "b", "c", "d"), 3, 2) == ["a", "b", "d"]


def test_with_two_notions_each_has_a_share() -> None:
    todo = line(("a", "X|Y"), ("b", "X|Z"), ("c", "Z|Y"), ("d", "X|W"))
    assert Shares().take(todo, passing("a", "b", "c", "d"), 4, 2) == ["a", "b", "c"]


def test_a_seed_that_was_passed_over_need_not_have_been_looked_at() -> None:
    todo = line(("a", "X"), ("b", "X"), ("c", "Y"))
    assert Shares().take(todo, passing("a", "c"), 2, 1) == ["a", "c"]


def test_nothing_is_taken_after_a_seed_that_was_not_looked_at() -> None:
    todo = line(("a", "X"), ("b", "Y"), ("c", "Z"))
    shares = Shares()
    assert shares.take(todo, passing("a", "c"), 3, 2) == ["a"]
    assert shares.cut


def test_a_list_that_is_cut_short_names_what_can_still_be_needed() -> None:
    # The random list has used up X and one place of Y. The short list by itself is long enough with a, b, but together they need d.
    states = passing("r", "s", "a", "b")
    shares = Shares()
    assert shares.take(line(("r", "X"), ("s", "X|Y")), states, 2, 2) == ["r", "s"]
    short = line(("a", "X"), ("b", "Y"), ("c", "Y"), ("d", "Z"), ("e", "Z"))
    assert Shares().take(short, states, 2, 2) == ["a", "b"]
    assert shares.take(short, states, 2, 2) == ["b"]
    assert shares.rest == line(("d", "Z"), ("e", "Z"))
    # Each round looks at one of them at least, so the rounds end.
    after = Shares()
    after.take(line(("r", "X"), ("s", "X|Y")), states, 2, 2)
    assert after.take(short, states | passing("d"), 2, 2) == ["b", "d"]
    assert not after.cut


def test_the_share_does_not_grow_if_the_list_was_only_cut_short() -> None:
    todo = line(("a", "X"), ("b", "X"), ("c", "X"), ("d", "Y"))
    shares = Shares()
    assert picked(todo, passing("a", "b", "c"), 3, shares) == ["a", "b"]
    assert shares.cut


def test_a_refused_seed_is_marked() -> None:
    rows = ["a\tkept\t\t7\t3\t1", "b\tkept\t\t8\t3\t1"]
    assert mark(rows, {"b"}) == [rows[0], "b\trefused\t\t8\t3\t1"]


def test_failures_and_repeats_after_simp_are_not_taken() -> None:
    states = {"a": ("kept", "same"), "b": ("kept", "same"), "c": ("simp", ""), "d": ("kept", "other")}
    assert Shares().take(line(("a", "X"), ("b", "Y"), ("c", "Z"), ("d", "W")), states, 4, 2) == ["a", "d"]


def test_the_share_grows_in_rounds() -> None:
    todo = line(*((n, "X") for n in "abcde"), ("f", "Y"))
    assert picked(todo, passing(*"abcdef"), 5, Shares()) == ["a", "b", "f", "c", "d"]


def test_a_second_list_leaves_out_the_first_but_has_new_shares() -> None:
    todo = line(("a", "X"), ("b", "X"), ("c", "X"))
    first = Shares()
    assert first.take(todo, passing("a", "b", "c"), 1, 2) == ["a"]
    assert Shares(first).take(todo, passing("a", "b", "c"), 3, 2) == ["b", "c"]


def test_the_kernel_and_the_axioms_decide() -> None:
    assert sound(["a\taccepted\tpropext", "b\trefused\t", "c\taccepted\tsorryAx", "d\taccepted\t"]) == {"a", "d"}


def test_both_readers_have_to_agree_that_it_is_worth_stating() -> None:
    counted = tally([(SHORT, 2, 3), (SHORT, 2, 1), (RANDOM, 0, 1), (MATHLIB, 3, 3)])
    assert counted[SHORT] == {"read": 2, "1 from both": 2, "2 from both": 1, "3 from both": 0, "2 from one": 1}
    assert counted[RANDOM]["1 from both"] == 0
    assert counted[MATHLIB]["3 from both"] == 1


def test_every_statement_needs_a_grade(tmp_path: Path) -> None:
    file = tmp_path / "grades.tsv"
    file.write_text("1\t2\tclean\n2\t0\n", encoding="utf-8")
    assert grades(file, 2) == [(2, "clean"), (0, "")]
    with pytest.raises(SystemExit):
        grades(file, 3)
    file.write_text("1\t4\n", encoding="utf-8")
    with pytest.raises(SystemExit):
        grades(file, 1)


def test_the_report_keeps_back_what_sprint_16_keeps_back() -> None:
    names = [f"Some.theorem{i}" for i in range(20)]
    hidden, open_ = (next(n for n in names if half(n) == side) for side in ("test", "development"))
    assert shown(hidden, set(names)) == KEPT_BACK
    assert shown(hidden, set()) == f"`{hidden}`"
    assert shown(open_, set(names)) == f"`{open_}`"
