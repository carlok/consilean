"""The changes of the seed generator, counted."""

import pytest

from consilean.anonhash.sprint17 import CHANGES, PLANTED, count, planted, read, render
from consilean.ingest.corpus import repo_root


def line(rule: str, name: str, logic: str, *yes: int) -> str:
    return "\t".join([rule, name, "A", "B", logic, *(f"2:{'yes' if y else 'no'}" for y in yes)])


ROWS = read("\n".join([
    line("discharge", "x", "-", 0, 0, 1, 1, 1),
    line("rewrite", "y", "-", 0, 1, 0, 0, 1),
    line("rewrite", "z", "logic", 1, 1, 1, 1, 1),
]))


def test_general_logic_is_left_out_unless_asked_for() -> None:
    assert count(ROWS, 3) == (1, 2)
    assert count(ROWS, 3, logic=True) == (2, 3)
    assert count(ROWS, 3, rule="rewrite") == (0, 1)


def test_a_row_with_a_missing_result_is_refused() -> None:
    with pytest.raises(ValueError):
        read(line("rewrite", "y", "-", 1))


def test_the_table_says_that_the_sprint_ends() -> None:
    text = render(ROWS)
    assert "**1 of 2**" in text and "the sprint ends here" in text
    assert "| rewrite | `y` | `A` | `B` |" in text and "`z`" not in text


def test_the_hidden_theorems_of_sprint_16_can_be_read() -> None:
    rows = planted((repo_root() / PLANTED).read_text(encoding="utf-8"))
    assert len(rows) == 200
    assert sum(r[4] == "rebuilt" for r in rows) == 82
    assert len(CHANGES) == 5
