"""The report and the tables must agree."""

import re

from consilean.anonhash import paper
from consilean.ingest.corpus import repo_root


def test_the_numbers_of_the_report_are_those_of_the_tables() -> None:
    root = repo_root()
    assert (root / "paper" / "numbers.tex").read_text(encoding="utf-8") == paper.render(paper.numbers(root / "docs" / "generated"))


def test_every_number_the_report_uses_exists() -> None:
    root = repo_root()
    used = set(re.findall(r"\\n([A-Z][A-Za-z]+)", (root / "paper" / "mirrors.tex").read_text(encoding="utf-8")))
    assert used and used <= set(paper.numbers(root / "docs" / "generated"))
