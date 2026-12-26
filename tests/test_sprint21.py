"""The search for theorems that nobody has stated: what is counted, and what is chosen for reading."""

from pathlib import Path

import pytest

from consilean.anonhash.sprint21 import Seed, different, read, shares, sifted


def seed(name: str, digest: str = "1", size: int = 9, form: str = "ok") -> Seed:
    return Seed(name, "rewrite", "Algebra", "Order", size, digest, form, ("A",), ("B",))


def test_shares_of_faults() -> None:
    got = shares(["ok", "ok", "loose end|technical", "long"])
    assert got["ok"] == pytest.approx(0.5)
    assert got["faults"] == {"loose end": 0.25, "technical": 0.25, "long": 0.25}
    assert shares([])["ok"] == 0


def test_a_statement_counts_once() -> None:
    a, b, c = seed("a"), seed("b"), seed("c", size=10)
    assert different([a, b, c]) == [a, c]


def test_shards_are_read_with_their_counts(tmp_path: Path) -> None:
    row = "Seed.1.1.0\tdischarge\tAlgebra\tOrder\t12\t77\tok\tA|B\tC\n"
    for shard in ("1", "2"):
        (tmp_path / f"{shard}.tsv").write_text(row.replace("Seed.1", f"Seed.{shard}"))
        (tmp_path / f"{shard}.counts").write_text("made\t1\nno partner\t4\nms\t30\n")
    seeds, counts = read(tmp_path)
    assert [s.name for s in seeds] == ["Seed.1.1.0", "Seed.2.1.0"] and seeds[0].first == ("A", "B")
    assert counts == {"made": 2, "no partner": 8, "ms": 60}


def test_a_repeat_after_simp_is_not_kept(tmp_path: Path) -> None:
    path = tmp_path / "sifted"
    path.write_text("a\tkept\t\t5\t8\t10\nb\tkept\t\t5\t8\t10\nc\tone step\tfoo\t0\t0\t10\nd\tsimp\t\t0\t0\t10\ne\tkept\t\t5\t9\t10\n")
    assert [(n, s) for n, s, *_ in sifted(path)] == [("a", "kept"), ("b", "repeat"), ("c", "one step"), ("d", "simp"), ("e", "kept")]
