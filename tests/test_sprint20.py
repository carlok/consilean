"""Two ways of drawing, compared by the later theorems that they prove."""

import pytest

from consilean.anonhash.sprint20 import NO_PROOF, Proof, compare, complete, poisson, render, second_look, tail, third_look, verdicts


def test_only_pairs_of_shards_count() -> None:
    assert complete({"even.1000", "used.1000", "even.1001", "used.1002"}) == [1000]


def test_the_exact_test_and_interval() -> None:
    assert tail(5, 5) == pytest.approx(2 / 32)
    assert tail(3, 6) == 1.0 and tail(0, 0) == 1.0
    assert poisson(1) == pytest.approx((0.0253, 5.572), abs=1e-3)
    assert poisson(0) == pytest.approx((0.0, 3.689), abs=1e-3)


def test_both_predictions_and_the_gate() -> None:
    names = [f"t{i}" for i in range(40)]
    got = compare({"even": set(names[:5]), "used": set(names[:20])})
    assert got["decided"] and got["both"] == 5 and got["holds"] == [True, True]
    # Twice as many, but few: the first prediction holds and the second does not.
    got = compare({"even": set(names[:5]), "used": set(names[5:15])})
    assert got["decided"] and got["holds"] == [True, False]
    # Never proved by either arm is no success, and too few is undecided.
    assert compare({"even": set(), "used": set()})["holds"] == [False, False]
    assert not compare({"even": set(names[:2]), "used": set(names[:9])})["decided"]
    assert compare({"even": set(names[:20]), "used": set(names[:5])})["holds"] == [False, False]


def test_the_report_names_no_theorem_of_the_test_half() -> None:
    from consilean.anonhash.sprint16 import half

    names = [f"Foo.bar{i}" for i in range(12)]
    proofs = [Proof(f"Seed.used.1000.1.{i}", "hit", "rewrite", 9, ("A", "B"), n) for i, n in enumerate(names)]
    arm = {"draws": 1000, "seeds made": 400, "hours of work": 1.0, "seeds that prove a later theorem": 12, "not counted": {"simp": 2},
           "refused by the kernel": 0, "seeds that hit": 12, "later theorems": 12, "by half": {"development": 6, "test": 6},
           "different pairs of parents": 1, "different first parents": 1, "named by the later proof": 0, "a million draws": [1.0, 2.0, 3.0]}
    text = render({"arms": {"even": arm, "used": arm}, "claimed": {"even": 0, "used": 61}} | compare({"even": set(), "used": set(names)}), {"even": [], "used": proofs})
    assert "**H21 holds.**" in text and "the count was 61 and 0" in text
    for n in names:
        assert (f"`{n}`" in text) == (half(n) == "development")


def test_the_coarse_table_has_the_last_word() -> None:
    p = Proof("s", "hit", "rewrite", 9, ("A", "B"), "t")
    assert second_look(p, {("s", "t"): "hit"}) == p
    assert second_look(p, {("s", "t"): "one step"}).state == "one step, by the coarse table"
    simp = Proof("s", "simp", "rewrite", 9, ("A", "B"), "u")
    assert second_look(simp, {}) == simp


def test_a_hit_needs_a_proof_that_the_kernel_accepts() -> None:
    verdict = verdicts(["s\tt\tproved\t\t\t", "s\tu\trefused\t\t\t", "r\tt\tproved\tA\t\tsimp", "q\tt\tproved\t\tB\t", "p\tt\tproved\t\tB\tsimp"])
    assert list(verdict.values()) == ["hit", NO_PROOF, "one step", "later theorem in one step", "simp"]
    p = Proof("s", "hit", "rewrite", 9, ("A", "B"), "u")
    assert third_look(p, verdict).state == NO_PROOF
    simp = Proof("s", "simp", "rewrite", 9, ("A", "B"), "u")
    assert third_look(simp, verdict) == simp
