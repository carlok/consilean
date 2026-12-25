"""Which theorems count as later, and which of those are within reach."""

from consilean.anonhash.sprint16 import Constant, Premises, count, half, later_theorems, load_uses, premises


def theorem(module: str = "Mathlib.A", *, auxiliary: bool = False) -> Constant:
    return Constant(module, "theorem", auxiliary)


OLD = {
    "a": theorem(),
    "b": theorem(),
    "a._simp_1": theorem(auxiliary=True),
    "d": Constant("Mathlib.A", "definition", False),
    "d.eq_1": theorem(auxiliary=True),
    "Eq.trans": theorem("Init.Core"),
}
NEW = OLD | {"t": theorem(), "t._proof_1": theorem(auxiliary=True), "u": theorem(), "e": Constant("Mathlib.A", "definition", False)}


def test_a_later_theorem_is_new_and_could_be_stated() -> None:
    new = NEW | {
        "core": theorem("Init.Core"),
        "_private.Mathlib.A.0.p": theorem(),
        "same": theorem(),
        "needs": theorem(),
    }
    here = {name: (f"k{name}", "") for name in new} | {"same": ("ka", ""), "needs": ("kn", "e")}
    assert later_theorems(OLD, new, {"ka", "kb"}, here) == ["t", "u"]


def test_auxiliary_constants_are_replaced_and_init_is_apart() -> None:
    uses = {"t": ([], ["a", "a._simp_1", "d", "d.eq_1", "Eq.trans", "t._proof_1"]), "t._proof_1": (["d"], ["b"])}
    assert premises("t", OLD, NEW, uses) == Premises(frozenset({"a", "b"}), frozenset({"Eq.trans"}), frozenset())


def test_a_newer_theorem_blocks_unless_it_is_replaced_by_its_proof() -> None:
    uses = {"t": ([], ["a", "u"]), "u": (["e"], ["b"])}
    assert premises("t", OLD, NEW, uses).newer == {"u"}
    assert premises("t", OLD, NEW, uses, through=True) == Premises(frozenset({"a", "b"}), frozenset(), frozenset())
    uses["u"] = ([], ["b", "e"])
    assert premises("t", OLD, NEW, uses, through=True).newer == {"e"}


def test_the_count_leaves_out_none_and_more_than_four() -> None:
    def used(n: int, glue: int = 0, newer: int = 0) -> Premises:
        return Premises(*(frozenset(f"{kind}{i}" for i in range(k)) for kind, k in (("o", n), ("g", glue), ("n", newer))))

    got = count({"p": used(0, 2), "q": used(1), "r": used(4, 1), "s": used(5), "t": used(2, 0, 1)})
    assert got == {"later": 5, "newer": 1, "within": 2, "within_with_init": 2, "none": 1, "sizes": {"0": 1, "1": 1, "4": 1, "5": 1}}


def test_the_halves_do_not_change() -> None:
    assert [half(name) for name in ("a", "b", "Nat.add_comm")] == ["development", "test", "test"]


def test_a_line_splits_at_the_empty_cell(tmp_path) -> None:
    path = tmp_path / "uses.tsv"
    path.write_text("t\tA\tB\t\tc\n«x y»\t\n", encoding="utf-8")
    assert load_uses(path) == {"t": (["A", "B"], ["c"]), "«x y»": ([], [])}
