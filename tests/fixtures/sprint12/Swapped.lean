/-! Two small theories that are dual to each other, `Top` and `Bottom`, over one relation that
keeps its name and swaps its arguments. Core Lean only. `key.tsv` is the dictionary.

* `topLost` has no twin. Its proof uses `Rank.chain`, which is its own dual only after its
  arguments are reordered.
* `topChain` has no twin, and its proof uses `topLost`.
* `topWrapped` and `topPointed` have no twin either. Their comments say what they test.
* `topTrap` rests on an axiom that only `Top` has. Its translation does not follow.
* `numbers` speaks of a fixed type and must be left alone.

`bottomLate` is the twin of `topLate`. A run that hides it must find it again. -/

universe u

namespace Swapped

class Rank (carrier : Type u) where
  below : carrier → carrier → Prop
  same : ∀ one : carrier, below one one
  chain : ∀ one two three : carrier, below one two → below two three → below one three

class Top (carrier : Type u) [Rank carrier] where
  top : carrier
  over : ∀ one : carrier, Rank.below one top
class Bottom (carrier : Type u) [Rank carrier] where
  bottom : carrier
  under : ∀ one : carrier, Rank.below bottom one

def Between {carrier : Type u} [Rank carrier] (one two : carrier) : carrier → Prop :=
  fun item => Rank.below one item ∧ Rank.below item two

theorem topSame {carrier : Type u} [Rank carrier] [Top carrier] : Rank.below (Top.top : carrier) Top.top :=
  Top.over Top.top
theorem bottomSame {carrier : Type u} [Rank carrier] [Bottom carrier] : Rank.below (Bottom.bottom : carrier) Bottom.bottom :=
  Bottom.under Bottom.bottom

theorem topLate {carrier : Type u} [Rank carrier] [Top carrier] (one two : carrier)
    (given : Rank.below Top.top one) : Rank.below two one :=
  Rank.chain two Top.top one (Top.over two) given
theorem bottomLate {carrier : Type u} [Rank carrier] [Bottom carrier] (one two : carrier)
    (given : Rank.below one Bottom.bottom) : Rank.below one two :=
  Rank.chain one Bottom.bottom two given (Bottom.under two)

theorem topLost {carrier : Type u} [Rank carrier] [Top carrier] (one two : carrier)
    (given : Rank.below one two) : Rank.below one two ∧ Rank.below one Top.top :=
  ⟨given, Rank.chain one two Top.top given (Top.over two)⟩

theorem topChain {carrier : Type u} [Rank carrier] [Top carrier] (one two : carrier)
    (given : Rank.below one two) : Rank.below one Top.top ∧ Rank.below one two :=
  ⟨(topLost one two given).2, (topLost one two given).1⟩

/-- The relation built anew. Its dual needs the arguments of two arguments of `Rank.mk` to move. -/
theorem topWrapped {carrier : Type u} [Rank carrier] [Top carrier] (one : carrier) :
    @Rank.below carrier ⟨Rank.below, Rank.same, Rank.chain⟩ one Top.top ∧ Rank.below one one := ⟨Top.over one, Rank.same one⟩

/-- Has no entry in the key. Its type is its own dual, so it stays. -/
structure Pointed (carrier : Type u) [Rank carrier] where
  point : carrier

theorem topPointed {carrier : Type u} [Rank carrier] [Top carrier] (given : Pointed carrier) :
    Rank.below given.point Top.top := Top.over given.point

axiom topFree {carrier : Type u} [Rank carrier] [Top carrier] (one : carrier) : Rank.below Top.top one

theorem topTrap {carrier : Type u} [Rank carrier] [Top carrier] (one two : carrier) : Rank.below one two :=
  topLate two one (topFree two)

theorem topTrapped {carrier : Type u} [Rank carrier] [Top carrier] (one : carrier) :
    Rank.below Top.top one ∧ Rank.below one Top.top := ⟨topFree one, Top.over one⟩

instance : Rank Nat := ⟨fun one two => one ≤ two, Nat.le_refl, fun _ _ _ => Nat.le_trans⟩

theorem numbers : Rank.below (3 : Nat) 4 := Nat.le_succ 3

theorem numbersMixed {carrier : Type u} [Rank carrier] [Top carrier] (one : carrier) :
    Rank.below one Top.top ∧ Rank.below (3 : Nat) 4 := ⟨Top.over one, numbers⟩

end Swapped
