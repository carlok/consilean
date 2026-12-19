/-! Definitions over one relation that keeps its name and swaps its arguments. Core Lean only.
`key.tsv` has entries for the relation and for nothing else. The learner must find the rest.

* `highest` and `lowest` are dual. `highPair` and `lowPair` are built on them.
* `stepUp` and `stepDown` are dual with two arguments swapped.
* `High` and `Low` are the same as structures, and `highPoint` and `lowPoint` carry a proof.
* `peak` has two equal candidates, `dipOne` and `dipTwo`.
* `joined` and `parted` are dual once two variables inside the statement trade places.
* `loop`, `lonely` and `symmetric` are their own duals, the last two up to the order of hypotheses.
* `between` is its own dual only after the sides of an `and` trade places. It gets nothing.

`topLost` uses `highest`, and has no twin. With the learned entries it is a hole. -/

universe u

namespace Linked

class Rank (carrier : Type u) where
  below : carrier → carrier → Prop
  same : ∀ one : carrier, below one one
  chain : ∀ one two three : carrier, below one two → below two three → below one three

variable {carrier : Type u} [Rank carrier]

def highest (one : carrier) : Prop := ∀ two : carrier, Rank.below two one
def lowest (one : carrier) : Prop := ∀ two : carrier, Rank.below one two

def highPair (one two : carrier) : Prop := highest one ∧ highest two
def lowPair (one two : carrier) : Prop := lowest one ∧ lowest two

def stepUp (one two : carrier) : Prop := Rank.below one two ∧ highest two
def stepDown (one two : carrier) : Prop := Rank.below one two ∧ lowest one

structure High (one : carrier) : Prop where
  over : ∀ two : carrier, Rank.below two one
structure Low (one : carrier) : Prop where
  under : ∀ two : carrier, Rank.below one two

theorem highUse {one : carrier} (fact : High one) : highest one := fact.over
theorem lowUse {one : carrier} (fact : Low one) : lowest one := fact.under

def highPoint (one : carrier) (fact : High one) : { two : carrier // highest two } := ⟨one, highUse fact⟩
def lowPoint (one : carrier) (fact : Low one) : { two : carrier // lowest two } := ⟨one, lowUse fact⟩

def peak (one two : carrier) : Prop := ∀ three : carrier, Rank.below three one ∧ Rank.below three two
def dipOne (one two : carrier) : Prop := ∀ three : carrier, Rank.below one three ∧ Rank.below two three
def dipTwo (one two : carrier) : Prop := ∀ three : carrier, Rank.below one three ∧ Rank.below two three

def joined (one : carrier) : Prop := ∀ two three : carrier, Rank.below two three → Rank.below three one
def parted (one : carrier) : Prop := ∀ two three : carrier, Rank.below two three → Rank.below one two

def loop (one : carrier) : Prop := Rank.below one one
def lonely (one : carrier) : Prop := ∀ two : carrier, Rank.below one two → Rank.below two one → one = two
def symmetric (one two : carrier) : Prop := Rank.below one two → Rank.below two one → highest one → lowest one → one = two
def between (one two three : carrier) : Prop := Rank.below one two ∧ Rank.below two three

theorem topLost (one two : carrier) (given : highest one) (more : Rank.below one two) : highest two :=
  fun three => Rank.chain three one two (given three) more

end Linked
