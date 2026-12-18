/-! Two small theories of one shape, `Alpha` and `Beta`, for the tests of the hole finder.
Core Lean only. `Beta` has every twin except three:

* `alphaLost` has no twin, and its proof uses `alphaRight`, whose twin is there.
* `alphaChain` has no twin, and its proof uses `alphaLost`, so that hole comes first.
* `alphaFixed` rests on an axiom that only `Alpha` has. Its translation does not follow.

`betaLate` has a twin, `alphaLate`. A run that hides `betaLate` must find it again.
`betaEcho` has a twin too, but `betaEarly` is proved from it. A run that hides `betaEcho` must
say that its proof, which uses `betaEarly`, rests on the hidden theorem. -/

universe u

namespace Planted

class Alpha (carrier : Type u) where
  alpha : carrier → carrier → carrier
  base : carrier
  alphaBase : ∀ one : carrier, alpha one base = one
  alphaSwap : ∀ one two : carrier, alpha one two = alpha two one
  alphaGroup : ∀ one two three : carrier, alpha (alpha one two) three = alpha one (alpha two three)
class Beta (carrier : Type u) where
  beta : carrier → carrier → carrier
  root : carrier
  betaRoot : ∀ one : carrier, beta one root = one
  betaSwap : ∀ one two : carrier, beta one two = beta two one
  betaGroup : ∀ one two three : carrier, beta (beta one two) three = beta one (beta two three)

def alphaTwice {carrier : Type u} [Alpha carrier] (one : carrier) : carrier := Alpha.alpha one one
def betaTwice {carrier : Type u} [Beta carrier] (one : carrier) : carrier := Beta.beta one one

theorem alphaRight {carrier : Type u} [Alpha carrier] (one : carrier) : Alpha.alpha one Alpha.base = one :=
  Alpha.alphaBase one
theorem betaRight {carrier : Type u} [Beta carrier] (one : carrier) : Beta.beta one Beta.root = one :=
  Beta.betaRoot one

theorem alphaLeft {carrier : Type u} [Alpha carrier] (one : carrier) : Alpha.alpha Alpha.base one = one :=
  (Alpha.alphaSwap Alpha.base one).trans (alphaRight one)
theorem betaLeft {carrier : Type u} [Beta carrier] (one : carrier) : Beta.beta Beta.root one = one :=
  (Beta.betaSwap Beta.root one).trans (betaRight one)

theorem alphaTwiceBase {carrier : Type u} [Alpha carrier] : alphaTwice (Alpha.base : carrier) = Alpha.base :=
  alphaRight Alpha.base
theorem betaTwiceRoot {carrier : Type u} [Beta carrier] : betaTwice (Beta.root : carrier) = Beta.root :=
  betaRight Beta.root

theorem alphaTwiceRight {carrier : Type u} [Alpha carrier] (one : carrier) :
    Alpha.alpha (alphaTwice one) Alpha.base = alphaTwice one := alphaRight (alphaTwice one)
theorem betaTwiceRight {carrier : Type u} [Beta carrier] (one : carrier) :
    Beta.beta (betaTwice one) Beta.root = betaTwice one := betaRight (betaTwice one)

theorem alphaTurn {carrier : Type u} [Alpha carrier] (one two three : carrier) :
    Alpha.alpha (Alpha.alpha one two) three = Alpha.alpha (Alpha.alpha two one) three :=
  congrArg (fun item => Alpha.alpha item three) (Alpha.alphaSwap one two)
theorem betaTurn {carrier : Type u} [Beta carrier] (one two three : carrier) :
    Beta.beta (Beta.beta one two) three = Beta.beta (Beta.beta two one) three :=
  congrArg (fun item => Beta.beta item three) (Beta.betaSwap one two)

theorem alphaLate {carrier : Type u} [Alpha carrier] (one two : carrier) :
    Alpha.alpha (Alpha.alpha one Alpha.base) two = Alpha.alpha one two :=
  congrArg (fun item => Alpha.alpha item two) (alphaRight one)
theorem betaLate {carrier : Type u} [Beta carrier] (one two : carrier) :
    Beta.beta (Beta.beta one Beta.root) two = Beta.beta one two :=
  congrArg (fun item => Beta.beta item two) (betaRight one)

theorem alphaEarly {carrier : Type u} [Alpha carrier] (one two : carrier) :
    Alpha.alpha one (Alpha.alpha two Alpha.base) = Alpha.alpha one two :=
  congrArg (fun item => Alpha.alpha one item) (alphaRight two)
theorem alphaEcho {carrier : Type u} [Alpha carrier] (one two : carrier) :
    Alpha.alpha one two = Alpha.alpha one (Alpha.alpha two Alpha.base) := (alphaEarly one two).symm
theorem betaEcho {carrier : Type u} [Beta carrier] (one two : carrier) :
    Beta.beta one two = Beta.beta one (Beta.beta two Beta.root) :=
  congrArg (fun item => Beta.beta one item) (betaRight two).symm
theorem betaEarly {carrier : Type u} [Beta carrier] (one two : carrier) :
    Beta.beta one (Beta.beta two Beta.root) = Beta.beta one two := (betaEcho one two).symm

theorem alphaLost {carrier : Type u} [Alpha carrier] (one two : carrier) :
    Alpha.alpha (Alpha.alpha one two) Alpha.base = Alpha.alpha two one :=
  (alphaRight (Alpha.alpha one two)).trans (Alpha.alphaSwap one two)

theorem alphaChain {carrier : Type u} [Alpha carrier] (one two three : carrier) :
    Alpha.alpha (Alpha.alpha (Alpha.alpha one two) Alpha.base) three = Alpha.alpha (Alpha.alpha two one) three :=
  congrArg (fun item => Alpha.alpha item three) (alphaLost one two)

axiom alphaFree {carrier : Type u} [Alpha carrier] (one : carrier) : Alpha.alpha one one = one

theorem alphaFixed {carrier : Type u} [Alpha carrier] (one : carrier) : Alpha.alpha (alphaTwice one) one = one :=
  (congrArg (fun item => Alpha.alpha item one) (alphaFree one)).trans (alphaFree one)

end Planted
