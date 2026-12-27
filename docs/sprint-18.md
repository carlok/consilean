# Sprint 18

**Status:** ended on 26 December 2026. The plan below was frozen before any run. The H19 amendment in [`PREREGISTRATION.md`](PREREGISTRATION.md) decides where the two differ.

## Result

**The sprint ended at its second gate. H19 was not tested. No score was computed, for hits or for others, in either half.**

- **Gate 1, enough hits: passed.** The development half has 50 hits and the test half 41, and 30 were needed in each. See [`generated/sprint18-hits.md`](generated/sprint18-hits.md).
- **Gate 2, kernel: failed.** Of the 6,091 seeds to be scored, 6,089 were accepted, with no axiom beyond Lean's three usual ones. Two were refused, and the gate allows none.
- The two are random seeds. All 91 hits were accepted.

### The two refused seeds

`Seed.19.1.396` and `Seed.79.1.34` are not well formed. In both, two types live in universes that would have to be equal, and the generator never settled whether they are. Lean's unifier may put such a question off, and the generator did not ask for the answer before it wrote the seed down. The first comes from `MvPowerSeries.hasSubst_of_constantCoeff_zero` and `Setoid.ext`, the second from `CategoryTheory.ObjectProperty.EssentiallySmall.of_functor` and `CategoryTheory.exists_equivalence_iff_of_locallySmall`.

Two bad seeds among 3,000 could hardly change a share of hits. But the rule was written down before, and it says none.

### A random seed that hit

The pool has 17,454 random seeds, from 50,500 draws that did not all succeed. One of them proves a later theorem in one step: `le_multiplicity_iff_replicate_subperm_primeFactorsList`, of the development half. It was made by rewriting `le_padicValNat_iff_replicate_subperm_primeFactorsList` with `Nat.padicValNat_def`. No theorem of September proves it in one step, so it is a hit in the sense of H17. Its proof in Mathlib does not use these two alone, so it is not among the 50.

**This corrects a claim of Sprint 17.** There a rough count gave one to nine hits in each half for a million random seeds, too few for the gate of H17. It counted only the parents that a later proof names. By that route the development hits here give about 0.4 for a million draws, and at most eight times as many. But other parents can do as well. One hit in 17,454 seeds means about 57 in a million, with a 95% interval from 1.5 to 319. So a million seeds may or may not be enough, and one hit cannot decide it.

### Looked at again in Sprint 20

[Sprint 20](sprint-20.md) found two faults in the programs used here, and this sprint's hits went through the repaired ones on 27 December 2026.

- **The one-step test could say yes without a proof.** All 91 hits and the random seed above have proofs that the kernel accepts. The 17,454 random seeds were compared with the later theorems again, and the one hit is still the only one.
- **The lookup table missed some theorems.** With the repaired one, 6 of the 91 hits follow in one step from September's library, 4 of the development half and 2 of the test half. By the rule above they should not have counted. Gate 1 would still have passed, with 46 and 39.

### What is ready

Everything the scores read has been computed and not looked at: the effort of automation on every seed, the proofs that use each parent, and the constants of each statement. What is missing is a rule for seeds that the kernel refuses. That is for a new hypothesis, written down first. It is H20, tested in [Sprint 19](sprint-19.md).

## Question

The one of Sprints [16](sprint-16.md) and [17](sprint-17.md), which both ended before it could be tested. Can a cheap score, computed from September's Mathlib only, tell the combinations of theorems that Mathlib later added from random ones?

## What changes

- **The gate on the generator is gone.** It asked for 0.90 of hidden theorems, a bar from the time when a million random seeds had to reach everything. Now the hits come from known parents, and what counts is that there are enough of them. The generator of Sprint 17 rebuilds 0.73 of the old hidden theorems and is not changed again.
- **The scores are fixed now,** formulas and limits included. Sprint 17 wanted to settle them on the development half. Only their weights are still fitted there.
- **A hit has to be a seed that random drawing can make.** Otherwise the score could win by seeing the difference between two ways of making seeds.

Everything else is as in Sprint 17: the later theorems, the halves, the 3,000 others for each half, the three dull scores, the thresholds, and a test half that is scored once.

## Order of work

1. Build the hits. At least 30 in each half, or the sprint ends as *undecided*.
2. Draw the others.
3. Check every seed with the kernel in a second process.
4. Compute the scores, fit the weights on the development half, and commit them.
5. Score the test half once.

## If it works

Then the large run comes next, with the score steering the drawing. This sprint also gives the number of hits to expect from a million random draws, so that its cost is known before anything is rented. If the score fails, more seeds would not help.

## Cost

A few hours on the laptop, six threads and at most 16 GB of memory. No download, no rented machine, no language model.
