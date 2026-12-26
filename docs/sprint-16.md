# Sprint 16

**Status: frozen on 25 December 2026, before any code or run.** The definitions are the H17 amendment in [`PREREGISTRATION.md`](PREREGISTRATION.md), and that text decides where the two differ.

## Result

**The sprint ended at its second gate. H17 was not tested, so nothing is known yet about the score.**

- **Gate 1, reach: passed.** 1,353 of the 5,251 later theorems are within reach, where 100 were needed. See [`generated/sprint16-reach.md`](generated/sprint16-reach.md).
- **Gate 2, planted seeds: failed.** Given the right parents, the generator rebuilt 82 of 200 hidden theorems, where 180 were needed: 54 of 100 by rule 1 and 28 of 100 by rule 2. See [`generated/sprint16-planted.md`](generated/sprint16-planted.md).
- Gates 3 and 4 and the predictions were not run. No seed was compared with a later theorem, so both halves of the later theorems are still unused for that.

The preregistration says that a failed gate ends the sprint. The generator was not changed and tried again.

**Correction, 26 December 2026.** Sprint 17 found three errors in the code of this gate. With them corrected the same rules rebuild 89 of the 200, not 82. The gate still fails. See [`sprint-17.md`](sprint-17.md).

### Why it missed

This comes from reading the list of misses. No cause was tested.

- **Rule 2 keeps the variables of A fixed.** `Polynomial.natTrailingDegree_C` rewrites a bound by a general degree at the degree `0`. A generator that never puts `0` for that variable cannot find it.
- **Many proofs of one step need a definition unfolded,** such as a composition or an order read backwards. The one-step test unfolds only reducible definitions.
- **Some planted proofs hang on general logic,** such as `Eq.symm`, `funext` or `Exists.choose_spec`. Their conclusions fit almost anything, and rule 1 has little to hold on to.

So the generator is too narrow, or the shape chosen for the planted theorems is too wide, or both. The gate does not tell these apart.

### What else was learned

- On a sample of 10,000 theorems the generator made about 1,000 seeds in half a minute. With all 304,332 theorems it did not finish loading before it was stopped, because the laptop was overloaded. Its speed at full size is not known.
- The plan said that nothing had to be downloaded. That was wrong: the image with the older Lean was gone, and Lean 4.34.0 was downloaded again.

The plan follows as it was frozen.

## Question

Combine theorems mechanically and you get many true statements that nobody wants. Can a cheap score, computed without looking ahead, pick out the ones Mathlib later added? If not, making a million of them is pointless.

## Seeds

A seed is a theorem made from Mathlib v4.34.0 (September 2026) by one rule: use theorem B to discharge a hypothesis of theorem A, or to rewrite its conclusion.

- **Level 1** combines two library theorems. **Levels 2 and 3** combine a seed of the level below with another library theorem.
- Parents are drawn at random with a fixed seed. In half of the draws they come from different top-level areas. The score plays no part here.
- A seed is dropped if September's Mathlib has its statement, or if `simp` or one library theorem proves it.
- Generation stops at one million seeds or after 8 hours. No language model is used, since it may have read the later library.

## Hits

A *later theorem* is one that v4.37.1 has under a new name, with a statement that September lacked but could express. There are 5,254 in Mathlib, leaving out private and auxiliary ones. A fixed hash of the name puts each in a development half or a test half.

A seed is a *hit* if it proves a later theorem in one step and no September theorem does.

## Scores, from September only

1. **Surprise:** how long bounded automation needs to prove the seed, divided by the length of its statement.
2. **Use:** how many September proofs already use both parents.
3. **Bridge:** how far apart the parents sit in the dependency graph.

The development half fixes how the three are combined. The combination is then frozen.

## Gates

1. **Reach.** Count the later theorems whose proof uses at most four September theorems and nothing newer. This is a rough ceiling for three levels. Under 100: stop.
2. **Planted seeds.** Given the right parents, the generator rebuilds at least 0.90 of 200 hidden one-step theorems.
3. **Kernel.** A second process checks every scored seed again. None may be refused or use a new axiom.
4. **Enough hits.** Each half needs at least 30 hits. A program reports only the test count. Fewer: H17 is *undecided*, not missed.

## Predictions

The score ranks all test hits together with 3,000 random seeds that are not hits. The program that scores does not know which are which. H17 holds if both are true:

- At least **0.50** of the hits score above nine tenths of the non-hits. Chance gives 0.10, so this is the factor of five.
- That share is at least **1.5** times the share reached by the better of two dull scores: shortest statement, and most common constants.

Both thresholds are guesses. The test half is scored once.

## Cost

About 20 GB of disk, at most 24 GB of memory, no download, no rented machine. The runs should take one or two nights.

## Limits

- Three months of additions show what people worked on, not what is worth having.
- A hit is a statement somebody wanted, not a deep one.
- Seen before writing: the counts above and 25 names of later theorems, drawn at random.

## Afterwards

If H17 holds, Sprint 17 keeps the best seventh at each level and goes up to level 8. If it misses, the score is the problem, and more seeds will not help. No claim of new mathematics is made.
