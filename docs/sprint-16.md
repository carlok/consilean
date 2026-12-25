# Sprint 16 (plan)

**Status: frozen on 25 December 2026, before any code or run.** The definitions are the H17 amendment in [`PREREGISTRATION.md`](PREREGISTRATION.md), and that text decides where the two differ.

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
