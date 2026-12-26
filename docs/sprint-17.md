# Sprint 17

**Status:** frozen on 26 December 2026, before any run. The H18 amendment in [`PREREGISTRATION.md`](PREREGISTRATION.md) decides where the two differ.

> **Correction, 26 December 2026.** The rough count below, one to nine hits in each half for a million random seeds, is too low. It counts only the parents that a later proof names. Sprint 18 found one hit in 17,454 random seeds, from other parents. See [`sprint-18.md`](sprint-18.md).

## Result

**The sprint ended before its first gate. H18 was not tested, so nothing is known yet about the score.**

- With the changes of the plan the generator rebuilds **122 of 166** old hidden theorems, a share of 0.73. The plan asks for 0.90 before fresh ones are drawn. See [`generated/sprint17-changes.md`](generated/sprint17-changes.md).
- The 200 fresh hidden theorems were not drawn. No seed was compared with a later theorem, so both halves are still unused.
- Special values helped most: rewriting went from 31 to 58 of 93. Unfolding in the one-step test helped the other rule, from 42 to 55 of 73.
- After the end, one more change was measured for this report: unfolding while a seed is made. It adds 2.

### Errors found in the code of Sprint 16

The first comparison gave 111 of 166. Some misses looked wrong, and three errors were behind them. They were corrected on the old hidden theorems, before any other data was used.

- Work in parallel ran with stricter settings of the unifier than `rw` and `exact` use.
- The one-step test looked for instances before the hypotheses had said what they are about.
- An instance about a variable stayed fixed when the variable did not, and the seed was then thrown away.

With these corrected, the rules of Sprint 16 rebuild 89 of its 200 hidden theorems and not 82. It needed 180, so it still fails.

### What is left

Reading the 44 misses suggests three kinds. No cause was tested.

- A step under a quantifier, such as `continuous_iff_continuousAt`, which is about all points at once.
- Two theorems that each bring their own algebraic structure on the same type, as for `sub_one_lt`.
- A statement read in another form, such as an order read backwards or a natural number read as a positive one.

### A fault in the plan

The gate asks whether the generator can rebuild nearly every proof of one step. That mattered when a million seeds had to reach everything. In this sprint the hits come from known parents, and the question is about the score. What it needs is at least 30 hits in each half, and a generator that rebuilds 0.73 may well give them. The gate was carried over without asking whether it still fitted. It was not dropped after it had failed: that is for a new hypothesis, written down first.

The command that draws random seeds was not given the changes, since the sprint ended before it was needed. The plan follows as it was frozen.

## Question

The same as in [Sprint 16](sprint-16.md), which ended before it could be tested. Theorems combined mechanically are mostly wanted by nobody. Can a cheap score, computed from September's Mathlib only, pick out the ones that Mathlib later added? This becomes H18.

## What changes, and why

**1. A wider generator.** It rebuilt 82 of 200 hidden theorems, and 180 were needed. Rewriting was the weak rule, with 28 of 100.

**2. No million seeds yet.** Random drawing would have failed at the gate for enough hits, even with a perfect generator. A rough count shows it:

- 428 later theorems use exactly two September theorems, so about 214 in each half. This is the most that level 1 can hope for by that route.
- Of a million draws, about 600,000 are at level 1. With some 250,000 possible first parents, each gets 2 or 3 draws.
- A draw must then choose the right rule out of two, the right hypothesis out of perhaps three, and the right partner. With only 10 partners to choose from, that gives about 9 hits in each half. With 100 partners it gives about one. The gate asks for 30.

The numbers of hypotheses and partners are guesses. The sprint measures them.

So hits are looked for from the other end. The proof of a later theorem names its parents. The generator gets those parents and has to build a seed that proves the theorem. The hits are then compared with seeds drawn at random. This needs thousands of seeds, not a million, and it asks the same thing of the score.

## The generator

Each change is tried alone on the 200 old hidden theorems. They have been seen, so they are now material for development.

- **Special values.** Rewriting may give the variables of A a value, such as degree `0`, and not only keep them general.
- **Unfolding.** The one-step test may unfold ordinary definitions, within a limit of heartbeats. It still finds its candidates by the reducible form.
- **General logic.** Theorems about nothing but logic, such as `Eq.symm` or `funext`, are no parents. A fixed list of modules says which. How many hidden theorems this leaves out is reported. In Sprint 16 it explains at most 25 of the 118 misses.

A change that recovers nothing is left out. Then the generator is frozen.

## Hits and others

- **Later theorems** and their two halves stay as they were. No seed has been compared with either half.
- **Hits.** A later theorem counts when its proof uses two September theorems (level 1) or three (level 2), and nothing newer. The generator tries its rules on those parents in every order. A seed is a hit if it proves the theorem in one step and the usual filters keep it: `simp` does not prove it, and no September theorem does in one step. Each later theorem gives at most one hit, chosen at random.
- **Others.** For each half, 3,000 seeds drawn by the same generator, with the same mix of levels and rules as the hits. One that proves any later theorem is replaced.

## Scores

Surprise, use and bridge, as in Sprint 16. The code is written and tested on made-up data. The development half fixes how they are combined.

There are now three dull scores to beat: shortest statement, most common constants, and **most used parents**, counted one parent at a time. The third is there because the parents of a hit come from a proof that a person wrote, and people use well-known theorems.

## Gates

1. **Planted seeds.** 200 fresh hidden theorems, none of them used before. At least 180 must be rebuilt. They are tried once. If the generator does not reach 0.90 on the old ones, the sprint stops and the fresh ones stay unused.
2. **Enough hits.** At least 30 in each half. For the test half a program reports only the count. Fewer: H18 is *undecided*.
3. **Kernel.** A second process checks every scored seed. None may be refused, or use an axiom other than Lean's three usual ones.

## Predictions

The program that scores does not know which seeds are hits. The test half is scored once. H18 holds if both are true:

- At least **0.50** of the test hits score above nine tenths of the others. Chance gives 0.10.
- That share is at least **1.5** times the share reached by the best of the three dull scores.

The thresholds are those of Sprint 16.

## What it says about a million

For every development hit the program works out how likely one random draw is to make it. The sum is the number of hits to expect from a million draws. It gives the size and the cost of the large run before anything is rented.

- **H18 holds:** Sprint 18 is the large run. The score then steers the drawing, from level 1 up to level 8, with fewer seeds at each level.
- **H18 fails:** more seeds would not help, and the score has to change first.

## Cost

One night on the laptop: two threads, at most 12 GB of memory, and a guard that stops the run when the load passes 80. The gate of Sprint 16 took under 7 minutes that way. No download, no rented machine and no language model.

## Limits

- Hits come from the proofs that people wrote. A seed from other parents that proves the same theorem is not found. So a good result says that the score recognises combinations people make. It does not say that it finds all useful ones.
- The later theorems are three months of one library. They show what people worked on, not what is worth having.
- A hit is a statement that somebody wanted, not a deep one. No claim of new mathematics is made.
