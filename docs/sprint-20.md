# Sprint 20

**Status:** frozen on 26 December 2026, before any draw that counts. The H21 amendment in [`PREREGISTRATION.md`](PREREGISTRATION.md) decides where the two differ.

## Question

[Sprint 19](sprint-19.md) dropped the score. A dull rule beat it: hits have parents that many proofs already use. But the hits had been found through the names of their parents, and that favours such theorems. So the rule is tested where it would matter, in the drawing itself. If drawing starts from much used theorems, do more seeds turn out to be theorems that Mathlib later added?

## Design

Two arms with the same number of draws. In one, every theorem has the same chance to be the first parent. In the other the chance grows with the number of September's proofs that use it. All else is equal. Each arm is judged by how many different later theorems its seeds prove in one step.

This also measures what was only guessed so far: how many hits a million blind draws give.

## A faster program

So far every seed went through the slow filters first and was compared with the later theorems afterwards. Now it is compared first, and only the few that prove something are filtered. The same seeds count. Gate 1 checks that on the 91 known hits and on one shard of Sprint 18.

A first test of this program found a blind spot in the table that all sprints since the 16th have used, which hides a quarter of the known hits. The amendment says how it is repaired. The random seeds of Sprint 18 will be counted again with the new table when this sprint is over, and that count is corrected if it changes.

## Order of work

1. Control, on known hits.
2. Draw both arms, in pairs of shards.
3. Check every seed that is left with the coarse table and with the kernel, in a second process.
4. Count.

After the draws of step 2, both arms go on for 600,000 draws more, so that the sprint makes more than a million seeds in all. They are kept apart and do not count for H21.

## What the outcomes mean

- **H21 holds.** Drawing from much used theorems is the way to make a large set of seeds, and the hits in a million draws say how large it has to be.
- **It does not hold.** Then popularity was an effect of how the hits had been found. Drawing stays even, and what is known is how rare hits are.
- **Undecided.** Hits are too rare for this machine, and a larger one would have to be worth it.

## Cost

About six hours were planned, and the first shards say twelve, with seven more for the further draws. On the laptop, on eight threads with the lowest priority, and at most 20 GB of memory. No download, no rented machine, no language model.
