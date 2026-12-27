# Sprint 20

**Status:** done, 27 December 2026. **H21 holds**, after a correction of the count. The plan below was frozen on 26 December, before any draw that counts. The H21 amendment in [`PREREGISTRATION.md`](PREREGISTRATION.md) decides where the two differ.

## Result

| Out of 1,000,000 draws each | even | much used |
|---|---:|---:|
| seeds made | 381,771 | 416,913 |
| later theorems proved | 7 | 22 |
| different pairs of parents behind them | 7 | 21 |
| hours of work, all threads added | 32.7 | 53.4 |

- **Gate 1, control: passed.** 89 of the 91 known hits were found, and shard 59 gave its hit again.
- **Gate 2, enough hits: passed.** 28 later theorems in all, one of them by both arms, where 10 were needed.
- **Prediction 1 holds.** The much used arm proves 3.1 times as many, and 2 were asked.
- **Prediction 2 holds.** p is 0.008, and under 0.05 was asked. The hits come from almost as many different pairs of parents, so families of theorems do not carry this.

Drawing from much used theorems costs more time, because their seeds take longer to test. For an hour of work the gain is about twofold and not threefold.

All numbers are in [`generated/sprint20.md`](generated/sprint20.md).

### The first count was wrong

The first count said 70 against 7. One seed was behind 49 of the 70. Its statement: if the ordinals of a universe are a small set in a certain other universe, then any proposition is false. The hypothesis never holds, so the seed is true and empty. Yet the program said that it proves 49 later theorems, all of them negations.

The fault is in the one-step test, which is the same since Sprint 16. When Lean compares two statements it can put a question about universes off for later. The test never asked for the answer. Here it filled the impossible hypothesis with a fact about a different universe and called that a proof. The kernel had been asked about the seeds, and never about the proofs of the later theorems.

So every claim was asked again, with the proof written down and the kernel as the judge (`lean/Sound.lean`, `lean/SeedsVerify.lean`). That covers all 7,071 pairs of a seed and a later theorem from the draws, whatever the first test had made of them, and the 92 known pairs of Sprint 18. It was done after the first count had been read. The definition of a hit did not change, since it always asked for a proof.

- The kernel refused 80 of the 7,071 pairs. 49 had been counted as hits, all from the seed above. The other 31 had not been counted anyway.
- No pair became a hit that was not one before.
- All 91 known hits of Sprint 18 and its one random hit have real proofs. So the results of Sprints 18 and 19 do not rest on this fault.
- The 17,454 random seeds of Sprint 18 were compared with the later theorems again, with the coarse table and the new test. The one known hit is still the only one, so that number stays.
- Six of those 91 follow in one step from September's library by the coarse table, so by the rules of this sprint they would not count.

The look at the total on 26 December, 36 seeds and 79 later theorems, was too high for the same reason.

### The further draws

They ended on 27 December and do not count for H21. Each arm went on for 600,000 draws, with the same programs, the new one-step test and the kernel.

| Out of 600,000 further draws each | even | much used |
|---|---:|---:|
| seeds made | 228,900 | 250,539 |
| later theorems proved | 8 | 19 |
| the same for a million draws | 13 | 32 |
| 95% interval | 6 to 26 | 19 to 50 |

They point the same way, with a ratio of 2.4. The kernel accepts all 28 seeds that hit, with no axiom beyond Lean's three usual ones. Of the 27 later theorems, 9 had been hit before. Over all 3.2 million draws, 46 different later theorems were hit, 36 of them by the much used arm and 15 by the even one.

With the main draws, the sprint made 1,278,123 seeds. Repeats were not removed from this number. The seeds were not saved, so how many of them differ is not known.

The numbers are in [`generated/sprint20-more.json`](generated/sprint20-more.json).

### What it means

A million draws from much used theorems give about 22 theorems that Mathlib added within three months, with a 95% interval from 14 to 33. They are small lemmas, such as the continuity of the squared norm of a continuous function. That measures how often the machine meets what people wanted, and not whether any seed is interesting.

[Sprint 21](sprint-21.md) draws from much used theorems, as its plan says for this outcome.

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
