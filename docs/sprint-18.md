# Sprint 18

**Status:** frozen on 26 December 2026, before any run. The H19 amendment in [`PREREGISTRATION.md`](PREREGISTRATION.md) decides where the two differ.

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
