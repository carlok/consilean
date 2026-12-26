# Sprint 19

**Status:** frozen on 26 December 2026, before any run. The H20 amendment in [`PREREGISTRATION.md`](PREREGISTRATION.md) decides where the two differ.

## Question

The one of Sprints [16](sprint-16.md), [17](sprint-17.md) and [18](sprint-18.md), which all ended before it could be tested. Can a cheap score, computed from September's Mathlib only, tell the combinations of theorems that Mathlib later added from random ones?

## What changes

One rule. Sprint 18 ended because the kernel refused 2 of the 6,091 seeds to be scored, and its gate allowed none. Now a seed that the kernel refuses is not a seed, and the next random one of the same level and rule takes its place. The hits, the pool, the formulas and the thresholds are those of Sprint 18.

## Order of work

1. Check the whole pool and all hits with the kernel, in a second process.
2. Draw the others again, in the same order, without the refused ones.
3. Measure the effort of automation on the seeds that have no measurement yet.
4. Fit the weights on the development half and commit them.
5. Score the test half once.

## What the outcomes mean

- **Both predictions hold.** The score finds what people later wanted better than chance and better than dull rules. The large run comes next, with the score steering the drawing.
- **Only the first holds.** Something picks out the hits, but a dull rule does it as well. Then the dull rule is the thing to use, and the three scores add nothing shown here.
- **The first fails.** The score does not work. More seeds would not help, and the project needs another idea for its score, not a larger machine.

## Cost

Less than an hour on the laptop. No download, no rented machine, no language model.
