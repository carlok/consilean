# Sprint 19

**Status:** ended on 26 December 2026. The plan below was frozen before any run. The H20 amendment in [`PREREGISTRATION.md`](PREREGISTRATION.md) decides where the two differ.

## Result

**H20 does not hold. The score finds hits better than chance, but a dull rule finds more of them.** This is the first of the four sprints that reached its test. All numbers are in [`generated/sprint19.md`](generated/sprint19.md).

| test half, 41 hits among 3,000 random seeds | asked for | found | |
|---|---:|---:|---|
| hits above nine tenths of the others | 0.50 | 0.51 | holds, by one hit |
| the same, over the best dull score | 1.5 | 0.78 | fails |

- **Gate 1, kernel: passed.** It refused 11 of the 17,454 random seeds, where 174 were allowed, and none of the hits.
- **Gate 2, enough hits: passed,** with 50 and 41.
- **The score** puts 21 of the 41 hits above nine tenths of the others. Chance would put 4 there. The 95% interval for the share goes from 0.36 to 0.66, so the first prediction could easily have failed.
- **The most used parents** put 27 of 41 there. This rule only counts how many proofs already use the parents. **The shortest statement** does as well as the score, with 21.
- The development half said the same: 0.54 for the score, 0.62 for the most used parents, 0.50 for the shortest statement.

### What became of the three ideas

- **Surprise does not work.** Seeds that automation finds hard for their size are hits hardly more often than others: 0.12 where chance gives 0.10. Its weight is almost zero.
- **Bridge points the wrong way.** No hit in either half has parents as far apart as the top tenth of the random seeds. Its weight is negative: what Mathlib adds combines theorems about the same things. The generator takes half of its partners from another folder on purpose, so part of this was built in.
- **Use works, in part.** A third of the hits have parents that some proof already uses together, against one or two in a hundred of the others. It says nothing about the remaining two thirds.

### What this does not show

- **Popular parents are not a sign of depth.** The hits were found through the parents that later proofs name, and a theorem that is used a lot is named a lot. So part of this rule's success comes from how hits were found.
- The one random seed of Sprint 18 that hit came from another route. Its parents are used by one proof and by five. The rule puts it above 0.71 of the others, so a cut at nine tenths would have lost it.
- Hits are lemmas that Mathlib wanted. That is not the same as interesting mathematics.
- Hits come in families, and some families have members in both halves. The intervals are too narrow.

### Two hits of the test half should not have counted

Found in [Sprint 20](sprint-20.md), on 27 December 2026. The lookup table missed some theorems, and with the repaired one 6 of the 91 hits follow in one step from September's library, 4 of the development half and 2 of the test half. The numbers above are left as they were computed.

H20 fails either way. Without those two, the score has between 19 and 21 of 39 hits in the top tenth, and the most used parents have between 25 and 27. So the score finds at most 0.84 times as many, where 1.5 was asked. The first prediction held by one hit, and without the two it could go either way.

### Looked at afterwards, on the development half only

This was not planned, and nothing was tested with it. Seventeen of the 50 hits have more used parents than 99 in 100 of the others, about 34 times what chance gives. With the shortest statement added, 24 hits are in the top fiftieth, about 24 times chance. If that carries over to seeds drawn at random, drawing from much used parents would make hits many times more common. That can be tested directly.

### What comes next

The plan said: if only the first prediction holds, the dull rule is the thing to use. So the score is dropped. The next question is about drawing and not about ranking: do seeds drawn from much used parents hit later theorems more often than seeds drawn evenly, when both are counted by what they prove and not by the names of their parents? That needs its own hypothesis, written first.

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
