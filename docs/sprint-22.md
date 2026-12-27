# Sprint 22

**Status:** ended at gate 2 on 27 December 2026. At level 2, 4 of the 80 listed statements were worth stating for both readers, and 8 were needed. So this way of combining theorems is dropped. The plan below was approved by Carlo and frozen on the same day, before any run. Only the first look came earlier.

## Aim

The aim of [Sprint 21](sprint-21.md) stays: theorems that nobody has stated and that Mathlib was not about to add. That sprint read average seeds and ended at its pilot. This one reads the best ones, and it has a new idea of what "best" means. It asks two questions.

1. Are the best seeds of level 1 worth stating?
2. Is level 2 better than level 1? If combining further does not help, this way of combining is dropped.

## The idea: a notion that disappears

A seed is made when theorem A proves a hypothesis of theorem B. The hypothesis is about some notion. Often that notion is not in the finished statement any more. Then a reader sees where it starts and where it ends, but not the way.

Example, from the pilots of Sprint 21. A discrete space has a projective Stone–Čech compactification. A projective compact space is extremally disconnected. Together: *the Stone–Čech compactification of a discrete space is extremally disconnected.* The word "projective" is gone. This is a known theorem of topology, and Mathlib has no one-step proof of it.

If the notion is common, such as "continuous" or "at most", the result is usually an everyday lemma. So the notion should be rare.

## A first look

This used seeds of Sprint 21 that nobody had read. It is for the design only and counts for nothing.

- The idea came from the two statements of grade 2 in Sprint 21. Both have a rare notion that disappears, so they are no evidence for it.
- 75 other seeds that pass every filter were read in random order, without their origin: 50 with a notion that disappears and that fewer than 1,000 theorems mention, and 25 others.
- One got grade 2, the example above. Seven more came near. All eight are among the 50. If the idea were worthless, that would happen about 3 times in 100.
- Below 60 mentions, 5 of 11 were good or near. Above, 3 of 39.

One reader, Claude, and small numbers. The seven that came near did not get grade 2.

## Design

**Level 1: every pair, no drawing.** In December's Mathlib, 1,903 notions are the conclusion of one theorem and the hypothesis of another, and are mentioned by fewer than 300 theorems. Type classes are left out. About 1.8 million pairs of theorems meet at one of them. All are tried, so nothing depends on luck. A seed counts if the notion is gone from its statement. All seeds are saved.

**Filters.** Those of Sprint 21 after the repair, unchanged. The kernel checks every seed that is read.

**The list to read, 80 seeds.** Only notions with 5 to 59 mentions, and at most two seeds for each notion. 40 are the shortest ones and 40 are drawn at random, to see if length matters.

**Level 2.** The first 1,000 seeds of level 1 that pass everything, taken in the same way, half shortest and half random. Each is joined with every theorem of Mathlib that it meets at a second notion of this kind, on either side. Both notions must be gone. If there are more than two million pairs, the seeds are used in order until that number is reached. The list to read is made as before.

### Fixed before the run

The plan above leaves some choices open. They were made on 27 December, after the programs were written and before any seed of this sprint, apart from the control of gate 1.

- **Who takes part.** The theorem whose hypothesis is proved is one of Mathlib and not deprecated. The one that proves it is not about pure logic. That is as in Sprint 21, so the number of pairs is somewhat below 1.8 million.
- **What is gone.** The notion is the head of the hypothesis, such as `Projective` in "X is projective". It is gone if its name is not in the statement. Unfolding definitions could still bring it back.
- **Two ways to join.** The variables of either theorem can stay as they are. Both are tried, and if the statements differ, both are seeds.
- **The random 40 come first,** then the shortest among the rest. Both together have at most two seeds for each notion. The 20 seeds from everything that passed are not among these 80.
- **For level 2** 500 random and 500 short seeds are taken in turn. In each half a notion has at most two seeds. If that is too few, it is four, then eight, and so on.
- **At level 2** the one-step test also uses the 1,000 seeds that it starts from, and a statement of level 1 is no seed of level 2. In the list to read, both notions have 5 to 59 mentions.
- **If level 2 is too small.** A check on 12 seeds gave only 16 pairs for each, and 9 seeds of good form in all. So 1,000 seeds may not give 80 statements to read. Then more seeds of level 1 are taken in the same way, 1,000 at a time and at most 4,000 in all. If that is still too few, those that there are get read, and gate 2 asks for one in ten of them, rounded up. This was added after counting and before any statement of level 2 was read.
- **Printing.** The types of bound variables are shown, since a reader of the first look could not see a hidden graph.
- **Order of reading.** Claude in this session grades first and writes the grades down, then the second reader gets the same file. Neither sees the grades of the other before giving its own.

## Reading

120 statements at each level, in random order and without origin: the 80 of the list, 20 random seeds from everything that passed, and 20 theorems of Mathlib of similar length that have a description in words. Grades as in Sprint 21, from 0 (says nothing) to 3 (worth showing to someone who works in the field).

There are two readers this time. One is Claude in this session. The other is a separate Claude agent that gets the statements and the meaning of the grades, and neither the aim, nor the origin, nor the numbers asked for. A statement has grade 2 only if both give at least 2. Two readers of the same kind can share a blind spot, so Carlo gets every statement that either of them puts at 2 or 3, in plain words, and can overrule both.

## Progress

- **Gate 1, control: passed** on 27 December. All three known examples and 99 of 100 pairs of the pilots are found again.
- **Level 1, made** on 27 December. 1,548,833 pairs gave 1,206,020 seeds, and 1,162,592 of them are different. In 821,942 of these the notion is still in the statement. 81,185 have a good form. Of those, 13,031 come from a notion with 5 to 59 mentions, and these have 758 different notions.
- **A repair of the slow checks,** before any statement was read. Seeds that the kernel had refused were counted as passed. So the lists came up short, and the limit for each notion was raised without need. Now a refused seed does not count, and the kernel sees every seed that is kept. After the repair 3,461 seeds had been looked at and 1,562 were kept. Most of the others were one step away from a theorem of Mathlib (1,353). The kernel refused 26; those that were looked at mix up universe levels.
- **Level 1, read** on 27 December. The list is in [`sprint22-level-1.md`](generated/sprint22-level-1.md).

| origin | read | 1 or more from both | 2 or more from both | 3 from both |
|---|---:|---:|---:|---:|
| random, notions with 5 to 59 mentions | 40 | 24 | 4 | 0 |
| the shortest | 40 | 15 | 1 | 0 |
| random, from everything that passed | 20 | 7 | 0 | 0 |
| Mathlib, with a description | 20 | 12 | 6 | 1 |

So 5 of the 80 listed seeds are worth stating for both readers, 1 in 16. For theorems of Mathlib it is 6 of 20. The five seeds say: the exponents in the Cantor normal form of an ordinal decrease strictly; in a matroid, if no single element of Y raises the finite rank of X, then X and Y have the same closure; the discriminant modular form vanishes at the cusp; the non-negative spectrum depends upper semicontinuously on the element; in a balanced category with pullbacks, a subobject is determined by the maps from a separating family that factor through it. None of them would surprise someone who works in the field. The shortest seeds did worse than random ones.

The readers gave the same grade to 91 of the 120 statements. The second reader was not told the aim, but reported afterwards that its context held an index of notes on other projects in this folder, with the name of this one and without its aim or results. It could guess that the statements were made by one of these projects. So its reading was not fully blind.

- **Level 2, made** on 27 December. The 1,000 seeds of level 1 met a theorem of Mathlib 18,937 times at a second notion of this kind. That gave 17,582 different seeds, and 3,646 of them have a good form. Of those, 1,035 come from a notion with 5 to 59 mentions, and these have 244 different notions.
- **A second repair,** again before any statement was read. For reading, the random and the short list share the limit of two seeds for each notion. The program that decides how far to look counted each list by itself. So level 2 needed a few more seeds and never looked at them, and it went round for two hours. The rule for what is read is the same as before. In the end 403 seeds had been looked at and 237 were kept.
- **Level 2, read** on 27 December. The list is in [`sprint22-level-2.md`](generated/sprint22-level-2.md).

| origin | read | 1 or more from both | 2 or more from both | 3 from both |
|---|---:|---:|---:|---:|
| random, notions with 5 to 59 mentions | 40 | 20 | 2 | 0 |
| the shortest | 40 | 25 | 2 | 0 |
| random, from everything that passed | 20 | 10 | 1 | 0 |
| Mathlib, with a description | 20 | 15 | 3 | 0 |

- **Gate 2: not passed.** 4 of the 80 listed statements have grade 2 or more from both readers. Level 1 had 5 of 80. More of level 2 reads at least like an ordinary lemma, 45 of 80 against 39, but no more of it is worth stating for its own sake.

The readers gave the same grade to 97 of the 120 statements. The second reader was a new agent. Its context held the same index of notes, so this reading was not fully blind either.

## What was found, and where it is already

Every seed with grade 2 or more from both readers was looked for in the source of Mathlib v4.37.1 or with its search service, and those of level 2 also in the literature. For level 1 Mathlib was enough to settle it.

| Level | Statement | Where it is |
|---:|---|---|
| 1 | The exponents in the Cantor normal form of an ordinal decrease strictly. | Mathlib has it in other words, as a sorted list. |
| 1 | In a matroid, if no single element of Y raises the finite rank of X, then X and Y have the same closure. | Mathlib, almost word for word. |
| 1 | The discriminant modular form has value 0 at the cusp. | One step from Mathlib, which says that it tends to 0 there. |
| 1 | The non-negative spectrum depends upper semicontinuously on the element. | Mathlib has the same for the spectrum over a field. |
| 1 | In a balanced category with pullbacks, a subobject is determined by the maps from a separating family that factor through it. | Mathlib has it for a detecting family, and that a separating family detects if the category is balanced. |
| 2 | Let A be cocomplete and co-well-powered with a small dense subcategory. Then every functor on A that preserves colimits is a left adjoint. | One step from the special adjoint functor theorem in Mathlib. [Arkor and McDermott](https://arxiv.org/abs/2604.22370) (2026) state it without "co-well-powered" and point to Theorem 5.33 of Kelly's book of 1982. |
| 2 | A countably compact subset of a metrizable space is closed. | Not found in Mathlib in this form. It holds in every Hausdorff space with countable bases of neighbourhoods, a standard exercise. |
| 2 | A groupoid with coequalizers has at most one arrow between any two objects. | Not found in Mathlib. The database CatDat has a [more general rule](https://catdat.app/category-implication/dual_thin_regular-subobject-trivial): it is enough that every regular quotient is trivial. |
| 2 | The rational numbers are dense in the real numbers. | Mathlib, as `Rat.denseRange_cast`. |

One more seed, from the 20 that were drawn from everything, got grades 2 and 3. It is the test of Łoś and Vaught, that a categorical theory without finite models is complete. Mathlib has it as `Cardinal.Categorical.isComplete`.

So nothing here is new mathematics, and no statement goes to referees.

## What it means

The filters do what they should: at both levels about half of what is listed reads like a lemma that somebody could need. A second step does not make it better. A likely reason is that a rare notion is often introduced in order to join just these theorems, so that what comes out was in the mind of whoever wrote them. That would explain why the good ones are known. This is a guess, and the sprint did not test it.

## Gates

1. **Control.** The program finds the three known examples again, and at least 95 of 100 random seeds of the pilots that it should find. Otherwise it is repaired before anything is read.
2. **Level 2.** At least 8 of its 80 listed statements have grade 2 or more from both readers. Otherwise this way of combining theorems is dropped, and no Sprint 23 tries it with other filters.

Level 1 has no gate. Its result is reported next to that of level 2.

## After the reading

Each statement of grade 2 or 3 is looked for in Mathlib by hand and then in the literature. Many will be known, like the example. What is not found is called "not found in the sources read". A statement of grade 3 that is not found goes to two referees, once Carlo agrees.

## What the outcomes mean

- **Level 2 passes and is better than level 1.** Combining helps. Level 3 is the next step, and the project gets its own repository.
- **Level 2 passes and is no better.** The rare notion does the work and not the depth. Then level 1 is worth reading to the end.
- **Level 2 fails.** Joining two or three theorems this way gives lemmas. That is a result, and it is written down.

## Cost

| Step | Time on nine threads |
|---|---|
| Level 1, 1.8 million pairs | 1 to 2 hours |
| Slow checks for 1,000 seeds that pass | about 1 hour |
| Level 2 and its checks | 1 to 2 hours |

At most 20 GB of memory and 10 GB of disk. No download and no rented machine.
