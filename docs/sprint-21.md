# Sprint 21

**Status:** ended at gate 2 on 27 December 2026. Both pilots gave too few ordinary lemmas, so the million was not made and nothing was searched for in the literature.

## Result

| Of 60 random seeds that passed every filter | first pilot | second pilot | asked |
|---|---:|---:|---:|
| grade 1 or more | 38 | 41 | 45 |
| grade 2 | 1 | 1 | |
| grade 3 | 0 | 0 | |

The two pilots used different draws, and the filters were repaired between them, once, as the plan allows. The plan ends the sprint when the second one fails.

What the 120 grades say:

- **The filters help, but not enough.** Without any, about half of the short seeds of level 1 read like ordinary lemmas. With them it is about two thirds.
- **Most of what is left at grade 0 is a known theorem in other words.** A definition spelled out, two facts joined with "and", a hypothesis that is not needed. A program sees some of this, but each new check finds only the cases it was written for.
- **Supplying a hypothesis works better than rewriting.** When one theorem supplies a hypothesis of the other, 11 of 44 have grade 0. When one is used to rewrite the other, it is 30 of 76. Both statements of grade 2 were made in the first way.
- **Two of 120 have grade 2, and none has grade 3.** One says that a descending central series that ends after n steps lies, read backwards, inside the upper central series. The other says that a matrix is left regular if its determinant is. Both follow at once from what Mathlib has. For the second one, a theorem there says more. They were not looked for elsewhere.

Nothing here shows that a million seeds would hold no theorem of grade 3. With none in 120, the share is probably below 3%, and that is all.

### Limits

One reader gave all the grades, Claude, who knew how many were asked. The statements are in [`generated/sprint21-pilot-1.md`](generated/sprint21-pilot-1.md) and [`generated/sprint21-pilot-2.md`](generated/sprint21-pilot-2.md), so anybody can grade them again. The quick reading of 92 seeds between the pilots was too kind: it found about 12 that say nothing, where the careful reading of the second pilot found 19 of 60.

The two lists, known ground and far apart, were never tried. The pilots looked at random seeds, and not at the ones that the order would have put on top.

The plan and its progress follow as they were.

## The plan

Approved by Carlo and frozen on 26 December 2026, before any draw. One choice waited for the result of [Sprint 20](sprint-20.md): how the first theorem of a pair is drawn. If that sprint found that drawing from much used theorems hits more often, it would be used here too. If not, or if it was undecided, every theorem would have the same chance.

## Progress

- **Gate 1: passed** on 26 December. Of 1,001 real theorems of Mathlib, 0.96 pass the checks of form, and 0.80 were asked. Loose ends stop 29 of them, the other checks 7 or fewer each.
- **Drawing: from much used theorems.** Sprint 20 ended on 27 December and found that it hits about three times as often. The chance of a first parent is 1 plus the number of December's proofs that use it.
- **A repair before the pilot.** Sprint 20 also showed that the one-step test can say yes without a proof. Here it is replaced by the one of `lean/Sound.lean`, where the kernel checks every proof.
- **Gate 2, first pilot: failed.** 50,000 draws made 19,721 different theorems. 26% of them pass the checks of form, and 187 of 400 of those pass the slow checks. Of 60 of these, 38 have grade 1 or more, and 45 were asked. One has grade 2. The statements and the grades are in [`generated/sprint21-pilot-1.md`](generated/sprint21-pilot-1.md). The filters are repaired once, as planned.
- **The repair.** One of the filters had an error. After `simp`, a seed lost the assumptions that its statement does not mention, such as that limits are unique, and then no theorem could prove it any more. So most disguises went through. Beyond that, the grades showed faults that a program can see, and these are new:
  - Checks of form: a structure in the statement that is not the usual one, so that a reader cannot see it; two names for one object; both sides negated; objects from the inside of a proof.
  - Checks with the parents in view: a parent about tactics or pure logic; a rewrite by a definition; a rewrite that brings in an object out of nowhere, such as 2 as the order of a swap; a seed that reads like one of its parents.
  - Slow checks: the one-step test also reads an equation from right to left, and a hypothesis that always holds or never holds is a fault.
- **Gate 1, again: passed.** With the new checks of form, 0.92 of 1,001 real theorems pass.
- **A trial on old draws.** The seeds of the first pilot went through the repaired filters. 13 of the 22 with grade 0 fall to the checks of form and 3 to the slow ones, together with 9 of the 38 others. Another 92 seeds of that pilot were read quickly, and about 12 say nothing. This was for tuning and counts for nothing. The second pilot has draws of its own.
- **Gate 2, second pilot: failed.** 50,000 new draws made 19,846 different theorems. 17% of them pass the checks of form, and 194 of 400 of those pass the slow checks. Of 60 of these, 41 have grade 1 or more, and 45 were asked. One has grade 2. The sprint ends here.

## Aim

Sprints 16 to 20 asked whether mechanical combinations meet what Mathlib later added. This sprint asks for something else: **theorems that nobody has stated and that Mathlib was not about to add.** They may be modest. They are made from two theorems (level 1), three (level 2) or four (level 3).

It is a search and not a test of a hypothesis, so there is no H22. The filters, the order of the lists and the gates below are still fixed before the run, so that they cannot be bent towards what comes out.

## What a first reading showed

Before this plan, 150 random seeds of Sprint 18 were printed and read, 75 of each level, all of them beyond `simp`, `simp_all`, `aesop` and `grind`. One reader, Claude, who knew what they were. So the shares are rough.

| Of the 60 short ones of each level | Level 1 | Level 2 |
|---|---|---|
| read like an ordinary lemma | about half | about a quarter |
| interesting | none | none, one came near |

The one that came near, `Seed.28.2.77`: if 1/x − m is a root of a Chebyshev polynomial and not zero, for a natural number m, then x is irrational.

The rest fails in ways that a program can see:

- **Structures nobody has.** A metric on the set of computations, an inner product on the subsets of a type. True, and about nothing.
- **Disguises.** `0 / a ≤ ψ(x)` for `0 ≤ ψ(x)`, or "not exactly one of the two" for "if and only if".
- **Loose ends.** An object that occurs in a single hypothesis and not in the conclusion, so that the hypothesis is often a needlessly special one.
- **Inner workings.** Lemmas that exist for tactics, such as `Mathlib.Meta.NormNum.IsNat`.
- **Names for propositions.** Hypotheses of the form `p ↔ …`, where `p` is a variable.

A first version of simple checks for these was tried on 797 seeds, four shards of Sprint 18. It was stricter about loose ends than the one below. At level 1, 61% pass, and 18% pass and are short. At level 2 it is 41% and 7%. So bad material piles up from one level to the next, and level 3 only makes sense if it is built from what was kept.

## Design

**Library.** Everything is drawn from Mathlib v4.37.1, of December 2026, and compared with it. September's version is no longer needed. The seeds of Sprint 20 come from September and are not used.

**Level 1.** Draw until a million different theorems have been made. All are saved, with proof, parents and what became of them.

**Filters,** the cheap ones first:

1. At most 150 nodes, and no repeat.
2. The faults that show in the form of a statement: structures on built types, two structures on one type, loose ends, inner workings, names for propositions.
3. Then the seeds are put in order (below), and the slow checks run from the top down, only until enough have passed. No theorem of December proves the seed in one step, by the coarse table of Sprint 20. The seed is simplified, which undoes most disguises, and is asked again. `simp`, `simp_all`, `aesop` and `grind` do not prove it. It is no repeat after simplifying. The kernel accepts it in a second process, with Lean's three usual axioms.

**Order.** Two lists, since it is not known which is better:

- *Known ground:* the parents come from the same top-level folder, or some proof already uses them together.
- *Far apart:* the parents come from different top-level folders, and no proof uses them together. Sprint 19 found that this does not predict what Mathlib adds. Here that is no objection.

In both, a seed ranks high if it is short and if its less used parent is used by many proofs. The two ranks are added.

The first 2,500 of each list that pass everything are **kept**.

**Level 2.** 500,000 draws. The first theorem is a kept one, the second is a kept one or one of the library, half and half. Same filters, now also against the kept ones of level 1. **Level 3** is made in the same way from what level 2 kept.

## Reading

At each level 120 statements are printed in the same style, without names or origin, in random order:

- 40 from the top of each list,
- 20 drawn at random from everything that passed the filters,
- 20 theorems of Mathlib of the same length that have a description in words.

Claude reads them and gives each a grade, before the origin is looked up. This is the first time a language model takes part in this series, and the report will say so.

| Grade | Meaning |
|---|---|
| 0 | says nothing, or is a disguise |
| 1 | an ordinary lemma |
| 2 | clean, and worth stating for its own sake |
| 3 | worth showing to someone who works in the field |

The 20 random ones show whether the lists are better than chance. The 20 of Mathlib show whether the grades mean anything, though a reader may recognise some of them. Carlo gets every statement with grade 2 or 3 in plain words, and can overrule any grade.

## After the reading

A statement with grade 3 is searched for in Mathlib and in the literature. If it is not found, it goes to two referees who do not know of each other, once Carlo agrees. Until then it is "not found in the sources read", and nothing more.

## Gates

1. **The filters spare real theorems.** On 1,000 random theorems of Mathlib of at most 150 nodes, the checks of form pass at least 0.80. A check that fails too many is loosened or dropped before the run.
2. **A pilot of 50,000 draws at level 1.** Of 60 random seeds that pass every filter, at least 45 have grade 1 or more. It was about half without the filters. Otherwise the filters are repaired once, and if the second pilot fails too, the sprint ends.
3. **Before level 3.** Level 2 is made in any case, since it is cheap and the one that came near was of level 2. Level 3 is made only if the 80 listed statements of level 2 have at least five with grade 2 or more.

## What the outcomes mean

- **A statement survives the literature and both referees.** That is what the project is for. The method gets its own repository.
- **Grade 2, but nothing further.** The machine makes decent small lemmas. The million is worth keeping as a collection, and the next question is what a better judge would be.
- **The lists are no better than the random ones.** Then ordering by these rules is useless, and only reading helps.
- **Nothing above grade 1.** Then joining theorems by these two rules does not give interesting mathematics at these levels. That is a result, and it is written down.

## The million

The million of level 1 means different theorems made and saved, easy ones included and marked where known. Testing every one of them with the slow checks takes about two seconds each on one thread, so about three days on the laptop. The plan spends that time only on the ones at the top.

They stay on the laptop, about 8 GB, in a table that can be searched by parent, by area and by what became of them. The kept ones get a small page to browse. Nothing is made public without Carlo's yes.

## Cost

| Step | Time on eight threads |
|---|---|
| Level 1, 2.7 million draws | about 3 hours |
| Its filters and slow checks | about 1 to 2 hours |
| Levels 2 and 3 together | about 3 hours |

So one night, after a pilot of about an hour. The figures come from the timings of Sprints 18 and 20, and the pilot will correct them. At most 20 GB of memory and 10 GB of disk. No download and no rented machine.
