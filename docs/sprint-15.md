# Sprint 15

Sprint 14 tried the learned links in a separate file that imports all of Mathlib. Sprint 15 asks two things. Do theorems tell a good link from a random one? And do the links work inside Mathlib's own files, where every later file has to build again? The definitions are the H14, H15 and H16 amendments of 20 December 2026 in [`PREREGISTRATION.md`](PREREGISTRATION.md). No claim of new mathematics is made.

## Result

**H14 held. H15 C missed, H15 D held. H16, all clean links in the whole of Mathlib, held.** Every number is in [`generated/sprint15-tests.md`](generated/sprint15-tests.md).

- **H14, theorems as evidence.** A link counts as *supported* if at least three pairs of theorems that mention it are made by `to_dual`, and more succeed than fail. None of the 258 random links is supported, where the prediction allowed 12. Most random links are rejected for lack of theorems: 211 of them are mentioned by none. Of the 47 that are mentioned, 30 have only failures. 67 of the 340 clean links and 52 of the 218 doubtful ones are supported.
- **H15, inside Mathlib.** Changed in its own files and built, Mathlib kept 192 of the 229 tags (0.84, the prediction was 0.90) and 139 of the 145 theorems that were deleted and made by `to_dual` instead (0.96, the prediction was 0.60). The whole library builds with all of them. No declaration is missing, and no generated theorem uses an unusual axiom.
- **H16, the whole of Mathlib.** Without the limit on dependent files, all 137 added tags and all 70 added replacements survive, among them the 37 tags that H15 had to take back. One replacement of the first run was taken back. So Mathlib builds with 329 of the 340 clean links tagged in its own files, and with 208 theorems written by hand made by `to_dual` instead. The other 11 links have no file that imports both names, or no place in the source.
- **Doubtful links, without a threshold.** On top of everything that survived the first run, 157 of 162 doubtful tags and 67 of 91 replacements survive, and no change of the first run is taken back. Mathlib then builds with 206 theorems made by `to_dual`. One of them, `Subrepresentation.toSubmodule_inf`, uses `Classical.choice` where the one written by hand does not.

## What the numbers mean

This part was written after the tests and changes no score.

**Why test C missed.** 37 tags were refused, and the errors of all 37 involve the classes `CreatesLimit`, `CreatesLimitsOfShape` and `CreatesLimitsOfSize` and their twins for colimits. They are declared in `CategoryTheory/Limits/Creates.lean`. Their links are clean, but more than 1,000 files import that file, so H15 left them out to keep the build short. Without them `to_dual` cannot translate the types of the tags built on them, and validation fails. H16 tested this directly: with those links in place, all 37 tags survive.

**What the replaced theorems look like.** At the end of H16, 159 of the 208 generated theorems have exactly the type of the one written by hand. The other 49 have another type, for example their arguments in another order, and the rest of Mathlib still builds with them. The 660 deleted lines are replaced by 296 lines of attributes and imports. Four generated theorems use one of Lean's usual axioms that the one written by hand does not. 15 declarations that nobody changed have another type. Their types were printed in both libraries and compared:

- 5 are lemmas that `@[reassoc]` or `@[ext]` make from replaced theorems. They follow the generated theorem, so their implicit arguments come in another order or their universe levels are written in another order.
- 3 are `reflexivePair.mkNatTrans` and two lemmas about it. Their types contain automatic names such as `_auto_237`, numbered by their place in the file, and nothing else changed.
- 7 were made by `to_dual` in the pinned Mathlib while a link was missing, and mention the wrong side. In the pinned Mathlib `AddEquiv.withTopCongr_toAddHom` says `e.withTopCongr = (e : AddHom α β).withBotMap`, and `WithTop.untopD_natCast` takes the `NatCast` instance of `WithBot`. Lean accepts them because `WithTop α` and `WithBot α` are both `Option α`. With the clean links they mention `withTopMap` and `WithTop.natCast`. The other 5 are `WithTop.untopD_ofNat`, which takes the same instance, and four auxiliary proofs of `withTopCongr`, `MonoidWithZeroHom.withBotMap` and `RingHom.withBotMap`.

The last group is a second kind of evidence for a link: a declaration that `to_dual` already makes, and that names the wrong side without it.

**Evidence is scarce, not wrong.** The rule of H14 separates random links from learned ones mostly because random links have no theorems. Where theorems exist, they decide: 30 random links have only failures, and none has three successes. For the learned links the same scarcity holds. More than half of the clean links are mentioned by no regenerated or failed pair, so the rule cannot support them. It can still be used to rank: [`generated/sprint15-pairs.md`](generated/sprint15-pairs.md) lists the best-supported links first.

**The doubtful list is not worse.** By the rule of H14 the doubtful links are supported a little more often than the clean ones, and their tags survive in Mathlib's files at least as well, although they were tried on top of the clean ones. The filter of Sprint 13 does not separate good links from bad ones here. Of the 39 doubtful tags whose links H14 supports, all survive; of the 123 others, 118 do. Their replacements fail more often, 24 of 91 against 6 of 145 for the clean ones, and 17 of the 24 are in two files, `Limits/FinallySmall` and `Filtered/Final`.

**Statements that Mathlib lacks.** `to_dual` made 67 statements from theorems written by hand that have no counterpart. 56 of them were not found in Mathlib in any form that the comparison recognises. An example: Mathlib states `WithTop.sum_lt_top` only as an equivalence with `f i < ⊤`, and the generated twin of `WithBot.sum_lt_bot` needs only `f i ≠ ⊤`. A counterpart in another form can still exist.

## For a Mathlib author

- [`generated/open-pairs.md`](generated/open-pairs.md) now says, for each open pair, how many theorem pairs count for and against it, and whether its tag works in Mathlib's own file. It also lists the files where the most theorems written by hand could be made by `to_dual` instead.
- [`generated/sprint15-pairs.md`](generated/sprint15-pairs.md) has the same evidence for the clean and the doubtful links, best supported first.
- [`generated/sprint15-wide.patch`](generated/sprint15-wide.patch) is the last state of H16 as a patch against the pinned Mathlib, 109 files. It applies with `git apply`. Read it as a record of what Lean accepts, not as a proposal: every deleted theorem written by hand loses its doc comment, 19 of them, because nothing passes the comment to `to_dual`.
- [`generated/sprint15-missing.md`](generated/sprint15-missing.md) lists statements that `to_dual` makes from theorems written by hand and that were not found in Mathlib, by file. Nothing says that anybody wants them.

No person has reviewed these lists. A tag that builds is a tag that Lean accepts, not one that a reviewer would accept.

## What changed after the plan

- **The random run needed more memory.** It had 15 GiB, as planned, and kept growing while `to_dual` translated theorems about Weierstrass curves through a random link between `WeierstrassCurve.Affine.addY` and `negAddY`. Its limit was raised twice while it ran, to 19 and then 21 GiB, so that it would not be killed. Nothing else changed, and no result of it had been seen.
- **Fewer cores.** The runs inside Mathlib used 5 to 8 cores instead of 9, because other programs needed the rest. This changes the time, not the result.
- **H14 is scored by a bound.** After seven hours the run of the random links was still translating theorems about Weierstrass curves and formal groups. A bound was written down before any result of that run was seen: the same steps without the 10 of 283 theorem pairs whose names begin with `WeierstrassCurve.` or `FormalGroup.`, which are then counted once for and once against every link they mention. Both ends of the bound lay under 0.05. The full run ended later, after 10.5 hours in its step with Weierstrass curves, and as the amendment says its result replaced the bound: no random link is supported, the low end of the bound. Its wrapper script then stopped with an error about an unset variable, after the result had been saved. Two commands had been added to that script while the run went on.
- **The second run was repeated.** The preregistration says that it starts from the surviving changes of the first run. Its first version left out 89 links of the first run, because the doubtful theorem pairs mention them, and meant to add them again with those pairs in its second stage. In its first stage the replacements of the first run that needed those links failed: 28 were taken back, 21 of them in `CategoryTheory/Generator/Basic.lean`, where `to_dual` no longer translated `isSeparating_op_iff`. A first draft of this page blamed the doubtful links for that. The 89 links all came back as plain links, so leaving them out served nothing. The program was corrected to start from everything that survived, and the run was made again. It took back no change of the first run, and its own stage gave the same counts as before. The first version is kept as `h15-second-v1` in the cache.
- **H16 was added after the first run of H15.** It asks whether the limit on dependent files caused the miss of test C, and it was written down before any code for it existed.
- **The comparison for the list of missing statements was corrected.** It picks the theorems to compare by the constants of the statement. At first that also counted theorems inside proofs and instances, so that the dual of `Set.IciExtend_apply` was not compared with `Set.IicExtend_apply`, which is the same statement reached by another path of instances. The list has no threshold. The first version is kept in the cache.

## Gates

They passed before any test was scored. [`generated/sprint15-gates.md`](generated/sprint15-gates.md) has them. In planted files a good tag and a good replacement survive, a tag between definitions of other types is taken back by rule 1, and a replacement whose second theorem a later file uses with the old order of arguments is taken back by rule 2. The comparison finds a declaration deleted on purpose. The development links of H12 all survive.

## Commands

```bash
sh container/sprint15.sh gate
sh container/sprint15.sh random
sh container/sprint15.sh bound
sh container/sprint15.sh first
sh container/sprint15.sh second
sh container/sprint15.sh wide
sh container/sprint15.sh missing
sh container/sprint15.sh tables
sh container/sprint15.sh patch
```

A full build of Mathlib needs hours, and each run builds it more than once.
