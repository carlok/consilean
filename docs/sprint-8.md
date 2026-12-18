# Sprint 8

Sprint 8 rewrites Lean terms by three name-free rules before hashing them, and asks again whether Mathlib's `to_additive` twins land on the same hash. The definitions are the two H6 amendments of 18 December 2026 in [`PREREGISTRATION.md`](PREREGISTRATION.md). An equal hash is a pattern, not a claim. No claim of new mathematics is made.

## Result

**H6 held.** Recall passed the threshold, the chance rate stayed under its limit, and the kernel rejected none of the rewritings behind the gained pairs. Every number is in [`generated/sprint8-control.md`](generated/sprint8-control.md). No pair that Sprint 7 recovered was lost.

This test is not blind. The rules were chosen after looking at the Sprint 7 misses on the same pairs. The blind test needs the first stable Mathlib release after `v4.37.1` and is not measured yet. The Sprint 7 result stays as it was recorded.

## The recipe

A recipe is a list of rules passed to the hasher, such as `U,P,E`.

- **U** unfolds instances. `a ^ n` and `n • a` become the operations they stand for, and so do `1` and `0`.
- **P** replaces a path through the class hierarchy by a preferred one.
- **E** erases the markers for default values and automatic proofs.

All eight recipes were scored. U does almost all the work. E adds a little. P changes hashes and adds no recovered pair, alone or with the others, so a later recipe could drop it. That would need its own amendment.

No rule names a declaration, apart from the two markers E erases and the constructors of a natural number. A test checks this.

## Gates

They ran before scoring, and their results are in [`generated/sprint8-gates.md`](generated/sprint8-gates.md).

- The empty recipe reproduces the Sprint 7 table byte for byte.
- On a random sample, the kernel finds every rewritten term equal to its original. Three `unsafe` declarations are undecided, because the kernel also refuses their original terms.
- Pairs that must differ do, such as `a - b` and `b - a`.
- Renaming every declaration of two test files keeps every hash, with and without rules.

## What is still missed

Reorder pairs fail, as predicted. A lemma about an arbitrary `Pow` or `SMul` has nothing to unfold, and those two classes take their arguments in a different order. An exploratory trace after scoring found that most of the remaining non-reorder misses depend on that one pair.

`to_dual` recall is low, as predicted, and the rules barely change it. Duality often swaps two arguments of one type.

## Candidate lists

- [`generated/sprint8-classes.md`](generated/sprint8-classes.md): class sizes, next to the Sprint 7 counts.
- [`generated/sprint8-unlabelled.md`](generated/sprint8-unlabelled.md): classes the gold key does not explain. Equal structure is not always duplication. The pointwise instances on functions share one hash because they are all built the same way.
- [`generated/sprint8-missing-twins.md`](generated/sprint8-missing-twins.md): candidates only.

Nothing in them is labelled or reviewed.

## Deviations

- **Rule P was amended before scoring.** As first written, U and P could undo each other without end.
- **The soundness gate failed once.** The checker called three `unsafe` declarations ill-typed. The kernel rejects their original terms with the same error, so the verdict was corrected to undecided. The amendment records this.
- **The hash was made faster before scoring.** The first version lost sharing between terms. The gates ran again on the final code.

## Command

```bash
sh container/sprint7.sh gates8
```

```bash
sh container/sprint7.sh measure8
```

Both need the Sprint 7 image, Mathlib volume and recorded hashes, and neither uses the network. Times and peak memory are in [`generated/sprint8-run.md`](generated/sprint8-run.md).

## Not measured

The blind test on later twins. Whether any listed class is a duplicate, or any candidate lacks a twin. Rules written by a user in a file: a recipe can only combine the three built-in rules. H1 is still unmeasured.
