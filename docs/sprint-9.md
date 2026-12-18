# Sprint 9

Sprint 9 moves the rewrite rules into a file that a person can edit, and adds one rule that puts the arguments of basic operations in a standard order. It then asks again whether Mathlib's `to_additive` twins land on the same hash. The definitions are the two H7 amendments of 18 December 2026 in [`PREREGISTRATION.md`](PREREGISTRATION.md). An equal hash is a pattern, not a claim. No claim of new mathematics is made.

## Result

**H7 held.** Recall passed the threshold, the chance rate stayed under its limit, and no gained pair failed a soundness check. Every number is in [`generated/sprint9-control.md`](generated/sprint9-control.md). No pair that Sprint 8 recovered was lost.

This test is not blind. The new rule was chosen after looking at the Sprint 8 misses on the same pairs. The blind test needs the first stable Mathlib release after `v4.37.1` and is not measured yet.

## Writing a recipe

A recipe is a text file with one rule per line. Three are in [`../recipes`](../recipes).

```text
# everything after a hash sign is a comment
unfold instances
erase hints
order operations
```

| line | what it does |
|---|---|
| `unfold instances` | `a ^ n`, `n • a`, `1` and `0` become the operations they stand for |
| `prefer parent paths` | one path through the class hierarchy instead of several |
| `erase hints` | drops the markers for default values and automatic proofs |
| `order operations` | one order for the parameters and arguments of every class with a single operation |
| `unfold NAME` | unfolds one definition wherever it occurs |
| `order NAME params 2 1 args 2 1` | a fixed order for one operation class, chosen by a person |

A misspelled rule, an unknown name or an order that is not a permutation stops the run before anything is hashed. No line can say that two declarations correspond.

## The rule on argument order

`Pow` takes the base first and `SMul` takes the scalar first. Rule O tries every order of an operation class and keeps the one with the smallest hash, so it needs no names and nobody has to say which order is right.

One hint from a person, on `Pow` alone, recovered every pair that the general rule adds. The general rule merged only the two groups of classes in [`generated/sprint9-operations.md`](generated/sprint9-operations.md). On this library its advantage is that nobody had to know where to look. It did not find more.

## Gates

They ran before scoring, and their results are in [`generated/sprint9-gates.md`](generated/sprint9-gates.md).

- An empty file reproduces the Sprint 7 table, and the Sprint 8 recipe reproduces the Sprint 8 table, byte for byte.
- The kernel finds the rewritten terms of the sample equal to the originals, as in Sprint 8.
- The kernel cannot compare a reordered term with its original. Undoing the order gives every term of the sample back.
- `a ^ b` and `b ^ a` stay apart when both have one type.
- Renaming every declaration of three test files keeps every hash.

## Theorems stated twice

The classes that `to_additive` does not explain are now split in [`generated/sprint9-classes.md`](generated/sprint9-classes.md). In most of them, two theorems have the same statement, names included. The rest are analogies: one shape over different constants.

[`generated/sprint9-restatements.md`](generated/sprint9-restatements.md) says why those statements agree. It was made after scoring and is exploratory. Lean compared all the original statements again and found none that differ. In most pairs one name is deprecated. Of the pairs that no filter explains, Mathlib's own tool reports every one whose statements are identical, and none of those that agree only once instances are unfolded. Many of these are deliberate, and nobody has reviewed them.

## For a person to fill in

[`generated/sprint9-review.md`](generated/sprint9-review.md) has 100 analogy classes drawn at random, with an empty label column. No program and no model fills it in. Until someone does, there is no measure of how useful the analogies are.

The other lists are [`generated/sprint9-unlabelled.md`](generated/sprint9-unlabelled.md) and [`generated/sprint9-missing-twins.md`](generated/sprint9-missing-twins.md). Nothing in them is labelled or reviewed.

## Deviations

- **The first version of rule O was wrong.** It captured variables bound outside a constructor's function. Hashing ran without complaint, and the undo check failed on it. It was fixed before the gates, and a test has the case.
- **Details were settled in a second amendment**, committed before scoring. The main one is that every application of an operation class is expanded to all its arguments.
- **A known defect, left in place.** The recorded size of constructors, recursors and class fields is that of their terms before rule O. The amendment says so only for operation classes. Hashes and recall do not use sizes. The chance rate uses them to choose pairs of similar size, so a few of those pairs may be matched slightly off.

## Command

```bash
sh container/sprint7.sh gates9
```

```bash
sh container/sprint7.sh measure9
```

```bash
sh container/sprint7.sh explore9
```

All three need the Sprint 7 image, Mathlib volume and recorded hashes, and none uses the network. Times and peak memory are in [`generated/sprint9-run.md`](generated/sprint9-run.md).

## Not measured

The blind test on later twins. Whether any listed pair should be merged, or any candidate lacks a twin. H1 is still unmeasured.
