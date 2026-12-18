# Sprint 10

Sprint 10 looks for holes: theorems that one theory has and a matching theory lacks. It learns the match from theorems the two share, translates statement and proof, and lets the Lean kernel accept or reject the result. The definitions are the two H8 amendments of 18 December 2026 in [`PREREGISTRATION.md`](PREREGISTRATION.md). A filled hole is a true statement that Mathlib does not have in that form. No claim of new mathematics is made.

## Result

**H8 held.** 1,000 theorems with a known `to_additive` twin were hidden, and the finder had to find them again. It found more than the predicted 0.50 of them, and proved more than the predicted 0.80 of those it found. Every number is in [`generated/sprint10-hidden.md`](generated/sprint10-hidden.md).

Two things limit what this shows. The thresholds were guesses. The hash that finds the matching theories was tuned on these same twins in Sprints 8 and 9, and almost every hidden twin was one it already matched.

Most misses have one cause. A constant in the theorem had no counterpart that the two theories' shared theorems could teach.

## Holes in Mathlib

With nothing hidden, the finder lists the holes of the library itself. Counts are in [`generated/sprint10-library.md`](generated/sprint10-library.md), theory pairs in [`generated/sprint10-theories.md`](generated/sprint10-theories.md), and holes it could not prove in [`generated/sprint10-open.md`](generated/sprint10-open.md).

Three that it filled:

| theorem in Mathlib | missing version |
|---|---|
| `Subgroup.commutator_eq_bot_of_disjoint` | for additive groups |
| `upperSemicontinuous_sum` | for products |
| `Submonoid.instSubsingletonUnits` | for additive units |

The holes split into two kinds, in [`generated/sprint10-exact.md`](generated/sprint10-exact.md). This split was made after the run and is exploratory.

- **Theories that a key links**, such as groups and additive groups. `exact?` closes few of these, so most are missing in any form that it can find.
- **Theories that only share a shape**, such as `Mul` and `Append`. `exact?` closes more than half of these. Many say something true of any operation.

Some holes are there by design. Divisibility has no additive version in Mathlib, so its translation spells out `∃ c, b = a + c`. Others come from tactic internals.

## Gates

They ran before scoring. Their results are in [`generated/sprint10-gates.md`](generated/sprint10-gates.md).

- Two planted holes are found and filled, one of them with a proof that needs the other.
- A planted trap, whose source rests on an axiom with no counterpart, stays open.
- A hidden twin is found again. A second one, whose only proof goes through itself, is not counted as filled.
- Renaming every declaration of the test file gives the same holes.
- A second process gave every recorded proof to the kernel again, here and in both large runs. None was refused, and none uses an axiom that its source does not.

## For a person to fill in

[`generated/sprint10-review.md`](generated/sprint10-review.md) has 100 filled holes drawn at random from those that `exact?` did not close, with an empty label column. No program and no model fills it in. Until someone does, there is no measure of how many are worth having.

## Deviations

- **One rule could not work as written.** The first amendment stops a proof at every constant without an entry. Entries come from statements, so lemmas used only in proofs never have one. The second amendment replaces that rule for proofs. It was committed before any twin was hidden.
- **The finder ran on all of Mathlib once before scoring**, to learn its time and memory. Two totals from its log were seen, as the second amendment says.
- **Known limit.** Proofs that take a class apart by its recursor fail when rule O changed the order of that class.

## Command

```bash
sh container/sprint7.sh gates10
```

```bash
sh container/sprint7.sh measure10
```

```bash
sh container/sprint7.sh holes10
```

```bash
sh container/sprint7.sh explore10
```

All four need the Sprint 7 image, Mathlib volume and recorded hashes, and none uses the network.

## Not measured

Whether a filled hole is worth adding to Mathlib. The blind test on later twins. H1 is still unmeasured.
