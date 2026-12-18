# Sprint 11

Sprint 10 listed theorems that one theory has and a matching theory lacks. It could not say whether anyone wants them. Sprint 11 asks Mathlib's own history. The same finder runs on Mathlib v4.34.0 of September 2026, and the test is whether it lists the twins that Mathlib had added by v4.37.1. The definitions are the two H9 amendments of 18 and 19 December 2026 in [`PREREGISTRATION.md`](PREREGISTRATION.md). No claim of new mathematics is made.

## Result

**One prediction missed and one held.** Every number is in [`generated/sprint11-foresight.md`](generated/sprint11-foresight.md).

- **Missed: foresight.** The finder listed far fewer of the later twins than the predicted 0.30. It listed some of the `to_additive` ones and none of the `to_dual` ones, which are most of the sample.
- **Held: pointing.** Theorems with a filled hole gained a twin much more often than the other theorems tried, well past the predicted factor of 5. This rests on five theorems. The others also include many that can have no twin, which makes the ratio easier to reach.

Twelve filled holes of the September library state a theorem that Mathlib has now, under a name it did not have then. They are in [`generated/sprint11-came-true.md`](generated/sprint11-came-true.md). One is `AddSubgroup.normal_of_index_eq_two`. All come from theory pairs that a key links. No hole from an unlinked pair was filled by Mathlib.

Most filled holes are still missing three months later. That does not make them wrong or useless. Nobody may have looked.

## Why it sees no duals

The finder learns to replace one constant by another. Duality mostly keeps the constants and swaps their arguments: `a ≤ b` becomes `b ≤ a`, and composition runs the other way. Theorems related like this never get one hash, and there is no second theory to pair with. Sprint 10 could not show this limit, because its hidden twins were all from `to_additive`.

## The score was corrected

The first scoring listed none of the later twins. That was a bug in the scoring code, not in the finder.

- **What was wrong.** The definition leaves out a twin whose statement an older theorem has. The code looked that up in a file that also held the finder's own holes. So every twin the finder had predicted was thrown out as already there.
- **How it showed.** The second table listed holes that had become theorems, and some of those were later twins.
- **What changed.** The code now follows the definition. It gives 80 later twins, the number written down before the run. The finder was not run again, and its files are the same. A test has the case.
- **Effect.** The first prediction missed both times. The second went from missed to held. The output as first scored is in commit `b884dda`.

## Gates

They ran before the finder saw the older library. Their results are in [`generated/sprint11-gates.md`](generated/sprint11-gates.md).

- The finder gives the recorded Sprint 10 files again, byte for byte.
- The planted holes and traps of Sprint 10 get the same verdicts on the older Lean.
- Every statement of the older library survives being written as text and read back. This gate failed at first, because the text lost the difference between `let` and `have`. The second amendment records it.

## Command

```bash
sh container/sprint11.sh image
```

```bash
sh container/sprint11.sh prepare
```

```bash
sh container/sprint11.sh gates
```

```bash
sh container/sprint11.sh measure
```

They need the Sprint 7 image, volume and hashes, the `consilean-lean:v4.34.0` image, and the local tree `mathlib-v4.34.0-reuse`. None uses the network. `score` in place of `measure` scores the recorded holes again without running the finder.

## Not measured

Whether a filled hole is worth adding. The label columns of Sprints 9 and 10 are still empty. A longer gap between versions would give more twins and needs a download. H1 is still unmeasured.
