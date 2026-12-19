# Sprint 12

Sprint 11 showed that the hole finder cannot see duals. They keep the constants and swap their arguments, and the finder only learned to replace one constant by another. Sprint 12 teaches it to swap. It also stops learning the dictionary and takes the one Mathlib keeps for `to_additive` and `to_dual`. The definitions are the three H10 amendments of 19 December 2026 in [`PREREGISTRATION.md`](PREREGISTRATION.md). No claim of new mathematics is made.

## Result

**Four predictions held and one missed, so H10 missed.** It needed all five. Every number is in [`generated/sprint12-tests.md`](generated/sprint12-tests.md).

- **Held: hidden twins.** With 1,000 twins of each key hidden, the finder lists nearly all of the `to_additive` ones and most of the `to_dual` ones, and proves most of those. The kernel accepted every recorded proof a second time.
- **Missed: later twins.** On the Mathlib of September, the finder lists fewer than half of the twins added by December. Sprint 11 listed fewer still, and no duals at all. Now some duals are there.

The trials on separate pairs came first, and the rules changed between them. So the good scores on hidden twins come from a tuned finder, on pairs from the same population.

## Why later duals are missed

[`generated/sprint12-later-missed.md`](generated/sprint12-later-missed.md) lists every case. Most often the statement uses a definition that had no dual in September, such as `Fork` or `IsCoatom`. Mathlib gave the definition its dual in the same three months as the theorem. A dictionary that is read and not learned cannot run ahead of its authors. Sprint 11 learned its own and did worse.

The hidden twins are the easier test for this reason: there, every definition already has its entry.

## Holes in Mathlib itself

The same finder ran on Mathlib v4.37.1 with nothing hidden. The counts and the answers of `exact?` are in [`generated/sprint12-library.md`](generated/sprint12-library.md).

| key | filled holes by module | for review |
|---|---|---|
| `to_additive` | [`sprint12-filled-additive.md`](generated/sprint12-filled-additive.md) | [`sprint12-review-additive.md`](generated/sprint12-review-additive.md) |
| `to_dual` | [`sprint12-filled-dual.md`](generated/sprint12-filled-dual.md) | [`sprint12-review-dual.md`](generated/sprint12-review-dual.md) |

- For `to_additive` nearly every hole has a proof.
- For `to_dual` most holes stay open, and many of them are false. The proof that stops most often uses `0 ≤ 1`, whose dual would be `1 ≤ 0`. The kernel refuses such proofs. Only the filled holes are worth reading.
- Some filled holes are of no use: lemmas made for a tactic, or for `simps`. Maintainers also leave twins out on purpose. The label columns are empty and are for a person to fill.

## What changed after the plan

The plan was committed before any code. Two amendments followed, both before scoring.

- The first corrected the rule for fixed types such as `ℕ`, which would have left products over `ℕ` untranslated.
- The second came after the trials. A constant without an entry now stays when its type is its own translation. Entries that move the arguments of an argument are used. Three more parts of Mathlib's dictionary are read. None of them names the twin of a theorem.

The second test stopped once before it ran, because two containers built the same program in one folder. Nothing had been scored. The build was fixed and the test ran once. The first test was not repeated.

## Gates

They passed before either test, and their results are in [`generated/sprint12-gates.md`](generated/sprint12-gates.md) with every trial.

- Without a key, the finder writes the recorded Sprint 10 files again, byte for byte.
- Planted theories get the expected verdicts: holes that need a swap, a hidden twin, traps that rest on an axiom, and a fixed type.
- With all theorem entries removed from the key files, the output is the same. The answers do not reach the finder.

## Command

```bash
sh container/sprint12.sh extras
```

```bash
sh container/sprint12.sh gates
```

```bash
sh container/sprint12.sh hidden
```

```bash
sh container/sprint12.sh later
```

```bash
sh container/sprint12.sh library
```

They need what Sprint 11 needs. None uses the network. `hidden` refuses to run twice. `tables` writes the tables of the gates and tests again from the recorded results.

## Not measured

Whether a filled hole is worth adding. A dictionary that is part read and part learned might see the duals of new definitions, and was not tried. H1 is still unmeasured.
