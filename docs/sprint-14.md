# Sprint 14

Sprint 13 proposed several hundred `to_dual` links that Mathlib does not record, and a filter called most of them clean. Only consilean and the kernel had judged them. Sprint 14 asks the tool that would use them. Does Mathlib's own `to_dual` take the links, and does it then do useful work? The definitions are the H12 amendment of 19 December 2026 in [`PREREGISTRATION.md`](PREREGISTRATION.md). No claim of new mathematics is made.

## Result

**Test A held and proves almost nothing. Test B is void by its own rule.** Every number is in [`generated/sprint14-tests.md`](generated/sprint14-tests.md).

- **A, acceptance.** `to_dual existing` took every clean link. It also took every random link that reached it, although the kernel did not find the values of those definitions equal. The attribute compares types only. Acceptance says that a link is well formed, not that it is right.
- **B, use.** With the clean links, `to_dual` makes the second theorem from the first in about three of four pairs where Mathlib has both and links neither. The prediction was half. But the plan also said that no generated proof may use an axiom that its source does not, and that the test is void otherwise. Four do. So there is no preregistered result for B.
- **Without the links**, it regenerates about one pair in twenty of the same list. The links do the work.

## What the numbers mean

This part was written after the tests and changes no score. The numbers are in [`generated/sprint14-explore.md`](generated/sprint14-explore.md).

**The four axioms.** They are Lean's usual ones. Two come from an auxiliary proof in the library that took the place of another one. Two come from the conversions that `to_dual` inserts itself. The kernel accepted all the proofs. The rule did not foresee this, and was not changed afterwards. Without those four pairs the share barely moves.

**Who wrote the pairs.** About half of the regenerated pairs were written by hand on both sides. The others come from attributes such as `@[simps]`, or from inside a definition, and save nobody any work. Of those written by hand, about two hundred need the learned links. That is the practical yield: some six hundred lines of Mathlib that `to_dual` could write, spread over many files.

**The filter separates little here.** The doubtful links were accepted just as well, and they regenerate about two pairs in three. So many doubtful links are good, as Sprint 13 suspected. The known bad one, `Algebra.HasGoingDown` with `Algebra.HasGoingUp`, was accepted too. One pair of theorems about it is regenerated. The other fails, and so does every theorem about it that has no twin. Regenerated theorems are better evidence for a link than acceptance, and one of them is not enough.

**Order matters.** If no theorem may use an earlier one, clearly fewer pairs are regenerated. The proof of one theorem needs the dual of the theorems it uses.

## For a Mathlib author

- [`generated/sprint14-regenerated.md`](generated/sprint14-regenerated.md) lists the pairs that were regenerated, and those that were not with the reason.
- [`generated/sprint14-explore.md`](generated/sprint14-explore.md) counts them by module, for pairs written by hand. The order on `WithTop` and `WithBot`, products of upper and lower sets, and projections to intervals are small areas where nearly every pair works.

No person has reviewed these lists. A regenerated theorem is a duplicate that was found, not a discovery. Mathlib may keep some of them apart on purpose.

`to_dual` also made duals for about a quarter of the theorems that have none. Nothing says that anybody wants them.

## What changed after the plan

- **The random control ran out of memory.** Comparing two values could fill 15 GiB. The kernel got the smaller limit of H11 for that question. Both tests and the other controls had ended by then, and their files were kept. No random result had been seen.
- **Private names.** A command cannot name a private declaration, so such items never reached Mathlib. The score counts them as refused. This explains every refusal in the random control, and the only one among the doubtful links. No clean link is affected.
- **Left out of the proposed plan.** The sprint follows a plan by another agent. Its patch to Mathlib was left out before any score, since the author of `to_dual` may say that some links are missing on purpose. The plan called its forecast blind. It is not, because the clean list had been sent to that author.

## Forecast

The H13 amendment fixes a forecast for the first stable Mathlib release of March 2027 or later: Mathlib will have recorded a larger share of the clean links than of the doubtful ones. It was committed before either test was scored. The amendment says why it is not blind. The doubtful links did nearly as well in test B, so it may well fail.

## The report

Nothing in [`paper/mirrors.pdf`](../paper/mirrors.pdf) is contradicted. It does not say that `to_dual` was tried, and it was not edited.

## Gates

They passed before either test. [`generated/sprint14-gates.md`](generated/sprint14-gates.md) has them.

- Planted links and theorems do what is expected, and a failing item leaves the next one alone.
- Two runs give the same bytes.
- A second process gives the generated proofs to the kernel and compares axioms. On the planted cases it found nothing. After the score it found the four above.

## Commands

```bash
sh container/sprint14.sh gates
```

```bash
sh container/sprint14.sh search
sh container/sprint14.sh score
sh container/sprint14.sh explore
```

They need the recorded results of Sprints 12 and 13. None uses the network. `score` refuses to run twice. `tables` writes the tables again from the recorded results.

## Not measured

Whether a link is wanted. Whether Mathlib still builds when the attributes stand in its own files. Whether the generated proofs are as good to read or as quick to check as the ones written by hand. H1 is still unmeasured.
