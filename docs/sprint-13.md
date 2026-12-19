# Sprint 13

There is a short report for readers outside the project: [`paper/mirrors.pdf`](../paper/mirrors.pdf).

Sprint 12 read Mathlib's dictionary of duals and missed most of the later ones. Their statements used definitions that had no entry yet, although the dual was already in the library. Sprint 13 asks whether a program can find those missing entries. It translates a definition with the entries there are, looks for another definition equal to the result, and lets the kernel decide. The definitions are the two H11 amendments of 19 December 2026 in [`PREREGISTRATION.md`](PREREGISTRATION.md). No claim of new mathematics is made.

## Result

**All three predictions missed, and so did H11.** Every number is in [`generated/sprint13-tests.md`](generated/sprint13-tests.md).

- **Later entries.** On the Mathlib of September, the learner finds about a quarter of the entries that Mathlib had added by December. The prediction was half.
- **Right links.** Of its links that the newer key can judge, slightly fewer than nine in ten agree. The prediction was nine in ten.
- **Hidden twins.** A fifth of the linked definitions lost their entries, and 1,000 twins that need them were hidden. With the learned entries the finder lists just under half. The prediction was half. Without the learner it lists almost none.

## What the misses mean

This part was written after the tests and changes no score. The numbers are in [`generated/sprint13-links-missed.md`](generated/sprint13-links-missed.md).

**Shapes that look like their own dual.** Most lost entries were never compared, because they rest on a definition that was itself lost. A few of those carry most of the loss. The largest is `parallelPair`, under `Fork`, `Cofork`, equalizers and kernels. It is built on a shape with two points and two arrows. Mathlib says that the shape is its own dual with the points exchanged. The learner finds that the shape equals itself, leaves the points where they are, and everything above it fails. `WidePullbackShape` and `WidePushoutShape`, under pullbacks, are the same case: two types built alike, so each passes for its own dual. Equality cannot tell these apart. It takes a choice that somebody makes.

**Links that were right in September.** In most of the links counted as wrong, the learner names the same dual as Mathlib and moves arguments where Mathlib does not. In each of those, a signature changed between the two versions. The kernel had accepted the link on the older one. They still count as wrong, because the plan compared with the newer key.

**A flaw in the second test.** The key lists most pairs in both directions. With 1,000 twins drawn from little more than 2,000, the draw often took both directions of a pair, and each hid the source of the other. No finder can reach such a twin. Sprint 12 had the same rule, and a larger population hid the problem. The table gives the share without those twins, which is far above the prediction. That figure was not preregistered, so the prediction stays missed.

## The trials promised too much

The last trial before the freeze came out at the first threshold, and its stricter form below it. Test 1 came out lower than both. The trials removed the entries of modules drawn at random from all of Mathlib. The entries that Mathlib adds next are not random. They are whole areas that nobody had linked, with their shapes at the bottom.

## Links and holes in Mathlib itself

The learner also ran on Mathlib v4.37.1 with nothing removed. The counts and the answers of `exact?` are in [`generated/sprint13-library.md`](generated/sprint13-library.md).

| key | links that Mathlib does not record | for review |
|---|---|---|
| `to_additive` | [`sprint13-links-additive.md`](generated/sprint13-links-additive.md) | [`sprint13-review-additive.md`](generated/sprint13-review-additive.md) |
| `to_dual` | [`sprint13-links-dual.md`](generated/sprint13-links-dual.md) | [`sprint13-review-dual.md`](generated/sprint13-review-dual.md) |

- For `to_dual` there are several hundred pairs, such as `NormalEpi` and `NormalMono`. With them the finder proves a few hundred statements that Sprint 12 did not list, and `exact?` closes about three in ten of those.
- For `to_additive` there are few, and they open few new holes.
- The kernel accepted every link by one of the rules in the amendment. That does not make a link useful. The label columns are empty.

### Bad links, sifted afterwards

`Algebra.HasGoingDown` is linked to `Algebra.HasGoingUp`, and theorems about one do not carry over to the other. The learner takes a definition for its own dual when it cannot decide, and for the order on ideals that is false. [`consilean/anonhash/sift.py`](../consilean/anonhash/sift.py) marks every link that rests on an instance assumed in this way. The rule is exploratory. It was committed before it was checked, and changes no result above.

- [`generated/sprint13-sift.md`](generated/sprint13-sift.md) has the counts, the false alarms and what the doubtful links rest on.
- [`generated/sprint13-clean-dual.md`](generated/sprint13-clean-dual.md) has the links to show to others, by module. Claude read their names and found none that looked wrong. The author of the project looked at 20, and all looked right. No person has reviewed the rest.
- [`generated/sprint13-doubtful-dual.md`](generated/sprint13-doubtful-dual.md) has the rest. Many are probably good: most rest on the category under equalizers or on discrete categories. The learner did not settle either of them.

## What changed after the plan

The second amendment lists the rules that the trials changed, and was committed before either test. Two of them widen the plan: arguments may move in any order that the types give, and two propositions also match when they differ only in the order of hypotheses, with a proof that the kernel checks.

Two faults were found before scoring. The scorer ignored moves inside an argument, and no recorded trial changed when that was corrected. Runs on the older library could also read files of the newer one, and now cannot.

## Gates

They passed before either test. [`generated/sprint13-gates.md`](generated/sprint13-gates.md) has them, with every trial.

- Without learning, the finder writes the recorded Sprint 12 files again, byte for byte.
- Planted definitions get the expected links, and the ones without a dual get none.
- With all theorem entries removed from the key, the learned entries are the same.

## Command

```bash
sh container/sprint13.sh gates
```

```bash
sh container/sprint13.sh tests
```

```bash
sh container/sprint13.sh explain
```

```bash
sh container/sprint13.sh library
sh container/sprint13.sh sift
```

They need what Sprint 12 needs. None uses the network. `tests` refuses to run twice. `tables` writes the tables again from the recorded results.

## Not measured

Whether a learned link is wanted. How far the learner gets if a person names the few exchanged shapes first, such as the two points of `WalkingParallelPair`. H1 is still unmeasured.
