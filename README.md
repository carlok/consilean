# consilean

consilean scores pairs of formal statements in Lean corpora on two axes: how similar they are, and how far apart they sit in the dependency graph.

Similar statements that sit near each other are duplicate candidates. Similar statements that sit far apart are candidate hidden connections. Lean's kernel is the authority on whether a connection holds. A similarity score is a pattern, not a claim.

No claim of new mathematics is made.

## Origin

The question comes from [@qazW12345](https://github.com/qazW12345). On [LeanFrontier pull request 340](https://github.com/carlok/LeanFrontier/pull/340) he described an idea he had shelved: embed mathematics papers, then look for pairs that are close in the embedding and far apart in the citation graph, and point an agent at those pairs. He set it aside because of token cost, the expertise required, and licensing.

The reply on that thread suggested trying the idea where a checker can judge it. Use Lean corpora first: the dependency graph is exact, there is no licensing question, and a proof checker can decide whether a suggested connection is real. Alongside that, build a cross-project index of statement fingerprints so projects stop duplicating each other.

consilean is that experiment. qazW12345 is credited as the origin of the question. Contributions are welcome.

## Status

Sprint 0 regenerates the LeanFrontier pilot baselines:

```bash
uv run consilean-baseline
```

Sprint 1 ranks theorems and lemmas with the preregistered score (name-free Weisfeiler–Lehman, plus a normal form that sends `IsSquare` in `ZMod` to an integer congruence):

```bash
uv run consilean-sprint1
```

On the pinned corpus the √−1 twin is the top pair. The notation equivalence is kernel-checked in [`lean/IsSquareModEq.lean`](lean/IsSquareModEq.lean). Tactic probes of the far-near controls are in [`docs/generated/sprint1-probes.md`](docs/generated/sprint1-probes.md): none closed. A coverage smoke of Mathlib, Prove2Me, and Tau Ceti, with no pair ranking, is in [`docs/generated/coverage.md`](docs/generated/coverage.md). The semantic arm was not run.

Sprint 2 freezes Mathlib deprecations whose statements differ, then measures H2 recall at k. Aliases and identical statements are excluded. The first result is [`docs/generated/sprint2-h2.md`](docs/generated/sprint2-h2.md). A second ranking of that same frozen set, after a wider statement reader, is [`docs/generated/sprint2-h2-run2.md`](docs/generated/sprint2-h2-run2.md). Neighbor recall of those pairs on Mathlib `v4.28.0`, extracted read-only, is [`docs/generated/sprint2-h3.md`](docs/generated/sprint2-h3.md). Precision at k for the same snapshot is [`docs/generated/sprint2-h3-precision.md`](docs/generated/sprint2-h3-precision.md). Tactic probes of the pairs recovered at k = 10 in the first H2 run are in [`docs/generated/sprint2-recovered-probes.json`](docs/generated/sprint2-recovered-probes.json). None closed, so [`docs/generated/sprint2-duplicates.md`](docs/generated/sprint2-duplicates.md) stays empty.

```bash
uv run consilean-sprint2
```

Sprint 3 lists the section 5 controls and does not call a model. The budget in [`corpora/sprint3-budget.toml`](corpora/sprint3-budget.toml) is closed until both caps are set above zero.

```bash
uv run consilean-sprint3
```

Sprint 7 hashes every declaration of Mathlib `v4.37.1` with all names removed, and asks whether `to_additive` twins get the same hash. The preregistered recall of 0.70 was missed. The result, with a chance baseline, is [`docs/generated/sprint7-control.md`](docs/generated/sprint7-control.md), and the reason is in [`docs/sprint-7.md`](docs/sprint-7.md). Classes the `to_additive` table does not explain are listed, unlabelled, in [`docs/generated/sprint7-unlabelled.md`](docs/generated/sprint7-unlabelled.md). Declarations that may lack a twin are in [`docs/generated/sprint7-missing-twins.md`](docs/generated/sprint7-missing-twins.md). An equal hash is a pattern, not a claim. This sprint runs in Podman and needs no Python on the host.

```bash
sh container/sprint7.sh measure
```

Sprint 8 rewrites terms by three name-free rules before hashing, mainly by unfolding instances. The preregistered prediction held: recall of at least 0.70, with chance matches under 0.005 and no rewriting rejected by the kernel. The rules were chosen after seeing the Sprint 7 misses on the same pairs, so this test is not blind. The blind one waits for the next stable Mathlib. The result is [`docs/generated/sprint8-control.md`](docs/generated/sprint8-control.md), and the rules are in [`docs/sprint-8.md`](docs/sprint-8.md). An equal hash is still a pattern, not a claim.

```bash
sh container/sprint7.sh gates8
sh container/sprint7.sh measure8
```

Sprint 9 moves the rules into an editable recipe file and adds one on argument order, so that `Pow` and `SMul` meet. The preregistered prediction held: recall of at least 0.95, with chance matches under 0.005 and no failed soundness check. Like Sprint 8, this test is not blind. The result is [`docs/generated/sprint9-control.md`](docs/generated/sprint9-control.md), and [`docs/sprint-9.md`](docs/sprint-9.md) says how to write a recipe. A side result, not reviewed, is a list of theorems that Mathlib states twice: [`docs/generated/sprint9-restatements.md`](docs/generated/sprint9-restatements.md).

```bash
sh container/sprint7.sh gates9
sh container/sprint7.sh measure9
```

Sprint 10 looks for theorems that one theory has and a matching theory lacks, translates statement and proof, and lets the Lean kernel decide. Both preregistered predictions held on 1,000 hidden `to_additive` twins: at least 0.50 found again, and at least 0.80 of those proved. The hash behind it was tuned on the same twins. The result is [`docs/generated/sprint10-hidden.md`](docs/generated/sprint10-hidden.md), and [`docs/sprint-10.md`](docs/sprint-10.md) describes the holes it found in Mathlib itself. A filled hole is a true statement missing in that form, not new mathematics, and nobody has reviewed the list.

```bash
sh container/sprint7.sh gates10
sh container/sprint7.sh measure10
sh container/sprint7.sh holes10
```

Sprint 11 runs the same finder on the Mathlib of September 2026 and checks which twins Mathlib added by December. One preregistered prediction missed: it listed fewer than 0.30 of them, and none of the `to_dual` ones, which it cannot see. The other held, on few cases: theorems with a filled hole gained a twin more than 5 times as often as the rest. A bug in the first scoring was corrected, and [`docs/sprint-11.md`](docs/sprint-11.md) says how. The result is [`docs/generated/sprint11-foresight.md`](docs/generated/sprint11-foresight.md).

```bash
sh container/sprint11.sh gates
sh container/sprint11.sh measure
```

Sprint 12 teaches the finder to swap arguments and gives it the dictionary that Mathlib keeps for `to_additive` and `to_dual`. Four preregistered predictions held: it finds and proves most of 1,000 hidden twins of each key, duals included. The fifth missed, so the hypothesis did: it lists fewer than half of the twins that Mathlib added after September, mostly because their definitions had no dual yet. The result is [`docs/generated/sprint12-tests.md`](docs/generated/sprint12-tests.md). [`docs/sprint-12.md`](docs/sprint-12.md) has the holes it found in Mathlib itself, with proofs, by module.

```bash
sh container/sprint12.sh gates
sh container/sprint12.sh hidden
sh container/sprint12.sh later
sh container/sprint12.sh library
```

Sprint 13 asks whether a program can find the entries that the dictionary of duals still lacks, with the kernel as judge. All three preregistered predictions missed. It finds about a quarter of the entries that Mathlib added after September, because the definitions at the bottom look like their own dual, and equality cannot tell which way round they go. The result is [`docs/generated/sprint13-tests.md`](docs/generated/sprint13-tests.md). [`docs/sprint-13.md`](docs/sprint-13.md) explains the misses and has the links it found that Mathlib does not record. A short report is in [`paper/mirrors.pdf`](paper/mirrors.pdf), and `sh container/paper.sh` builds it.

```bash
sh container/sprint13.sh gates
sh container/sprint13.sh tests
sh container/sprint13.sh library
```

Sprint 14 gives the learned links to Mathlib's own `to_dual`. It accepts every clean link, and every random one that reaches it too, so acceptance proves almost nothing. With the clean links it writes about three in four of the theorem pairs that Mathlib has twice and links neither way. That test is void by its own rule, because four of the generated proofs use an axiom that their source does not. The result is [`docs/generated/sprint14-tests.md`](docs/generated/sprint14-tests.md), and [`docs/sprint-14.md`](docs/sprint-14.md) explains it.

[`docs/generated/open-pairs.md`](docs/generated/open-pairs.md) is the list for people who add `to_dual` tags to Mathlib: the clean links of Sprint 13 that are still open, in an order theory and a category theory section. It marks the pairs that an open pull request already covers. `sh container/open-pairs.sh fetch` compares it with Mathlib again.

```bash
sh container/sprint14.sh gates
sh container/sprint14.sh search
sh container/sprint14.sh score
```

Sprint 15 puts the learned links into Mathlib's own files and builds the whole library. Mathlib builds with 329 of the 340 clean links tagged where the definitions live, and with 208 theorems written by hand deleted and made by `to_dual` instead. The first run, which left out files with more than 1,000 dependents, kept only 0.84 of its tags and missed its prediction of 0.90. The follow-up H16 added the left-out links, and then all 37 refused tags survived. Theorems that `to_dual` makes also separate learned links from random ones: no random link is supported by them. The results are [`docs/generated/sprint15-tests.md`](docs/generated/sprint15-tests.md), and [`docs/sprint-15.md`](docs/sprint-15.md) explains them. The open-pairs list now carries this evidence for each pair.

```bash
sh container/sprint15.sh first
sh container/sprint15.sh wide
sh container/sprint15.sh tables
```

Sprint 16 asks whether a score can pick out, among theorems made by combining others mechanically, the ones that Mathlib later added. It ended at its second gate, so the question is still open. The generator rebuilt 82 of 200 hidden theorems from the right parents, and 180 were needed. The gate before it held: 1,353 of the theorems that Mathlib added between September and December 2026 have a proof from at most four theorems it already had. The plan and the result are in [`docs/sprint-16.md`](docs/sprint-16.md).

```bash
sh container/sprint16.sh reach
```

Sprint 17 asks the same of the score, with hits built from the parents that later proofs name. It ended before its first gate. After two changes and the correction of three errors, the generator rebuilds 122 of 166 old hidden theorems, a share of 0.73, and 0.90 was needed. The score is still untested. See [`docs/sprint-17.md`](docs/sprint-17.md).

```bash
sh container/sprint17.sh changes
```

Sprint 18 keeps the generator and fixes the formulas of the score. It has 50 hits in one half and 41 in the other, which is enough. It ended at the next gate: the kernel refused 2 of 6,091 seeds, both random ones, and none was allowed. No score was computed. One of 17,454 random seeds turned out to be a theorem that Mathlib added later. See [`docs/sprint-18.md`](docs/sprint-18.md).

```bash
sh container/sprint18.sh hits
sh container/sprint18.sh listing
sh container/sprint18.sh others
sh container/sprint18.sh kernel
sh container/sprint18.sh facts
```

Sprint 19 adds one rule, that a seed the kernel refuses is not a seed, and reaches the test. H20 does not hold. The score puts 0.51 of the hits above nine tenths of the random seeds, where chance gives 0.10. Counting how many proofs already use the parents, a dull rule, puts 0.66 there. See [`docs/sprint-19.md`](docs/sprint-19.md) and [`docs/generated/sprint19.md`](docs/generated/sprint19.md).

```bash
sh container/sprint19.sh kernel
sh container/sprint19.sh others
sh container/sprint19.sh settle
sh container/sprint19.sh final
sh container/sprint19.sh tables
```

Sprint 20 puts that dull rule where it would matter, in the drawing itself. H21 holds. A million draws from much used theorems prove 22 theorems that Mathlib added later, and a million even draws prove 7. The first count said 70, but the kernel refuses 49 of those proofs, and the report explains how they got in. See [`docs/sprint-20.md`](docs/sprint-20.md) and [`docs/generated/sprint20.md`](docs/generated/sprint20.md).

```bash
sh container/sprint20.sh control
sh container/sprint20.sh draw
sh container/sprint20.sh kernel
sh container/sprint20.sh verify
sh container/sprint20.sh count
```

Sprint 21 stops asking what Mathlib will add and looks for theorems that nobody has stated. It ended at its second gate. Of 60 random seeds that passed every filter, 41 read at least like an ordinary lemma, and 45 were asked. It was the second try, after one repair of the filters. Two of the 120 statements that were read are worth stating for their own sake, and none is more than that. See [`docs/sprint-21.md`](docs/sprint-21.md).

```bash
sh container/sprint21.sh build
sh container/sprint21.sh form
CONSILEAN_FIRST=used sh container/sprint21.sh pilot
sh container/sprint21.sh sixty
```

Sprint 22 joins theorems only where a rare notion disappears, and tries every pair instead of drawing. It ended at its second gate. Two readers graded 120 statements at each of two levels. At the first level 5 of the 80 listed seeds were worth stating for both, at the second 4, and 8 were asked. All of them are in Mathlib, one step from it, or known, so there is no new mathematics here, and this way of combining theorems is dropped. See [`docs/sprint-22.md`](docs/sprint-22.md).

```bash
sh container/sprint22.sh build
sh container/sprint22.sh described
sh container/sprint22.sh control
sh container/sprint22.sh make 1
sh container/sprint22.sh sift 1
sh container/sprint22.sh make 2
sh container/sprint22.sh sift 2
```

H1 is not measured.

Tables are written to `docs/generated/`. The preregistered tests, including the 27 September amendment on how recall at k is counted, are in [`docs/PREREGISTRATION.md`](docs/PREREGISTRATION.md).

## Future

Sprint 3 calls stay blocked until both caps in [`corpora/sprint3-budget.toml`](corpora/sprint3-budget.toml) are set and an assistant is chosen. The targets are already in [`docs/generated/sprint3-targets.md`](docs/generated/sprint3-targets.md). H1 is the measurement after calls exist.

Sprint 4 is a cross-project index: digests, near-duplicate clusters, recorded bridges, and a query for whether a statement is already somewhere. Mathlib, Tau Ceti, and Prove2Me have only been counted.

Sprint 5 is papers, and only after a positive H1 or a positive result on the preregistered H3 metric.

Sprint 6 transports statements across a checked bridge and asks whether the image already matches a pinned corpus. The full Sprint 4 index does not exist. This sprint builds the smaller lookup it needs: exact digest and normal form across the pinned corpora. Definitions, skips, and commands are in [`docs/sprint-6.md`](docs/sprint-6.md). Tables are [`docs/generated/sprint6-gaps.md`](docs/generated/sprint6-gaps.md), [`docs/generated/sprint6-controls.md`](docs/generated/sprint6-controls.md), [`docs/generated/sprint6-unportable.md`](docs/generated/sprint6-unportable.md), and [`docs/generated/sprint6-rung2-targets.md`](docs/generated/sprint6-rung2-targets.md).

```bash
uv run consilean-sprint6
```

Nothing is submitted to LeanFrontier until a probe or a checked proof closes a bridge. That repo is not edited from here.

## Requirements

Python 3.12 and [uv](https://docs.astral.sh/uv/). The baseline fetches `carlok/LeanFrontier` at the pinned revision into `corpora/cache/` (not committed). Set `CONSILEAN_LEANFRONTIER` to a checkout of that exact commit to skip the fetch.

The equivalence check uses a local Mathlib `v4.34.0` lake project, when one is present next to this repository as `mathlib-v4.34.0-reuse`.

## Tests

```bash
uv run --frozen pytest
```
