# Preregistration

Recorded before any measurement of H1, H2, or H3. The Sprint 0 baselines reproduce a pilot that was already run. They are not a test of these hypotheses.

A later change to this file is a dated amendment. Silent edits are not allowed.

Corpus for Sprint 0 and Sprint 1 LeanFrontier runs: `carlok/LeanFrontier` at `79800a5709a415e43230ffe1349bf89946f697c1`, Lean `v4.34.0`, Mathlib `v4.34.0`. The pin lives in [`corpora/leanfrontier.toml`](../corpora/leanfrontier.toml). Every run stores that revision, a seed, and a config file.

No claim of new mathematics is made.

## H1 — discovery

Statement pairs at hub-aware graph distance at least d. The top-k by the primary similarity score yield kernel-checked bridges at a higher rate than matched random pairs, at the same per-pair budget.

- Primary distance cutoff: **d = 4**. Also report d = 8 and the no-path bucket (no undirected path in the corpus import graph).
- Hub sensitivity, three settings, reported separately: drop the highest-degree 0%, 1%, and 5% of modules, and the same three fractions of constants.
- Primary score, once the Sprint 1 views exist: the mean of the min-max normalized **name-free Weisfeiler–Lehman** score and the **normal-form** score. Weights are not retuned after the twin's rank is known.
- Reported separately, and not part of the primary rank: exact digest, and the semantic embedding arm. The semantic arm is also scored on MELD.
- Primary k = 10. Also report k = 50 and k = 100.
- Matched random pairs: the same distance bucket, sampled without replacement, the same number of pairs, seed stored with the run.
- Sprint 1 probe budget, no tokens: for each direction `A ↔ B`, `A → B`, and `B → A`, the tactics `rfl`, `simp`, `norm_num`, `tauto`, `omega`, `decide`, `exact?`, `apply?`, `aesop`, `grind`, with a 10 second limit per tactic attempt. Record closed, open, or timeout.
- Sprints 0–2 spend no tokens. Sprint 3 does not start until the operator sets a per-pair token cap and a total cap.

## H2 — duplicates

Known duplicates are recovered as recall at k against a ground-truth set.

- Primary k = 10. Also report k = 1, 5, and 50.
- Sprint 0/1 control: the LeanFrontier √−1 twin, `isSquare_neg_one_mod_markovNumber` and `exists_sq_modEq_neg_one_markovNumber`. The statements differ.
- Mathlib ground truth is collected in Sprint 2 and frozen, with a count and a content hash, before any H2 score is computed. The set is deprecations and deduplication pull requests whose statements differ. Pure renames are excluded.

## H3 — replay

Replay the corpus in time slices. Top-ranked far pairs are later connected (by an import, a bridge, or a dedup) more often than matched random pairs.

- Windows: 1, 3, 6, and 12 months.
- Metric: precision at k against matched random pairs in the same distance bucket.
- Uncertainty: 1000 bootstrap resamples, 95% percentile interval. The seed and the config are stored with the run.
- Report the result for every window. A handful of famous links is not the evaluation.

## Amendment 2026-09-27

H2 recall at k is the fraction of frozen pairs whose partner is among the k nearest declarations to the old one. A single global top-k list cannot hold more true pairs than k, so it is not the recall of a set. The neighbor order is the one induced by the preregistered primary score: normal-form matches first, then name-free Weisfeiler–Lehman cosine. A tie does not push the partner down. The weights are unchanged.

## Amendment 2026-10-05 — H4 transport

A transported proof is not a finding. Rewriting along a checked `↔` is provable by construction. H4 records a map: which transported statements already match a pinned corpus, and which of those that do not match can be restated without the bridge lemma.

The match rule is frozen here, before the run. A match is exact digest equality or normal-form equality, the views from Sprint 1. The digest is the sha256 of the whitespace-normalized signature. Name-free Weisfeiler–Lehman cosine is stored on a row and is not a gate. No cosine cutoff is introduced.

Neighbourhood of an endpoint: a declaration whose signature, not its docstring, contains an endpoint name or one side of the seed `↔`. The seed is [`lean/IsSquareModEq.lean`](../lean/IsSquareModEq.lean). Its sides are `IsSquare (-1 : ZMod m.natAbs)` and `∃ r : ℤ, r ^ 2 ≡ -1 [ZMOD m]`, and the same two formulas at `n.markovNumber`. The LeanFrontier endpoint names are `isSquare_neg_one_mod_markovNumber` and `exists_sq_modEq_neg_one_markovNumber`.

- **H4a.** Fraction of transported statements that match some pinned corpus, per bridge and per corpus pair. No predicted value.
- **H4b.** Not measured. A fake bridge would be an `↔` the kernel rejected. Open and timeout probes are a budget outcome, not a rejection. There is no such set.
- **Positive control.** `to_additive` at the pinned Mathlib, if a source scan finds the attribute. Hide the additive side. Transport the multiplicative signature with the frozen segment map below, then apply the match rule. Primary denominator: every `to_additive` on a theorem, lemma, def, or abbrev. Instances are outside the declaration reader; they are counted and left out of the denominator. An additive name that is not a source declaration is not recovered. Recall at k = 1, 5, and 10 is the fraction whose additive declaration is within that rank among the normal-form matches, ordered by name-free cosine. Ties do not push the partner down. A digest match has rank 1. Seed stored with the run: `0`.
- The segment map, applied to a camel-case or snake-case piece, longest first: `smul`/`hmul`/`mul`/`inv`/`div`/`one`/`semigroup`/`monoid`/`group` become `vadd`/`hadd`/`add`/`neg`/`sub`/`zero`/`addSemigroup`/`addMonoid`/`addGroup`, keeping the piece's initial case. In a signature, the tokens ` * ` and ` / ` become ` + ` and ` - `. `⁻¹` is not rewritten. This map is not retuned after the table exists.
- If the scan finds no `to_additive` attribute, the control is absent.
- **Rung 0.** Rewrite with the seed bridge and close with the original theorem. A closure is an engineering check. A failure is a tooling note, not a mathematical result.
- **Rung 1.** The transported statement, bridge lemma not in scope, tactics and 10 second limit from H1.
- **Rung 2.** Names of gaps that rung 1 did not close. No model call while either cap in [`corpora/sprint3-budget.toml`](../corpora/sprint3-budget.toml) is zero.
- **Replay.** The 1/3/6/12-month variant is not measured. The preregistered H3 precision-at-k is still unmeasured, and this sprint does not invent that comparison.
- **Stopping.** Score once. Do not retune the match rule or the segment map after the gap list.

Kernel checks stay on Lean `v4.34.0`. Tau Ceti is text lookup only. Prove2Me is declarations only. Other local Mathlib projects are not pinned.

## Amendment 2026-10-05 — H3 candidate set

The H3 metric is unchanged: precision at k of the top-ranked far pairs that are later connected, compared with matched random pairs in the same distance bucket. Windows remain 1, 3, 6, and 12 months. Uncertainty remains 1000 bootstrap resamples, the 95% percentile interval, seed `0`.

Mathlib is too large to score every declaration pair. The candidate universe for this run is the read-only `v4.28.0` snapshot. A candidate is two declarations that share a normal form and sit in different modules. An unparsed signature is not a candidate. This run uses hub drop 0%. Distance at least 4 is the primary far bucket. Distance at least 8, and the no-path bucket, are reported separately. The 1% and 5% hub drops are not this run.

Order inside a bucket: name-free Weisfeiler–Lehman cosine, highest first. Equal cosines are ordered by the sorted pair names, so the cutoff does not depend on dict order. Primary k = 10. Also report k = 50 and k = 100.

Later connected means the unordered pair of full declaration names is a frozen deprecation pair whose `since` date is inside the window. A new import edge is not a connection event in this run. The random control draws the same number of pairs from that same universe and bucket, without replacement, seed `0`.

The earlier neighbor-recall table is a different measurement and stays where it is.

## Amendment 2026-12-18 — H5: anonymous content hash

Written and committed before any hash is computed. The Sprint 6 positive control works on source text and name segments. It recovered 70 twins, recall 0.0052. H5 asks whether a hash of the elaborated term, with every name removed, puts Mathlib's `to_additive` twins in the same class. An equal hash is a pattern, not a claim.

### Hash definition

Definition (blind hash):

- A reference to a constant is replaced by that constant's hash. No constant name, namespace, field name or binder name enters the hash.
- Bound variables are de Bruijn indices. Universe parameters are positional. Metadata nodes are erased. Literals and binder kinds (explicit, implicit, instance) are kept.
- Theorems hash their type only. Definitions hash type and value. Axioms and opaques hash their type.
- A mutual inductive block is hashed as a unit, with references inside the block replaced by position in the block. Constructors, recursors and projections hash as (block hash, role, index).
- Hash every constant, including auxiliary ones, so references resolve. Mark auxiliary and internal constants and exclude them from all reported counts.

### Details the definition leaves open, fixed here

- The hash is 128 bits, two 64-bit lanes. It is not cryptographic. Equal hash is read as equal structure.
- Every hash input starts with a tag for its kind: theorem, definition, axiom, opaque, quotient primitive, inductive block, constructor, recursor, projection. A theorem and an axiom of the same type do not collide.
- Strict-implicit is a fourth binder kind. The `have`/`let` flag on a let node is kept. Universe levels are hashed as written, without normalization. Reducibility and safety are not hashed.
- A block hashes, in order, each type's parameter count, type and constructor types. The index of a constructor, recursor or projection is the pair (type in the block, position in the type).
- Unsafe definitions may refer to themselves. A recursive unsafe group is hashed as a unit, with references inside it replaced by position, as for an inductive block.
- A string or quoted name inside a definition's value is a literal and is kept, even when it spells a declaration.
- Term size is the number of nodes of the hashed terms, counted as trees.

### Gold key

The gold key is the state of the environment extension `Mathlib.Tactic.ToAdditive.translations` after `import Mathlib` at the pin in [`corpora/mathlib.toml`](../corpora/mathlib.toml). It is declared in `Mathlib/Tactic/Translate/ToAdditive.lean` and maps a source name to a translation and a reorder. The `to_dual` table is a different extension and is not part of the key.

- Denominator: every gold pair whose both sides are theorems, definitions, structures or inductives. The kind is the kernel's. A pair with an auxiliary side is excluded. An entry that maps a name to itself is not a pair and is excluded, since it would collide by construction. Every exclusion is counted with its reason.
- A reorder pair is an entry whose stored argument reorder is not empty. The table does not say whether the reorder was written or guessed. A pair with only a universe reorder stays in the main set and is counted.
- A pair is recovered when its two hashes are equal. Recall is recovered over denominator.

### Auxiliary constants

A constant is auxiliary when the rule of Batteries' `Lean.Environment.isAutoDecl` says so. That rule looks through private names, so a private declaration is not auxiliary for being private. Constructors, recursors and quotient primitives are hashed and are not counted as declarations.

### Prediction

Exact-collision recall on non-reorder pairs is at least **0.70**. Reorder pairs are predicted to mostly fail. Their recall is reported without a threshold.

Noted before the run, and not a change to the prediction: the numerals `1` and `0` are literals and are kept. A pair that says `1` on one side and `0` on the other cannot collide, and neither can a pair that refers to it.

### Chance baseline

The same number of random pairs as the non-reorder denominator, seed `0`. For each gold pair, two distinct non-auxiliary declarations are drawn with the kind and the exact term size of the gold source. If fewer than two exist, the nearest size with two is used, the smaller on a tie. A draw that is a gold pair is redrawn. If a pool holds no other pair after 100 draws, the nearest next size is used.

### Descriptive tables, without a threshold

- A missed pair is *local* when its two sides have the same set of direct dependency hashes, and *inherited* otherwise.
- Collision classes: two or more non-auxiliary declarations with one hash, over the whole environment of `import Mathlib`. Axioms and opaques are included. A class is fully explained when gold pairs, reorder or not, connect all its members.
- Unlabelled classes: the classes that are not fully explained, largest first, then by first member name, at most 200.
- Missing-twin candidates: non-auxiliary declarations with no partner, at least one direct dependency, and a partner for every direct dependency. A partner is any other constant with the same hash, auxiliary or not. Direct dependencies are the constants in the hashed terms, so a theorem's proof does not count. Most distinct dependencies first, then by name, at most 200.

Score once. The hash, the denominator and the threshold are not retuned after the tables exist. A miss is written down as the result. No model is called.

## Amendment 2026-12-18 — H5 pin

Written and committed before any hash is computed. The operator asked for the latest Mathlib. H5 runs on Lean and Mathlib `v4.37.1`, the latest stable release on this date, at the pin in [`corpora/mathlib-sprint7.toml`](../corpora/mathlib-sprint7.toml). This replaces the pin named in the H5 amendment above. Earlier sprints and the kernel checks stay on `v4.34.0`.

The gold key is the same extension, `Mathlib.Tactic.ToAdditive.translations`, declared in the same file. In this release `to_additive_do_translate` writes entries that map a name to itself. They are excluded by the rule above. The hash, the denominator, the prediction and the threshold are unchanged.

Sprint 6 measured its control on `v4.34.0`, with a different denominator. Its recall and the H5 recall are not measured on the same set.

## Amendment 2026-12-18 — H5 universe levels

Written and committed before any gold pair is scored. The renaming test failed on one structure of the test file, whose universe is `max u v`. Lean orders the arguments of `max` by parameter name, so a level hashed as written lets names into the hash. That contradicts the first rule of the hash definition.

The arguments of `max`, with nested `max` flattened, are now hashed in the order of their own hashes. This replaces "Universe levels are hashed as written, without normalization" in the H5 amendment. Nothing else about a level is normalized, and `imax` is hashed as written. The denominator, the prediction and the threshold are unchanged.

## Amendment 2026-12-18 — H6: anonymous hash after unfolding

Written before any hash with these rules is computed. H5 missed: its recall is in [`generated/sprint7-control.md`](generated/sprint7-control.md) and stays the result of Sprint 7. H6 asks whether the same hash, taken after a short list of name-free rewrite rules, puts more `to_additive` twins in one class without merging unrelated declarations. An equal hash is a pattern, not a claim.

### What was seen before this was written

The rules were chosen after looking at the H5 misses, so the main test below is not blind. [`generated/sprint8-ceiling.md`](generated/sprint8-ceiling.md) estimates, from the H5 hashes and the gold key, how far recall could rise if given differences between twins were removed. No single difference accounts for most of the misses. Numerals, argument order and parent links block each other. The rows that remove parent links are loose, and none of the rows is a prediction.

Sorting the arguments of a constant was considered and rejected. `HPow` and `HSMul` have equal H5 hashes, so no order computed from the declaration can tell `a ^ n` from `n • a`. Unfolding can. At the pin, Lean accepts each of these by `rfl` at instance transparency:

```lean
example {M} [Monoid M] (a : M) (n : Nat) : a ^ n = NPow.npow n a := by with_reducible_and_instances rfl
example {M} [AddMonoid M] (a : M) (n : Nat) : n • a = NSMul.nsmul n a := by with_reducible_and_instances rfl
example {M} [One M] : (1 : M) = One.one := by with_reducible_and_instances rfl
example {M} [Zero M] : (0 : M) = Zero.zero := by with_reducible_and_instances rfl
```

### Rules

The H5 hash definition, with its universe amendment, is unchanged. It is applied to rewritten terms: the types, values and constructor types that H5 hashes. A reference is still replaced by the hash of the constant, which is now its H6 hash. Size and direct dependencies are those of the rewritten terms.

- **U, unfold instances.** Take a projection of a class, as a projection function or a primitive projection, applied to an instance `s`. Reduce `s` to weak head normal form, unfolding only definitions whose reducibility status is `reducible` or `instance_reducible`. If the result is a constructor application, replace the projection by that field, apply the remaining arguments, beta-reduce, and repeat. If not, keep the projection and `s`, with the rules applied inside `s`.
- **P, shortest parent path.** After U, take a maximal chain of parent projections from an instance `x` of a class `C` to a class `D`. Replace it by the shortest chain from `C` to `D` with the same arguments of `D`. The parents of a class are those Lean records for the structure, subobject or not. Between chains of equal length, take the one whose sequence of parent positions is lexicographically first.
- **E, erase elaboration hints.** `optParam α v` and `autoParam α t` become `α`.

Subterms are rewritten until no rule applies. Ordinary numerals stay: `(2 : ℕ)` becomes its literal, and `n + 0` and `n + 1` do not meet.

Every rule replaces a term by one that should be definitionally equal. No rule may name a declaration, except `optParam` and `autoParam`, and no rule may pair two declarations. A rule that says `Mul` corresponds to `Add` would be the gold key read back. Names may be used to look up a definition, a reducibility status or a class parent. They do not enter the hash and do not break ties.

A constant gets at most 100,000 unfolding steps. Past that it is hashed on its original terms and counted as over budget. The number is reported.

The rules are a recipe: a list of letters passed to the hasher. The recipe of H6 is `U,P,E`.

### Gates, before any gold pair is scored

A gate that fails stops the sprint until the code is fixed. Fixing code to match the rules above is allowed here. Changing a rule needs a new dated amendment.

- **Empty recipe.** With no rule, the hash table is byte-identical to the H5 table.
- **Soundness.** 10,000 non-auxiliary declarations, drawn uniformly without replacement with seed `0`. The Lean kernel at the pin checks that the rewritten type, and the value of a definition, is definitionally equal to the original. One answer of "not equal" fails the gate. A check that exceeds 60 seconds is undecided and is counted.
- **Renaming.** The H5 renaming test passes with the recipe on.
- **Must differ.** Over a commutative ring: `a - b` and `b - a`, `a + b` and `a * b`, `a + 0 = a` and `a + 1 = a`. Over `ℕ`: `n + 0` and `n + 1`, and the instances of addition and multiplication. Over a preorder: `a ≤ b` and `b ≤ a`, with `a` bound first in both. Each is a pair of definitions in a fixture file.
- **Must collide.** `Monoid` and `AddMonoid`, `MulOneClass` and `AddZeroClass`, and the four pairs of the H5 smoke test as they behaved there. These are the only gold pairs that may be looked at during development.

The kernel check runs on Lean `v4.37.1`, inside the Sprint 7 container, and is not one of the project's bridge checks, which stay on `v4.34.0`.

### Main test

Same pin, gold key, exclusions, denominator, auxiliary rule and chance procedure as H5. The denominator is fixed by kinds and flags, not by hashes, so it is the same set of pairs. Sizes in the chance procedure are H6 sizes.

H6 holds when both are true:

- Exact-collision recall on non-reorder pairs is at least **0.70**. This is the H5 threshold, carried over and not fitted to the ceiling.
- The chance rate is at most **0.005**.

Reorder pairs are predicted to mostly fail, because a lemma about an arbitrary `Pow` or `SMul` has nothing to unfold. Their recall is reported without a threshold.

After scoring, the soundness check runs on both sides of every pair that H6 recovers and H5 does not. One answer of "not equal" there means H6 does not hold, whatever the recall.

### What each rule adds

All eight recipes, from empty to `U,P,E`, are scored on the same pairs and reported in one table. Only `U,P,E` tests H6. Another recipe that scores higher does not replace it. Prediction: no recipe without U reaches 0.40.

### Second tests

- **Later twins, blind.** The gold pairs of the first stable Mathlib release after `v4.37.1`, less every pair with a side that is not new. A side is not new when its name is a constant of the `v4.37.1` environment, or when its H5 hash is that of a side of the `v4.37.1` key, which catches a rename. The code is frozen at the commit that scores the main test, apart from edits a new Lean version needs to compile, which are listed. Prediction: recall on non-reorder pairs at least **0.70**. With fewer than 100 such pairs, the recall is reported and the prediction is not tested. Until that release exists, this is written down as not measured.
- **`to_dual`.** The table `Mathlib.Tactic.ToDual.translations` at the pin. Its source file was read for the format. Its entries were not. It stores a pair in both directions, so each unordered pair counts once. Exclusions are those of H5. No threshold. Recall is predicted to be low, because duality often swaps two arguments of one type, as in `a ≤ b`, and no rule here reorders arguments.

### Descriptive tables, without a threshold

- Pairs that H5 recovers and H6 does not.
- Constants over budget, and undecided soundness checks.
- The local and inherited misses, collision classes, unlabelled classes and missing-twin candidates of H5, with the same definitions and caps. The number of unexplained classes is shown next to the H5 number. Nothing is labelled as a finding.

Score once. The rules, the denominator and the thresholds are not retuned after the tables exist. A miss is written down as the result. No model is called.

## Amendment 2026-12-18 — H6 rule P, and details of rule U

Written before any gold pair is scored with a recipe, apart from the pairs the H6 amendment names for development. Rule E's two names aside, the code names only `Nat.zero` and `Nat.succ`, to read a literal as a constructor.

Rules U and P as first written can undo each other without end. Some parents are stored in a class, and the projection reads them. Others are auxiliary: the projection builds the parent from fields. P could choose a shorter chain through an auxiliary parent, and under a further projection U unfolds that parent back to the longer chain.

- **P, preferred parent path.** After U, take a maximal chain of parent projections from an instance `x` of a class `C` to a class `D`. Consider the chains from `C` to `D`, with the same universes and arguments of `D` after U, in which every auxiliary parent comes after every stored one. Those are the chains U leaves alone. Take the one with the fewest auxiliary parents, then the shortest, then the one whose sequence of parent positions is lexicographically first. This replaces "the shortest chain" in the H6 amendment. The comparison is made once per class and chain, on variables. If no such chain is found, the original stays.

Details of U that the H6 amendment leaves open:

- Weak head reduction includes beta, `let`, projections of any structure, and a recursor whose major premise reduces to a constructor. A natural-number literal counts as its constructor there. It does not include eta for structures, the K rule for a premise that is not a constructor, or arithmetic on literals.
- One unfolding step is one definition unfolded, one projection reduced, or one recursor reduced. Equal subterms of a constant are rewritten once and counted once.

Details of the soundness gate: the kernel also type-checks every rewritten term. A term it rejects counts as "not equal", unless it rejects the original term too. It does that for every term that mentions an `unsafe` constant. Such a declaration is undecided, and so is one with any other kernel error. Both are counted. A first run of this gate, before this paragraph, rejected three declarations of the sample. All three are `unsafe`, and the kernel rejects their original terms with the same error.

The recipe, the gates, the denominator, the predictions and the thresholds are unchanged.

## Amendment 2026-12-18 — H7: recipes in a file, and argument order

Written before any hash with these rules is computed. H6 held, on pairs that had been looked at. Its result is in [`generated/sprint8-control.md`](generated/sprint8-control.md) and does not change. H7 asks two things. Can a recipe be written in a small language, with rules a user adds? Does one more name-free rule, on argument order, recover most of what H6 misses? An equal hash is a pattern, not a claim.

### What was seen before this was written

H6 misses were traced after scoring. Most of them depend on one pair, `Pow` and `SMul`, whose type parameters and arguments come in opposite orders. That trace was exploratory, and the rule below was chosen because of it. The main test is not blind.

Earlier work covers parts of this. [Yatima](https://github.com/argumentcomputer/yatima) hashes Lean terms without names. [Gauthier and Kaliszyk](https://arxiv.org/abs/1405.3906) match constants across libraries by the shape of their theorems, and [Gauthier, Kaliszyk and Urban](https://ckaliszyk.github.io/d/16/tgckju-cicmwip16.pdf) adapt this to analogies within one library. [Leßmann, Henniger, Poesia and Amin](https://arxiv.org/abs/2611.29603) find duplicate Mathlib theorems modulo argument order and rewriting, with kernel-checked certificates. Mathlib has its own finder, `Mathlib.Tactic.DuplicateDecls`. The last two compare statements over the same constants. This project removes the constants' names, so it also groups statements about different ones.

### The recipe language

A recipe is a text file. One rule per line, applied as a set. `#` starts a comment. An unknown rule or an unknown declaration is an error, and nothing is hashed.

| line | meaning | class |
|---|---|---|
| `unfold instances` | rule U of H6 | definitional |
| `prefer parent paths` | rule P of H6 | definitional |
| `erase hints` | rule E of H6 | definitional |
| `unfold NAME` | unfold the definition `NAME` wherever it occurs, then beta-reduce | definitional, names a declaration |
| `order operations` | rule O, below | reordering |
| `order NAME params I J … args I J …` | one fixed reordering of the operation class `NAME` | reordering, a hint |

A hint carries knowledge a person supplied. Every table made with a recipe prints the whole recipe and the number of lines that name a declaration. A gold pair with a side named in the recipe is left out of the score of that recipe and counted. No line can pair two declarations, and no line can say that one constant equals another.

### Rule O, order of operations

An *operation class* is a class with no parent and one field, which is not a proof, with at most four parameters and at most four explicit arguments in the field.

For such a class, consider every reordering of its parameters together with every reordering of the field's explicit arguments that keeps the declaration well-formed. Arguments of the same type keep their relative order. Universe parameters are renumbered by first use in the new parameter order. Hash the class under each reordering and take the one with the smallest hash. On a tie, take the first in lexicographic order, with the original order first. The choice reads no name.

The class, its constructor, its field and every application of them are rewritten to the chosen order, after the definitional rules. An application with too few arguments is eta-expanded first. Recursors keep their form. A constant that uses the recursor of a reordered class is counted.

Rule O does not touch the order of the hypotheses of a theorem, or the arguments of any other definition.

### Gates, before any gold pair is scored

A gate that fails stops the sprint until the code is fixed. Changing a rule needs a new dated amendment.

- **Same as before.** An empty file reproduces the H5 table, and `unfold instances`, `prefer parent paths`, `erase hints` reproduces the H6 table, both byte for byte.
- **Soundness of the definitional rules.** The kernel check of H6, with the same sample, seed and verdicts, run before rule O is applied.
- **Soundness of reordering.** The kernel cannot check this one, since a reordered term is not definitionally equal to the original. Instead, undoing the reordering must give back the term as it was before rule O, exactly, up to eta. One failure in the same sample fails the gate.
- **Renaming.** The renaming tests of H5 and H6 pass with rule O on, and so does one with an operation class whose order changes.
- **Must differ.** The H6 list. For one type with `Pow α α`, `a ^ b` and `b ^ a`. For one type with `SMul α α`, `a • b` and `b • a`.
- **Must collide.** `Pow` and `SMul`, `Pow.pow` and `SMul.smul`. With the H6 development pairs, these are the only gold pairs that may be looked at during development.
- **Bad recipes.** A misspelled rule, an unknown declaration, and a reordering that is not a permutation are each refused.

### Main test

The recipe is `unfold instances`, `erase hints`, `order operations`. Rule P added no pair in H6 and is left out. Same pin, gold key, exclusions, denominator, auxiliary rule and chance procedure as H5.

H7 holds when all three are true:

- Recall on non-reorder pairs is at least **0.95**.
- The chance rate is at most **0.005**.
- After scoring, both soundness checks run on both sides of every pair that H7 recovers and H6 does not, with no failure.

Reorder pairs are reported without a threshold. Most are predicted to fail still, because their hypotheses are also in another order.

### A hint against the rule

A second recipe replaces `order operations` with one hint, `order Pow params 2 1 args 2 1`. Prediction: it recovers at least 95% of the non-reorder pairs that rule O adds to H6. This asks whether one line from a user can do the work of a general rule. It does not test H7.

### What the classes contain

Counts, without a threshold, for the H7 recipe:

- Every group of operation classes that rule O makes equal and H6 did not, in full.
- Unexplained classes of theorems, split in two. A *restatement* class has two members whose statements are the same Lean term after the definitional rules, names of constants included, binder names and universe names aside. Any other class is an *analogy*: the same shape over different constants.
- How many restatement pairs `Mathlib.Tactic.DuplicateDecls` also reports at the pin, with its own filters.
- A review sheet of 100 analogy classes drawn with seed `0`, with names, statements and an empty label column. No label is filled in by a program or a model. If the operator labels it, the labels are *twin worth having*, *same shape only*, *deliberate*, or *unclear*, and the share of each is reported.
- The H5 tables of missing-twin candidates and unlabelled classes, with the same caps.

### Blind test

The test on later twins from the H6 amendment is unchanged and still not measured. When its release exists, the H7 recipe is scored on the same pairs next to H6, with the same exclusions. Prediction: recall at least **0.90**. The lower figure allows for classes that are new in that release.

### Out of scope

Rules backed by a proved equation, such as rewriting with a named theorem. Rules that reorder hypotheses. Any rule that pairs two declarations.

Score once. The rules, the denominator and the thresholds are not retuned after the tables exist. A miss is written down as the result. No model is called.

## Amendment 2026-12-18 — H7 details of rule O

Written before any gold pair is scored with rule O. The H7 amendment leaves these points open. The recipe, the predictions, the thresholds and the denominator are unchanged.

What was seen during development: the pairs the H7 amendment names, the hash groups of the operation classes of `Mathlib.Algebra.Group.Defs`, and whether a hash of all of Mathlib runs to the end. Those groups include classes that are gold pairs, such as `Inv` and `Neg`. No recall was computed.

- **Arguments of the field.** They are the leading binders of the type of the field, read after the definitional rules and without unfolding. Implicit and instance arguments keep their positions. Only explicit ones move, and only they count towards the limit of four.
- **Not a proof.** The kernel gives the sort of the field's type. A class it refuses is not an operation class.
- **Too few arguments.** Every operation class that gets an order has its class, constructor and field eta-expanded to all their arguments, whether or not its order changes. The function given to the constructor is expanded to all the arguments of the field in the same way. Without this, `⟨f⟩` on one side would never meet `⟨fun x n => f n x⟩` on the other.
- **Primitive projections.** One of an operation class is treated as its field. If it has too few arguments, the kernel gives the type of the instance, and the projection is expanded first.
- **Universe parameters.** They are numbered by first use in the types of the parameters in the new order, then in the type of the field. Parameters that first appear in the same level keep the order of the declaration, since Lean sorts the arguments of `max` by name.
- **Own declarations.** The size and dependencies of an operation class's constructor, field and recursor are those of their terms after the definitional rules.
- **Hints.** A hint gives an order to its own class only, and takes the place of rule O there. A number is an old position, counted from 1, listed in the new order. Two different orders for one class are an error.
- **Undoing.** The reordered terms go through the inverse order. Both sides are then eta-reduced and compared with constants by name and binder kinds included. The check covers declarations other than the operation classes, their constructors and their fields.
- **Same statement.** For the restatement count, two statements are equal when a 128-bit hash of them is equal, with constants counted by Lean's 64-bit hash of their names.
- **Review sheet.** At most six members of a class are shown, with the size of the class.

The undo check found an error during development. The first version captured variables bound outside a constructor's function. Hashing ran without complaint, and the undo check failed. It was fixed before this paragraph, and `tests/fixtures/sprint9/Operations.lean` has the case.

## Amendment 2026-12-18 — H8: holes between theories

Written before any translation is computed. Two theories can have the same shape with different constants. When one has a theorem and the other has every piece of it but not the theorem, that is a hole. H8 asks whether holes can be found from the H7 hashes alone, and whether the proof can be carried over, so that the kernel accepts the missing theorem.

A hole is a candidate. A filled hole is a true statement that the library does not have under this form. Neither is new mathematics, and neither says that the library should have it.

### What was seen before this was written

The H7 result in [`generated/sprint9-control.md`](generated/sprint9-control.md) and its tables, the exploratory list of theorems stated twice in [`generated/sprint9-restatements.md`](generated/sprint9-restatements.md), and an unrecorded count of what the remaining H7 misses depend on. The missing-twin candidates of H5, H6 and H7 are a weaker form of this idea: they list declarations without a partner and say nothing about what the partner would be. No translation has been computed, so the thresholds below are guesses.

### Definitions

Terms are those after the definitional rules of the H7 recipe. Pairs of terms are walked after rule O.

- **Reading a pair.** Two theorems in one H7 class have statements that differ only in their constants. Walking both statements together gives a pair of constants at every position. The pair of theorems is *readable* when this is a one-to-one map.
- **Theory pair.** Two different classes `K` and `L` of Mathlib with equal H7 hashes, where at least 5 readable pairs of theorems have `K` on one side only and `L` on the other side only. Each order of `K` and `L` is one theory pair.
- **Dictionary.** For a theory pair, count every pair of constants over its readable pairs of theorems. Keep `c ↦ d` when it is seen at least twice, `d` is the most frequent partner of `c`, and `c` is the most frequent partner of `d`. A tie keeps neither. The gold key is never read.
- **Translation.** Replace each constant of a term by its entry. A constant seen only with itself stays. A constant without an entry stops the translation.
- **Hole.** A non-auxiliary theorem that mentions `K`, whose statement translates with at least one change, where the kernel accepts the translated statement as a proposition, and no theorem of the environment has that statement. Statements are compared as in the restatement count of H7, and once more with their hypotheses sorted as `Mathlib.Tactic.DuplicateDecls` sorts them.
- **Filled hole.** A hole whose translated proof the kernel accepts. A proof may use other filled holes, filled first. A lemma in the proof without an entry is replaced by its own translation if that is a filled hole. Otherwise the hole stays open.

Holes that arise from several theory pairs with one statement count once.

### Gates, before anything is scored

- **Planted hole.** A fixture with two small theories that match, where one lemma of the second is left out. The finder lists that lemma, filled, and nothing else.
- **Planted trap.** A fixture where the second theory lacks an axiom of the first, so that one translated statement does not follow. It may be listed as open. It must not be listed as filled.
- **Kernel.** Every filled hole is added to an environment by the kernel with its axioms listed. None may use an axiom that the source does not use, up to the dictionary. `sorryAx` is refused.
- **Renaming.** The fixtures give the same holes, up to names, when every name is replaced by a random code.

### Main test: hidden twins

The finder never reads the gold key, and no hole has been looked at. The H7 recipe was chosen on these same pairs, so the test is blind for the translation step and not for the hash. Draw 1,000 of the non-reorder gold pairs whose sides are both theorems, uniformly without replacement with seed `0`. Hide the target of each, and every other theorem with the same statement, since Mathlib often states a theorem twice. A hidden theorem is removed from the classes, the dictionary counts and the list of known statements, and no proof may use it. Auxiliary declarations made from it are hidden too. Definitions and classes are not hidden. Run the finder once.

- A hidden target is *found* when a hole has its statement. Prediction: at least **0.50** of the hidden targets.
- Of the targets found, at least **0.80** are filled.

The draw is made from all such pairs, not only those that H7 recovers. The hidden targets that are missed are split by the step that lost them.

### The real run, without a threshold

The finder then runs on the whole library with nothing hidden.

- Holes and filled holes by theory pair. Pairs that the `to_additive` or `to_dual` key links are shown apart from the others. The others are the interesting part.
- For filled holes: how many `exact?` closes within 60 seconds. Those are already in the library in another form.
- A review sheet of 100 filled holes that `exact?` does not close, drawn with seed `0`, with the source theorem, the translated statement and an empty label column. Labels, by the operator only: *worth having*, *there in another form*, *trivial*, *wrong theory*, *unclear*.
- Open holes are counted and listed with a cap of 200. Each says which constant stopped the proof.

### Out of scope

Sending anything to Mathlib. That is the operator's decision, after the sheet is read. Searching for new proofs. Dictionaries written by hand or by a model.

Score once. The definitions and thresholds are not retuned after the tables exist. A miss is written down as the result. No model is called.

## Amendment 2026-12-18 — H8 details of the translation

Written before any twin is hidden. The H8 amendment leaves these points open, and one rule of it cannot work as written. The predictions, the thresholds, the draw and the gates are unchanged.

What was seen during development: the planted fixture, and the holes of `Mathlib.Algebra.Group.Defs` and `Mathlib.Algebra.BigOperators.Group.Finset.Basic` with nothing hidden. `exact?` was tried on the 43 filled holes of the second, and closed 11. The finder also ran once on all of Mathlib with nothing hidden, to learn its time and memory. Its log gave two totals, 1,198 holes and 1,136 proofs, and nothing else of that run was read. No gold pair was looked at and no share was computed.

**The rule that cannot work.** The H8 amendment stops a proof at every constant without an entry. Entries come from statements, so nothing that occurs only in proofs can have one, not even `congrArg`. Read literally, almost no hole could be filled. For constants of a proof, and only there, the following replaces that rule, in this order. The kernel still judges the result. Statements of holes are translated with the dictionary alone, as written.

1. The dictionary entry, if there is one. If a constructor, recursor or field has an entry and its type has none, the type gets the matching one, unless its parts disagree.
2. A constant stays when no constant that the dictionary changes is below it, following the dependencies in the hash table.
3. A constructor, recursor or field goes to the same part of the image of its type, if the H7 hashes agree.
4. A definition or a type goes to one with the same H7 hash whose terms are exactly the translated ones. A type needs a single candidate.
5. An auxiliary definition without a counterpart is unfolded.
6. A lemma goes to the theorem of the library with the translated statement, its hypotheses in the same order. If there is none, its own proof is translated by these rules. This includes lemmas that are not holes themselves, such as auxiliary ones.
7. Anything else stops the proof.

**Other details.**

- **Counting.** A pair of theorems counts once for each pair of constants, however often it occurs in them.
- **Order.** Statements and proofs are translated after rule O, then put back into the library's argument order, and the definitional rules run once more.
- **Same statement.** Hypotheses sorted, binder kinds and universe levels ignored, as `Mathlib.Tactic.DuplicateDecls` does. Two statements that are equal in the sense of H7 are equal in this one, so one comparison is enough. It decides what is a hole and which theorems are hidden along with a target.
- **Kernel limit.** Lean's default of 200,000 heartbeats for each declaration. It counts allocations, not seconds.
- **Hidden theorems.** No proof uses one directly. A proof also does not count when a lemma it uses rests on the hidden target, or on a theorem with its statement, at any depth. Other hidden theorems may be at some depth, since most of the library rests on a few basic lemmas. A hidden theorem is not a source either.
- **Main test.** Only holes with the statement of a hidden theorem are filled. The others are listed as not tried.
- **Axioms.** A translated proof with an axiom that its source does not use stays open.
- **Second check.** A second process gives every recorded proof to the kernel, without the finder.
- **Linked pairs.** A statement counts as linked when a key links any theory pair that gives it.
- **`exact?`.** If more than 1,000 statements are filled, it runs on 1,000 of them, in an order drawn with seed `0`, and the review sheet takes the first 100 it does not close. Unfolded instances would hide matches from it. So it gets a translation of the source statement as written, in the usual notation, when the kernel finds it equal to the hole by definition. In that translation, a definition without a counterpart is taken apart, and no other. Otherwise it gets the hole itself. The file with the translated proofs is never imported, so the search cannot find them.

## Amendment 2026-12-18 — H9: holes that Mathlib later filled

Written before the finder runs on any library other than v4.37.1. Sprint 10 could not say whether a hole is worth filling. This asks the maintainers' own record. The finder runs on an older Mathlib, and the test is whether it lists the twins that Mathlib added afterwards.

**Versions.** Older: Mathlib v4.34.0 of 2026-09-15, the pin of Sprints 1 to 6, with its own Lean. Newer: v4.37.1, the pin of Sprint 7. Nothing is downloaded. An older start would give more twins, and none is built on this machine beyond one of August.

**The finder is that of Sprint 10**, with the H7 recipe. Only export and comparison commands are added to its file. It sees nothing of the newer library, not even its keys.

**Later twins.** An entry of the newer `to_additive` or `to_dual` key is a later twin when all of this holds:

- it has no argument reorder, and both sides are theorems that are not auxiliary;
- the source is such a theorem in the older library, with the same statement in both;
- the older key has no entry for the source, and no older constant has the name of the target;
- no older theorem has the statement of the target;
- every constant in the target's statement exists in the older library, by name. Without this, nobody could have stated it there.

"Same statement" is that of the H8 details. An older statement is read inside the newer library, so both go through the same rules. One with a constant that is gone, or that has another number of universe parameters, cannot be compared.

**Predictions.**

1. The finder lists at least **0.30** of the later twins. A twin is listed when a hole of the older library, filled or open, has its statement.
2. It points at them. Take the older theorems that the finder tried in a theory pair that a key links, except those whose translation is already there for such a pair. Among the ones with a filled hole for such a pair, the share that gained a later twin is at least **5** times the share among the others. Links come from the older keys only.

Both thresholds are guesses. If no theorem in the second group gained a twin, the second prediction is not decided.

**Also reported, with no threshold.** Both counts for `to_additive` and `to_dual` apart. Twins that were listed and filled. The step that lost each twin that was not listed, as in Sprint 10. How many filled holes of the older library state a theorem of the newer one, for linked and other pairs, whether a key records it or not. A filled hole that is still missing is not an error: nobody may have looked.

**Gates, before the finder runs on the older library.**

1. The finder of this sprint reproduces the recorded Sprint 10 holes of v4.37.1 byte for byte.
2. The planted theories of Sprint 10 give the same verdicts on the older Lean.
3. Statements of the older library, written as text and read back into the same library, are all found there.

**What was seen before writing this.** The code was compiled on the older Lean, and the older library was hashed. Its statements were compared with the newer ones: of 303,592 theorems with a name in both, 274,749 have the same statement, 17,702 use a constant that is gone, and 11,141 differ. By the definition above there are 80 later twins, 16 from `to_additive` and 64 from `to_dual`. About 30 of their names were read. The finder has not run on the older library.

**Limits.** 80 twins are few, so a result near a threshold says little. The recipe was chosen on `to_additive` pairs of the newer library, the 16 included. It was never scored on `to_dual` pairs. Three months of additions follow what people worked on, not what is worth having. The others in the second prediction include theorems that can have no twin, such as many about rings, and that makes the ratio easier to reach.

No language model is called. Nothing is proposed to Mathlib.

## Amendment 2026-12-19 — H9 details, before the older run

Written after the gates and before the finder runs on the older library. Predictions, thresholds and definitions are unchanged.

- **The third gate failed once.** 311 statements did not come back the same. The text format lost the difference between `let` and `have`, and dropped annotations. It now keeps both, and every statement comes back. The finder was not touched. The counts in the H9 amendment were made with the faulty format, so the number of later twins may change a little. The definition decides it, not the number written there.
- **Two ways of writing a hole.** The finder records a hole with its instances unfolded, and often a second time as its author would write it. Either one counts as the statement of the hole, since a renamed instance can spoil one and not the other.
- **A filled hole of a pair** in the second prediction is one whose statement is filled in some linked pair, even when another theorem gave it first.

## Amendment 2026-12-19 — H10: holes by Mathlib's own dictionary

Written before any of it is built. Sprint 11 showed that the finder cannot see duals. They keep the constants and swap their arguments, and a dictionary that replaces one constant by another has no room for that. It also showed that learning the dictionary is the weak step: most twins were lost there.

Mathlib already records how its definitions correspond. This sprint takes that dictionary instead of learning one, and asks which theorems lack a twin under it. The question is no longer whether a machine can discover the match. It is whether the finder turns a known match into a full list of missing theorems with proofs.

**Dictionary.** The `to_additive` or `to_dual` key of the library, one run for each. Only entries whose source is not a theorem are read. Theorem entries, the answers, are never read by the finder. An entry may say that arguments trade places. Entries that also reorder the arguments of an argument are left out.

**What is translated.** A constant in an application whose first argument is fixed stays as it is, with its arguments. Fixed means that it contains no bound variable, as in `ℕ`. Mathlib has a similar rule. A constant without an entry stays when nothing below its terms changes, read by the same rule. Any other constant without an entry stops a statement.

**Proofs.** As in the H8 details, with the dictionary in place of a learned one. A lemma goes to the theorem with the translated statement, and otherwise its own proof is translated. The kernel decides.

**Hole, filled, found and "same statement"** keep their H8 meaning, the limits on axioms and hidden theorems included.

**Test 1, hidden twins.** For each key, 1,000 pairs of theorems without argument reorder, drawn and hidden as in H8 with seed `0`.

| key | found, at least | of those, filled, at least |
|---|---:|---:|
| `to_additive` | 0.80 | 0.80 |
| `to_dual` | 0.70 | 0.70 |

**Test 2, later twins.** The 80 later twins of H9, with the older library and its own keys. At least **0.50** are listed. This is not blind: their names and how Sprint 11 lost them are known.

All five thresholds are guesses. H10 holds if every one is met, and each is reported on its own.

**Real run, no threshold.** Holes of v4.37.1 under each key, filled and open. `exact?` on at most 1,000 filled holes of each key, drawn with seed `0`. A review sheet of 100 for each key, with empty labels. A list of filled holes by module.

**Gates, before either test.**

1. With no key given, the finder still writes the recorded Sprint 10 files byte for byte.
2. Planted theories with a hand-written key: a hole that needs a swap is found and filled, a hidden twin is found again, a trap that rests on an axiom stays open, and a theorem about a fixed type is left alone.
3. No theorem entry reaches the finder. Running with all theorem entries removed from the key file gives the same bytes.
4. A second process gives every proof to the kernel again.

**Limits.** With Mathlib's own dictionary a high share is expected, and it says nothing about discovery. Maintainers leave twins out on purpose, so a hole is not a defect. A dual of a self-dual theorem is the theorem itself and is never a hole.

No language model is called. Nothing is proposed to Mathlib.

## Amendment 2026-12-19 — H10 details

Written while building the keyed finder, before it ran on any library.

**Fixed types.** The plan above said a constant stays, with its arguments, when its first argument contains no bound variable. That is wrong in two ways. In `∏ i : ℕ, f i` the first argument is the index type, and the product would stay. In `card (Ioc a b) ≤ n` the arguments hold terms that must change. The rule is now the one of Mathlib, as far as the key allows. A type is fixed when it contains a constant without arguments that has no entry, such as `ℕ`, or ends in `Prop`. A constant stays when it has type arguments and all of them are fixed. Its arguments are translated all the same. Mathlib looks at one chosen argument, and the key file does not say which.

**Terms.** Statements and proofs are translated as they were written, not after the rules of H7. When a statement has a constant without an entry, it gets a second try with its instances unfolded. The literals `1` and `0` are read as `One.one` and `Zero.zero`, as in Sprint 10. The argument order of rule O is not used. Statements are compared after the other H7 rules, as before.

**Constants of a proof.** One without an entry stays when nothing below its terms changes. Otherwise a theorem goes to the theorem with the translated statement, in any order of its variables, and if there is none its proof is translated. A constructor, recursor or field goes to the same part of the image of its type. Any other definition is replaced by its translated value.

**Portions.** Theorems are taken in the order of the library, 2,000 at a time. A proof can use the new lemmas of its own portion only.

**Trying it out.** Test 1 draws its pairs with seed `0`. To find faults, 200 pairs for each key are drawn from the rest with seed `1`, hidden and looked for, as often as needed. The pairs of the real draw are not looked at before the score. Scores on the trial pairs are recorded. The population is shared, so the test is not independent of the trials.

## Amendment 2026-12-19 — H10, after the trials

Written after three runs on the trial pairs and before any scored run. The trials found faults in the rules, and four rules changed. The five thresholds and the scored pairs stay as they were. The result of every trial is in `docs/generated/sprint12-gates.md`.

1. **A constant without an entry.** The plan let it stay only if nothing below its terms changes. That stopped every statement with a functor in it, though a functor is its own dual. Now it stays if its type, translated, is its type again. Mathlib lets every such constant stay. If the type does change, the rules for constants of a proof apply, in statements too, except that only auxiliary definitions may be taken apart there.
2. **Arguments of an argument.** The plan left these entries out. They are used now, one level deep. Entries that go deeper are still left out.
3. **More of the dictionary.** The key files do not say which argument decides whether a constant is translated, which types are never translated (`Set`, `Finset`, `Filter` and `TopologicalSpace` for `to_dual`), or how universe levels move. `lean/KeyExtras.lean` reads these three from the library. It leaves out every theorem. With them, the rule for fixed types is the one of the newer Mathlib for constants with an entry. For the others, all type arguments must be fixed, as before.
4. **Hidden auxiliary definitions.** When the image of an auxiliary definition is hidden, the definition is taken apart.

A statement that needs a new lemma inside it is not listed as a hole.

## Amendment 2026-12-19 — H11: learning the missing entries of the dictionary

Written before any of it is built. In Sprint 12 the finder read Mathlib's dictionary and missed most of the later duals. In 23 cases the statement used one of 15 definitions that had no entry yet, such as `Fork`. All 15 had their dual in the library already, such as `Cofork`. Only the link was missing. This sprint asks whether the finder can work out such links from the entries that are there.

**Learning an entry.** The input is a library and its key. As in H10, theorem entries are never read. For each definition or type without an entry:

1. Its type and its value are translated with the dictionary as it stands, by the H10 rules. For a structure or an inductive type, the types of its constructors take the place of the value.
2. A candidate is another constant of the library with the same type and value as the translation, compared as in H10. The arguments may come in the same order, or with two of them swapped.
3. The kernel must accept that the translated value and the candidate are equal by definition, within the limit of the H8 details. For structures and inductive types, the comparison of constructors decides.
4. With exactly one candidate left, the link becomes an entry in both directions. With more than one, it does not, and the case is recorded as ambiguous.

Constructors, fields and recursors follow their type. The rounds repeat with the larger dictionary until one adds nothing. Names are never compared. A definition whose dual does not exist gets no entry, and none is created for it.

**Test 1, later entries.** The learner runs on Mathlib v4.34.0 with its own `to_dual` key. The answers are the pairs that the v4.37.1 key links and the older one does not. Both sides are different constants that exist in both versions, and neither occurs in the older key. Theorems, auxiliary constants and projections do not count. There are 495 such pairs.

- **Recall:** at least **0.50** of them are learned.
- **Precision:** of the learned pairs with a side that the newer key links, at least **0.90** are linked the same way there.

A pair counts as right when both constants and the order of arguments agree. Learned pairs on which the newer key says nothing are counted and listed, and judged neither way.

**Test 2, holes through learned entries.** On v4.37.1 with the `to_dual` key. Modules are drawn with seed `0` until a fifth of the linked definition pairs lie in them, and the entries of those pairs are removed. Then up to 1,000 pairs of theorems are drawn and hidden as in H8. Their source statement must use a removed definition, and they must not be among the scored or trial pairs of H10. The learner completes the key, and the finder of Sprint 12 runs with the result.

- At least **0.50** of the hidden twins are found.

The same run without the learner is reported beside it.

All three thresholds are guesses. H11 holds if every one is met, and each is reported on its own.

**Also reported, with no threshold.**

- The 80 later twins of H9, with the learned entries. They have been scored twice, and the reasons for each loss are known, so a third score is no evidence for H11.
- For test 1: the number of rounds, how many pairs need a swap and how many of those are learned, and the step that lost each pair that was not.
- In test 2, the share of found twins that are filled.

**Real run, no threshold.** The learner on v4.37.1, once for each key. It gives two lists: links that Mathlib does not record, and holes that Sprint 12 did not list because an entry was missing. `exact?` on at most 1,000 of the new filled holes of each key, drawn with seed `0`. A review sheet of 100 links and 100 holes for each key, with empty labels.

**Gates, before either test.**

1. With learning off, the finder writes the recorded Sprint 12 files again, byte for byte.
2. Planted definitions: one with a dual is linked, one that depends on it is linked in the next round, one that needs a swap is linked with it, one with two equal candidates is ambiguous, and one without a dual gets nothing.
3. Removing all theorem entries from the key changes no byte of the learned entries. The older run has no access to files of the newer library.
4. A second process gives every filled proof to the kernel again.

**Trying it out.** Only on v4.34.0 and its own key. The entries of a fifth of its linked definition pairs are removed, module by module, with seeds from `1`, and learned back. Whole modules, because that is how Mathlib adds them. Every trial is recorded. The rules are frozen in a further amendment before test 1.

**What was seen before writing this.** The keys of both versions were compared by program, and only counts were printed. For `to_dual` there are 495 pairs, 30 of them with swapped arguments. Of the 990 sides, 970 have an H7 hash that no other definition shares. Only 81 rest on nothing that still lacks an entry, so most need several rounds. For `to_additive` the same count gives one entry, which is why test 1 uses `to_dual` alone. The 15 definitions without an entry that stopped the later twins in Sprint 12 are known by name. All of them belong to the 495, so test 1 is not fully blind.

**Limits.** Duals that Mathlib states in another form, equal only by a theorem, are out of reach. Test 2 shares its population with the trials, since most entries of the older key are in the newer one. Mathlib may leave a link out on purpose, so a learned link is a suggestion and not a defect.

**Out of scope.** Creating the dual of a definition that has none. That would change what counts as a statement of the library.

No language model is called. Nothing is proposed to Mathlib.

## Amendment 2026-12-19 — H11 details, frozen before test 1

Written after the trials and before either test. The learner is `--learn` in `lean/Holes.lean`. Both tests run with the code committed with this text. Predictions and populations stay as they were.

**Rules that differ from the first text.** Each came from a trial.

1. *Order of work.* Constants are taken in layers, each after everything it is built on, so a new link serves the layers above it at once. A round is one pass over all layers. The count of rounds therefore says little.
2. *Moved arguments.* Besides two swapped arguments, a candidate may have its variables in any other order, if matching the two types gives that order.
3. *Propositions.* A definition that gives a proposition also matches when the two statements are the same up to the order of their variables and hypotheses. The same holds for a proposition that is a field of a structure. This is not equality by definition. The kernel checks a proof of both directions.
4. *Several candidates.* If more than one is equal, and just one is written like the translation, that one is taken. Otherwise the case stays ambiguous.
5. *Second names.* A definition that is only another definition under a new name, as a deprecated one, is neither linked nor a candidate.

**Details the first text left open.**

- A definition whose type and value are their own translations stays as it is. So does one that the kernel finds equal to its translation, and one whose type speaks only of fixed types, such as `LT ℕ`.
- A definition whose type stays and whose value does not keeps its place in types. Values use its translation.
- A theorem inside a definition is replaced by an assumption with the translated statement. A definition needs the statement and not the proof. Such assumptions are never written out, and every filled proof is checked without them.
- A translated definition without a link is used by name in the definitions above it. An auxiliary one is never linked.
- Candidates are looked up by their type, after the H7 recipe, with every proof in it ignored. At most 50 go to the kernel. If there are more, those that share the most constants with the translation come first, and names decide only between equals.
- The limit of the kernel is a tenth of that of H8.
- Two definitions that ask for one target are both ambiguous. A link must hold from both sides when both were tried.
- A definition may be linked to itself with arguments that move. Such links go into the key. They are no pairs, so test 1 does not count them.
- At most ten rounds.

**The trials.** All finished ones are in `docs/generated/sprint13-gates.md`, with the version of the rules each one used. Two more were stopped because they took too long, and gave no score. Seed `5` is the only trial that no rule was made from. It also ran in a stricter form, where definitions of the drawn modules that are linked to themselves lose their entries as well. That is closer to test 1, since the older key lacks such entries too. The normal form reached the first threshold of H11 by a hair, and the strict form did not. So test 1 may well miss.

**A limit the trials showed.** Two classes of the same shape, such as `Max` and `Min`, are equal to each other and to themselves. Nothing in their definition says that one is the dual of the other. When such a pair has no entry, the learner takes each for its own dual, and everything built on it is lost.

**Scoring.** A few entries of Mathlib also move the arguments of an argument. The learner cannot give such an entry, so a learned link never counts as right against one. The scorer ignored that part until it was corrected before test 1. No recorded trial changes by it.

**The 80 later twins of H9.** The learner reads the `to_dual` key only. The twins of `to_additive` are reported as Sprint 12 left them.

**Gate 3.** In runs on the older library an empty folder now covers the caches of the repository, which hold the files of the newer one. Trials before this change could have read them. The program does not.

## Amendment 2026-12-19 — H12: does Mathlib's own `to_dual` take the links, and are they useful?

Written before the scored code exists. Sprint 13 proposed 573 `to_dual` links that Mathlib does not record, and a later filter called 355 of them clean. Only consilean and the kernel have judged them. H12 asks the tool that would use them.

### What was seen before this was written

- All of Sprint 13, with both lists. The author read 20 clean pairs and Claude read the names of all 355.
- The clean list was sent to the author of `to_dual` on 2026-12-19. Nothing has come back.
- In the recorded Sprint 13 run the finder reaches 603 pairs of theorems with all 573 links that it did not reach before. 8 of them Mathlib already links. How many remain with clean links alone was not looked at.
- A text scan of Mathlib master `5318d0d`, reported by another agent and not repeated here: 310 of the 355 clean pairs sit in files without `to_dual`, 38 in files that use it elsewhere, 2 may be tagged already, 5 are outside Mathlib.
- A trial on development links, in a separate file that imports Mathlib `v4.37.1`. `to_dual existing` took all eight that were tried. `to_dual` on `Prefunctor.costar_apply` failed before the links and worked after them. On `CategoryTheory.Endofunctor.Algebra.Hom.ext` it failed both times. A planted link with other types was refused. A planted link with equal types and another value was accepted.
- So acceptance compares types and never values. It is a weak test, and is never reported here as "correct".

### Common rules

- *Development links.* The four clean links in `Mathlib.Combinatorics.Quiver.Covering` and the six in `Mathlib.CategoryTheory.Endofunctor.Algebra`. They are in no population and are not given to any run.
- *How links are applied.* A separate file imports all of Mathlib and runs the real attribute: `attribute [to_dual existing (reorder := …) Target] Source`. The order of arguments is the learned one. Without a learned order Mathlib guesses.
- *Order of work.* By the later of the two names: position of its module among the imports, then line, then name.
- *Support.* Some clean links rest on a definition that the learner linked to itself with two arguments exchanged. There are six. They are applied first as `to_dual self (reorder := …)`, counted in no score, and reported.
- *Limits.* Each item is a command of its own, with Lean's default limit of 200,000 heartbeats. An item that fails leaves nothing behind.

### Test A: acceptance

Population: clean `to_dual` links with both names inside Mathlib, without the development links. A link is *accepted* if, after its turn, Mathlib's dictionary sends the source to the target with the learned order of arguments. It does not matter whether the command made the entry or an earlier structure did.

Prediction: at least `0.80`. This is a guess. The trial on development links would suggest more, but these are simple ones.

### Test B: use

The finder of Sprint 12 runs again with Mathlib's key, the clean links without the development links, and the six supporting entries. Population: pairs of two different theorems inside Mathlib, where this run says `known`, the Sprint 12 run did not, and Mathlib's key has an entry for neither theorem. If both directions are there, the first name in alphabetical order is the source.

All links of test A are applied first. Then every theorem of the population, and every theorem that this run calls a `hole` and the Sprint 12 run did not, is taken in the order of work. `to_dual` makes its dual under a fresh name.

- A pair is *regenerated* if `to_dual` succeeds and the new statement and the second theorem give each other: each follows by applying the other to its own variables and hypotheses, with nothing unfolded but reducible definitions and instances.
- After its turn a pair is linked with `to_dual existing` if Mathlib accepts it, as an author would, so that later proofs can use it. A generated dual of a hole stays too.

Prediction: at least `0.50` of the pairs are regenerated. This is a guess.

Proofs are the risk. `to_dual` translates the proof, and fails if it uses a theorem or an auxiliary definition whose dual has no entry.

### Controls, without a threshold

- *Doubtful links.* The 218 doubtful ones, inside Mathlib, applied after the clean ones and their own supporting entries. Test A as above. For test B the population is what the recorded Sprint 13 run reaches with all links, and neither the new run nor Sprint 12 does.
- *No links.* Test B on the same population with no learned link and no support.
- *Definitions alone.* Test B where each theorem starts from the links of test A only, and no earlier theorem helps.
- *Random links.* Pairs of definitions without an entry, neither in the 573, where Mathlib's translation of the first type is the second type, up to the names of universe levels. The kernel's definitional equality must not find the translated first value equal to the second within the limit. Seed `0`, no name used twice, as many as there are up to 340. Their types match by choice, so most should be accepted. The number shows how little acceptance proves, and is not a fair opponent for test A.

### Also reported, without a threshold

Refusals by reason. Links where Mathlib finds another order. Holes whose dual `to_dual` generates: these are statements the library lacks, found by this route. Nothing says that anybody wants them.

### Gates, before either test

1. Planted cases: a good link is accepted, a theorem about it is regenerated, a link with other types is refused, a link with another value is accepted, a twin that says something else is not counted as regenerated, and a failing item does not stop or change the next one.
2. Two runs on the planted cases and the development links give the same output.
3. A second process gives every generated declaration of the planted cases to the kernel again and compares its axioms with those of the source. The same check runs after the score on all generated declarations. If it fails there, test B is void.

The scored code runs on nothing else before both gates and code are committed. Each test is scored once.

### Not in this sprint

The other agent's plan also asked for a patch to Mathlib. It is left out. The author of `to_dual` may say that some links are left out on purpose, and the patch would then be wasted.

## Amendment 2026-12-19 — H13: a forecast for March 2027

Written before either test of H12 was scored. It is not scored in Sprint 14.

Files, as committed in `68fb95c`:

- `docs/generated/sprint13-clean-dual.md`, SHA-256 `096c65b547999dc4dc5fdc99844775a643730b944dfc05115079e68953a5ab5e`
- `docs/generated/sprint13-doubtful-dual.md`, SHA-256 `a72d291bd5c385118cd8fa03ac604f5a40e70846638c0ab46fbc3519e6456d04`

Take the first stable Mathlib release dated 2027-03-01 or later, and export its `to_dual` key with `lean/ToDualKey.lean`. Of each list, keep the pairs with both names inside Mathlib `v4.37.1` and both names still in that release. A pair is *recorded* if the key links the two names, with any order of arguments.

Prediction: the share of recorded pairs is larger for the clean list than for the doubtful one. If fewer than 20 pairs are recorded in both lists together, the test says nothing.

**This is not a blind test.** The clean list was sent to the author of `to_dual` on 2026-12-19, and it is public. It was also described to two other people who work on dualities. Mathlib may record clean links because of that. So:

- Links added by a change that names this project or its lists are counted apart, and the prediction is judged without them.
- The doubtful list is public too, and was not recommended to anybody. Influence that nobody mentions would favour the prediction. A result in its favour is therefore weak evidence, and a result against it is strong.

## Amendment 2026-12-20 — H14: do theorems separate good links from random ones?

Written before the scored code exists. Sprint 14 showed that accepting a link says nothing, because Mathlib compares types only. A theorem asks more: its proof has to survive the exchange. H14 turns that into a rule.

### What was seen before this was written

- All of Sprint 14. On 2026-12-20 a first count over its recorded runs, with a simpler rule, was made and shown to the author. Of the 355 clean pairs 155 occur in at least one regenerated theorem pair, 73 in three or more, 9 only in failures, 191 in none. Of the 218 doubtful pairs: 88, 52, 13, 117. The twelve pairs with the most regenerated theorems were seen for each list.
- The known bad pair `Algebra.HasGoingDown` / `Algebra.HasGoingUp` has one regenerated pair and one failure. So the thresholds below are not blind for the clean and the doubtful list. They are for the random links.
- No wrong partner is known from the September library: the 16 links that Mathlib contradicts have the right partner and another order of arguments. So there is no list of wrong links to test on, and random links take that place.

### The rule

- A theorem pair *mentions* a link if the statement of either theorem contains a name of the link, or a projection or constructor made from one.
- It *counts for* the link if `to_dual` regenerated it in the sense of H12, and did not regenerate it without any learned link. It *counts against* the link if `to_dual` did not regenerate it.
- A link is *supported* if at least three theorem pairs count for it, and more count for it than against it.

A failure is weak evidence, since another missing link can cause it. That is why the rule does not ask for no failures.

### Test

The random links of Sprint 14 that Mathlib accepted and whose values the kernel did not find equal (258, seed `0`) are used as if they had been learned. The finder runs with Mathlib's key and these links, and `to_dual` is tried on the theorem pairs it reaches that it did not reach with the key alone, as in test B of H12.

Prediction: at most `0.05` of the random links are supported.

Reported without a threshold: how many random links are mentioned by any theorem pair at all. If that is few, the rule rejects them for lack of theorems, which is weaker than rejecting them for failures. The supported share of the clean and the doubtful list, counted again with this rule.

## Amendment 2026-12-20 — H15: do the links work inside Mathlib's own files?

Written before the scored code exists. Until now every link was applied in a separate file that imports all of Mathlib. Here Mathlib's source is changed and built.

### What was seen before this was written

- Everything under H14.
- A copy of the pinned Mathlib builds offline. A comment was added to three files and they were built again, in one to four seconds each.
- Counts of the populations below, by place and number of dependent files, and no outcome of any change to the source.

### The change

A *private copy* of the pinned Mathlib is changed. Nothing of it is published or sent.

- *Tag.* `attribute [to_dual existing (reorder := …) Target] Source`, with the learned order, on a line of its own after the declaration of the later of the two names. If the file does not import `to_dual`, the import is added. The supporting `to_dual self` entries of Sprint 14 are placed the same way and not counted.
- *Replacement.* For a theorem pair, the later theorem is deleted from the source. In its place stands `attribute [to_dual Second] First`, and after it the attributes that the deleted theorem had. A prefix such as `open … in` stays.
- Every other theorem pair that Sprint 14 linked gets a `to_dual existing` after the later theorem, so that proofs can use it. These are not counted.

### Populations

A name is *in reach* if fewer than 1,000 files of Mathlib import its file, directly or not. The limit keeps the build to about 2,500 files.

- *Tags*: clean links inside Mathlib, without the development links of H12, where the later name is in reach and its file is, or imports, the file of the other. 229 by the first count.
- *Replacements*: theorem pairs that Sprint 14 regenerated with the clean links, both written by hand in the sense of `explore14.py`, both in one file, in reach. 148 by the first count. A pair is left out if a name of it is private or is in an earlier pair, or if the source at the recorded place is not a plain theorem. The number left out is reported.
- Pairs in two files are left out, because a file of Mathlib does not see the proofs of the files it imports.

### Survival

All tags go in first and `lake build Mathlib` runs. Then all replacements go in and it runs again. While a build fails, each file with errors is treated by the first rule that applies, and the build runs again:

1. An error on the lines of a change: those changes are taken back.
2. The declaration with the error uses, in the original library, the second theorem of a replacement: those replacements are taken back.
3. It uses a name of any change: those changes are taken back.
4. All replacements in that file, then all in the files it imports, then all tags there, are taken back.

A replacement that is taken back becomes a `to_dual existing`. A change *survives* if it is in the source when the whole of Mathlib builds. Rule 4 can take back changes that are not at fault, so the count is a lower bound.

- Test C. Prediction: at least `0.90` of the tags survive. By Sprint 14 this is nearly certain, and it says little about whether a link is right.
- Test D. Prediction: at least `0.60` of the replacements survive. This is a guess. The risks are: the generated theorem takes its arguments in another order or another form than the one written by hand, and later proofs depend on that; and inside Mathlib a file sees less of other files than the separate file of Sprint 14 did.

### After the last build

A separate process compares the changed library with the pinned one. Both tests are void if a theorem or definition of the pinned library is missing from the changed one, if a replaced theorem uses `sorryAx` or an axiom other than Lean's three usual ones, or if the build is not complete. An axiom that the theorem written by hand does not use is reported and voids nothing. Also reported: how many replaced theorems have exactly the type they had, and the lines of source saved.

### Second run, without a threshold

The doubtful links and the theorem pairs that Sprint 14 regenerated only with them, in a second copy that starts from the surviving changes of the first run. Survival is reported apart for links that are supported by the rule of H14 and for the others.

### Gates, before any of this is scored

1. Planted files in a copy of Mathlib: a good tag and a good replacement survive, a tag with other types is taken back by rule 1, a replacement whose second theorem is used with another order of arguments in a later file is taken back by rule 2, and everything else stays.
2. The same steps on the development links of H12.
3. The comparison finds a planted loss.

The tests are scored once. The code may be changed on the planted files and the development links until the gates pass, and not afterwards. If the program stops because of a fault in itself and not in a change, the fault is fixed, written down, and the run starts again from a fresh copy.

### Also in this sprint, without a threshold

A list, by area, of the statements that Mathlib lacks and `to_dual` makes from theorems written by hand. Each is compared with all theorems of Mathlib that mention the same constants. Nothing says that anybody wants them.

## Amendment 2026-12-20 — H16: do all clean links work in the whole of Mathlib?

Written after the first run of H15 was scored, and before any code or measurement for this one.

### What was seen before this was written

- The result of the first run of H15. Test C missed: 192 of the 229 tags survived. Test D held: 139 of 145 replacements survived. Nothing was lost, and no generated theorem uses an unusual axiom.
- Why most tags failed. 37 tags were taken back by rule 1. The errors of at least 35 of them need the link between `CategoryTheory.CreatesColimit` and `CategoryTheory.CreatesLimit`, or links built on it. That link is clean, but its file has more than 1,000 dependents, so H15 left it out. The limit of H15 was a cost limit, and here it removed a link that others need.
- The second run of H15 had started and nothing of its outcome was seen.

### The change

The same as H15, without the limit on dependent files. One copy of Mathlib starts from the last state of the first run of H15. The tags and replacements that H15 left out for lack of reach go in, together with the 37 tags that H15 took back. Everything goes in at once and is built in one stage, since a full build of Mathlib takes hours. The rules for blame, the comparison afterwards and the conditions that void a test are those of H15.

- *Added tags*: clean links of H15 that the first run left out only because of reach, and those it took back. 137 by the first count.
- *Added replacements*: theorem pairs of H15 that were left out only because of reach. About 100 by the first count.

### Predictions

- Test E. At least `0.90` of the added tags survive.
- Test F. At least `0.60` of the added replacements survive.
- Reported without a threshold: how many of the 37 tags taken back by H15 survive now, how many changes of the first run are taken back because of the new ones, and how many declarations of Mathlib not changed by anybody fail.

If the whole of Mathlib does not build after 8 hours of wall clock, the run stops, nothing is scored, and the state reached is reported.

## Amendment 2026-12-21 — H14, if its run does not end

Written while the run of H14 was still going, before any outcome of it was seen.

After seven hours the run of H14 was still translating theorems about Weierstrass curves and formal groups, through random links such as `WeierstrassCurve.Affine.addY` with `negAddY`. A second process timed every other item of the same list: none took more than nine seconds. Four pairs about formal groups take long too.

So a bound is computed beside the preregistered run, which keeps going. The bound runs the same steps without the theorem pairs whose names begin with `WeierstrassCurve.` or `FormalGroup.`, 10 of 283 pairs. Those pairs are then counted twice. For the high bound, each counts for every link it mentions. For the low bound, each counts against them. The supported share of the random links lies between the two.

- H14 held if the high bound is at most `0.05`.
- H14 missed if the low bound is above `0.05`.
- Otherwise it is undecided until the preregistered run ends. If that run ends, its result replaces the bound.

## Amendment 2026-12-25 — H17: can a score pick out the theorems Mathlib later added?

Written before any code or run of this sprint. The plan, with its question and reasons, is [`sprint-16.md`](sprint-16.md). Where the two differ, this amendment decides.

**Versions.** Those of H9: Mathlib v4.34.0 and v4.37.1. Nothing is downloaded. No language model is used at any step.

**Later theorems.** A theorem of v4.37.1 in a `Mathlib` module, not auxiliary and not private, whose name no constant of v4.34.0 has, whose statement no theorem of v4.34.0 has, and whose statement uses only constants that v4.34.0 has by name. "Same statement" is that of the H8 details. A later theorem is in the development half when the first hexadecimal digit of the SHA-256 of its name is even, and in the test half otherwise.

**Seeds.** A seed is made by one use of one rule on two theorems A and B: B discharges a hypothesis of A, or B, an equation or an equivalence, rewrites the conclusion of A. At level 1 both come from v4.34.0. At levels 2 and 3 one is a seed of the level below. Parents are drawn at random with seed `0`, half of the draws from two different top-level folders of Mathlib. A seed is dropped when a theorem of v4.34.0 has its statement, or `simp` or a single theorem of v4.34.0 proves it. Generation stops at one million seeds or after 8 hours.

**Hits.** A seed is a hit when it proves a later theorem in one step, with nothing left to show, and no theorem of v4.34.0 does.

**Scores**, from v4.34.0 only: *surprise*, the effort of bounded automation divided by the length of the statement; *use*, the number of proofs that use both parents; *bridge*, the distance between the parents in the dependency graph. Their exact form, their limits and how they are combined are settled on the development half, written down as a further amendment, and not changed after that.

**Gates, in this order.** A gate that fails ends the sprint, and that is written down.

1. *Reach.* At least **100** later theorems are within reach, as defined below.
2. *Planted seeds.* Given the right parents, the generator rebuilds at least `0.90` of 200 hidden theorems of one step.
3. *Kernel.* A second process gives every scored seed to the kernel again. None is refused and none uses an axiom that its parents do not.
4. *Enough hits.* Each half has at least **30** hits. A program reports only the count for the test half. With fewer, H17 is undecided, not missed.

**Predictions.** All hits of the test half are ranked together with 3,000 random seeds that are not hits, by a program that is not told which are which. H17 holds if both are true.

1. At least **0.50** of the hits score higher than nine tenths of the others. Chance gives 0.10.
2. That share is at least **1.5** times the same share for the better of two dull scores: the shortest statement, and the most common constants.

The thresholds are guesses. The test half is scored once.

### Reach

A later theorem is *within reach* when its proof in v4.37.1 uses at least one and at most four theorems of v4.34.0, and nothing newer. Three levels combine four theorems.

- The constants are those that occur in the proof term. An auxiliary constant that is newer, such as `foo._proof_1`, is replaced by the constants of its own type and value.
- An auxiliary theorem of v4.34.0, such as `foo._simp_1`, counts as the declaration it was made from, and not at all when that is not a theorem.
- Theorems in the `Init` modules of Lean itself do not count. They are mostly the glue that `rw` and `simp` leave behind.
- "Newer" means that no constant of v4.34.0 has the name.

Reported without a threshold: the count when `Init` theorems do count; the later theorems with no counted theorem at all, which follow by unfolding and which the rule for seeds does not make; the distribution of the number of theorems; and the count when newer theorems are replaced by their own proofs too.

This is a rough ceiling and not a promise. Mathlib's proof need not be the shortest. A seed must also meet the exact statement, and the right parents must be drawn. Steps by definition, by instances and by computation are not seen.

**What was seen before writing this.** The number of later theorems, 5,254, their counts by top-level folder, and 25 names drawn at random. A count of premises was tried on the recorded hash table, which holds only the constants of statements, so it says nothing about proofs. No proof was looked at.

**Limits.** Three months of additions show what people worked on, not what is worth having. A hit is a statement that somebody wanted, not a deep one. Nothing is proposed to Mathlib.

## Amendment 2026-12-25 — H17 details: seeds, one step, planted seeds

Written after gate 1 passed and before gates 2 to 4. The code is in `lean/Seeds.lean` and the drivers `lean/Seeds*.lean`.

**What was seen.** Gate 1, with its 12 examples from the development half. A trial of the generator on every thirtieth theorem, about 10,000 of them, for speed and for errors. A few of its seeds were read. No seed was compared with a later theorem, and no planted theorem was tried.

**Library.** The theorems of v4.34.0 that are neither auxiliary nor private: 304,332. Parents come from the `Mathlib` modules and are not deprecated. Partners, and the theorems of the one-step test, come from all of them.

**A draw.** A is drawn first, then the rule, each with equal chance. For rule 1 a hypothesis of A is drawn, for rule 2 a part of its conclusion, with up to four tries. The partner B is drawn among the theorems that a discrimination tree finds to fit, again with up to four tries. Two theorems drawn blindly would almost never fit. "Crossed" draws, half of them, only accept a B from another top-level folder. B is not among the parents of A.

- *Rule 1.* The hypothesis of A is unified with the conclusion of B. The types and instances of one of the two are fixed, and those of the other may be filled in. Both ways are tried.
- *Rule 2.* The tactic `rw` with B, from left to right or from right to left, applied to the conclusion of A with its variables fixed.
- Instances are looked for. One that is not found stays as an assumption when it is about a variable, and otherwise the draw fails. A hypothesis that occurs twice is kept once.
- At levels 2 and 3, A is a seed of the level below and B is a library theorem. For one shard there are 600 draws at level 1, 200 at level 2 and 100 at level 3.
- A statement of more than 1,500 nodes is dropped, and so is one seen before in its shard.

**One step.** A theorem proves a statement in one step when its conclusion unifies with that of the statement, unfolding only reducible definitions and instances, when every instance is found, and when every other hypothesis is one of those the statement has. This one test serves for dropped seeds, for hits and for planted seeds. Each try has a limit of heartbeats, and one that runs out counts as no. So a few dropped seeds or hits can be lost.

**Planted seeds.** The 200 hidden theorems are 100 for each rule, drawn at random with seed `0` among the theorems of Mathlib whose proof has the shape of one step: `A … (B …) …` for rule 1, and `Iff.mp (B …) (A …)` or the same with `Iff.mpr` for rule 2, where every other proof in it is a hypothesis or an instance. One counts as rebuilt when some seed made from A and B proves it in one step. The gate needs 180 of 200.

**One change to gate 3.** It said that no seed may use an axiom that its parents do not. Rewriting with an equivalence needs `propext`, so rule 2 would break that by design. Now no seed may use an axiom other than Lean's three usual ones, `propext`, `Classical.choice` and `Quot.sound`.

## Amendment 2026-12-26 — H18: can a score tell hits from random seeds?

Written after Sprint 16 ended at its second gate and before any code or run of this sprint. The plan, with its reasons, is [`sprint-17.md`](sprint-17.md). Where the two differ, this amendment decides. What is not said here is as in the two H17 amendments. No language model is used at any step.

**Why a new hypothesis.** H17 looked for hits among a million random seeds. A rough count, made after Sprint 16 ended, gives between one and nine hits in each half, and 30 are needed. H18 asks the same of the score, but builds the hits from the parents that a later proof names.

**Generator.** The 200 hidden theorems of Sprint 16 have been seen and are material for development. Three changes are tried on them, one at a time: rewriting may give values to the variables of A; the one-step test may unfold ordinary definitions within its limit of heartbeats; theorems of general logic are no parents and are not planted, by a fixed list of modules. A change that recovers nothing is left out. The generator, the list and the limits are then written down as a further amendment and not changed. When it rebuilds less than `0.90` of the old hidden theorems that are left, the sprint ends there, and no fresh ones are drawn.

**Hits.** A later theorem is tried when its proof uses exactly two (level 1) or exactly three (level 2) theorems of v4.34.0 and nothing newer, counted as for reach. The generator applies its rules to those theorems in every order, at level 2 with the seed of level 1 as A. A seed is a hit when it proves the later theorem in one step and the filters keep it: no theorem of v4.34.0 has its statement or proves it in one step, and `simp` does not prove it. The later theorem must not be proved by a theorem of v4.34.0 in one step either. When several seeds qualify, one is chosen at random with seed `0`. Each later theorem gives at most one hit.

**Others.** For each half, 3,000 seeds that the generator draws at random, in the same proportions of level and rule as the hits of that half. A seed that proves a later theorem in one step is replaced. A seed is used in one half only.

**Scores.** Surprise, use and bridge, combined on the development half. Exact forms, limits and weights are written down as a further amendment before the test half is scored. The dull scores are three: the shortest statement, the most common constants, and the most used parents, which is the number of proofs of v4.34.0 that use each parent, averaged on a logarithmic scale.

**Gates, in this order.** A gate that fails ends the sprint, and that is written down.

1. *Planted seeds.* The generator rebuilds at least **180** of 200 fresh hidden theorems, 100 for each rule, drawn with seed `1`, none of them among the old ones. They are tried once.
2. *Enough hits.* At least **30** in each half. For the test half a program reports only the count. With fewer, H18 is undecided.
3. *Kernel.* A second process gives every scored seed to the kernel again. None is refused and none uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

**Predictions.** The hits of the test half are ranked together with its 3,000 others by a program that is not told which are which. H18 holds if both are true.

1. At least **0.50** of the hits score higher than nine tenths of the others. Chance gives 0.10.
2. That share is at least **1.5** times the same share for the best of the three dull scores.

The test half is scored once.

**Reported without a threshold.** Each score alone; the shares for each level and rule; and the number of hits to expect from a million random draws, which is the sum over the development hits of the probability that one draw makes them.

**What was seen before writing this.** Everything in the report of Sprint 16, with its 200 hidden theorems and 12 later theorems of the development half with their premises. No seed has been compared with a later theorem.

**Limits.** The parents of a hit come from a proof that a person wrote. A seed from other parents that proves the same theorem is not found. A good result says that the score recognises combinations that people make, and not that it finds all useful ones.

## Amendment 2026-12-26 — H19: the score alone, with fixed formulas

Written after Sprint 17 ended before its first gate, and before any code or run of this sprint. The plan is [`sprint-18.md`](sprint-18.md). Where the two differ, this amendment decides. What is not said here is as in the amendments of H17 and H18. No language model is used at any step.

**Why a new hypothesis.** H18 asked the generator to rebuild 0.90 of hidden theorems, and it rebuilt 0.73. That gate is dropped here. It is dropped after it failed, which is why this is a new hypothesis and not a change of H18. No seed has been compared with a later theorem, so no result about the score could have prompted it.

**Generator.** The rules of Sprint 17 with both changes, as in `lean/Seeds.lean` at commit `3ad227c`. The code that draws at random gets them too. For rule 2 it draws a part of the conclusion of A, then B among the theorems with a side that unifies with that part, and rewrites every copy of the part. Theorems of general logic are neither A nor B.

**Hits.** As for H18: the later theorem's proof uses exactly two (level 1) or three (level 2) theorems of v4.34.0 and nothing newer; these are combined in every order; the seed proves the later theorem in one step; no theorem of v4.34.0 proves the seed or the later theorem in one step; `simp` does not prove the seed; it has at most 1,500 nodes. Also, *random drawing can make it*: A is a theorem of a `Mathlib` module that is not deprecated, and at each step B is among the partners that the index offers. When several seeds qualify, one is chosen at random with seed `0`.

**Others.** As for H18, in the proportions of level and rule of the hits of the same half. For level 2 the rule is that of the last step. They come from one pool of random draws with seed `0`, and are given to the two halves at random with seed `0`.

**Scores.** The code is `consilean/anonhash/seedscore.py`. The last parent is the B of the last step.

- *Surprise*: log(1 + effort) − log(size). The effort is the thousands of heartbeats that `simp_all`, `aesop` and `grind` spend, in this order, until one proves the seed. Each may spend 10,000. The size is the number of nodes of the statement.
- *Use*: log(1 + n), where n is the number of proofs of v4.34.0 that use both the last parent and an earlier one, averaged over the earlier ones.
- *Bridge*: the distance between the constants in the statements of the last parent and of an earlier one, averaged in the same way. It is one minus the weight of the shared constants over the weight of all, and a constant weighs −log of the share of statements that have it.
- *The score* is a logistic regression on the three, standardised, with ridge 1, where hits and others weigh the same in total. It is fitted on the development half. The weights are committed before the test half is scored. A sign may come out either way.
- *Dull scores*: minus the size; minus the average weight of the constants of the seed; and the average over the parents of log(1 + the number of proofs that use it).

**Gates, in this order.** A gate that fails ends the sprint, and that is written down.

1. *Enough hits.* At least **30** in each half. For the test half a program reports only the count. With fewer, H19 is undecided.
2. *Kernel.* As for H18.

**Predictions.** As for H18. The hits of the test half are ranked together with its 3,000 others.

1. At least **0.50** of the hits score higher than nine tenths of the others. Chance gives 0.10.
2. That share is at least **1.5** times the same share for the best of the three dull scores.

The test half is scored once.

**Reported without a threshold.** Each score alone; the shares for each level and rule; how many hits have parents that some proof of v4.34.0 already uses together; and the hits to expect from a million random draws, from the development half.

**Limits.** Those of H18. Also, the generator takes half of its partners from another top-level folder on purpose, and people do not. A score that prefers close parents gains from that.

## Amendment 2026-12-26 — H20: H19 with a rule for refused seeds

Written after Sprint 18 ended at its second gate, and before any code or run of this sprint. The plan is [`sprint-19.md`](sprint-19.md). Where the two differ, this amendment decides. No language model is used at any step.

**What is the same.** Everything in the amendment of H19 that is not named below: the later theorems, the halves, the generator, the hits, the formulas and limits of the scores, the fit, the dull scores, both predictions with their thresholds, what is reported without a threshold, and the limits. The hits and the pool of random seeds are the files that Sprint 18 made. Nothing is drawn again.

**What changes: a seed that the kernel refuses is not a seed.** The kernel checks every hit and every seed of the pool, 17,454 of them, in a process that did not make them, and not only the ones to be scored. A seed is refused if the kernel does not accept its proof, or if the proof needs an axiom other than `propext`, `Classical.choice` and `Quot.sound`. A refused seed is skipped when the others are drawn, and the next one of the same level and rule takes its place. The order is the one of Sprint 18, with seed `0`. A refused hit is dropped.

**What is known now.** Gate 1 of H19 passed, with 50 and 41 hits. The kernel accepted all 91. It refused 2 of the 6,000 others, both random seeds. The hits of the development half have been read by name, the test half only as a count. The effort, the proofs and the constants that the scores read were computed for the 6,091 seeds of Sprint 18 and kept in files. No score was computed from them, no average was taken, and hits were not compared with others in any of them. So this rule is made with knowledge of the kernel's answers and without knowledge of any score.

**Effort.** The measurements of Sprint 18 are kept. Seeds that were not measured then are measured now, with the same program and the same limit.

**Gates, in this order.** A gate that fails ends the sprint, and that is written down.

1. *Kernel.* At most **1 in 100** of the pool is refused. With more, the generator is not good enough to be compared with anything.
2. *Enough hits.* At least **30** accepted hits in each half, and enough accepted seeds of each level and rule for 3,000 others in each half.

**Order.** The weights are fitted on the development half and committed. Then the test half is scored, once.

**One more limit.** Hits come in families, for example several lemmas that compose a continuous function with another. They are not independent, so the interval given for the share of hits is too narrow.

## Amendment 2026-12-26 — H21: where drawing should start

Written after Sprint 19, and before any draw that counts. The plan is [`sprint-20.md`](sprint-20.md). Where the two differ, this amendment decides. No language model is used at any step.

**Question.** Do seeds that start from theorems which many proofs use hit later theorems more often than seeds that start anywhere? Hits are counted by what a seed proves, not by the names of its parents. The hits of Sprints 18 and 19 were found through the parents that later proofs name, and that favours much used theorems.

**Two arms.** Both use the rules of `lean/Seeds.lean` at commit `3ad227c`, for seeds of level 1.

- *Even.* The first parent A is any of the 251,283 theorems that can be one, all with the same chance. This is the drawing of Sprint 18.
- *Much used.* The chance of A is proportional to 1 plus the number of proofs of v4.34.0 that use it.

Everything after A is the same in both arms: the rule, the partner B, the four tries. Each arm gets **1,000,000** draws, in 500 pairs of shards of 2,000 draws, numbered from 1000. If the machine has to stop before the end, the pairs of which both shards are complete count, and no others.

**Hit.** A seed of at most 1,500 nodes that proves a later theorem in one step, where no theorem of v4.34.0 proves the seed or the later theorem in one step, `simp` does not prove the seed, and the kernel accepts it in a second process with no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The later theorems are the 5,251 of H17 that are listed, as far as v4.34.0 can read their statements.

**Order of the checks.** A seed is compared with the later theorems first, and the slow filters see only those that prove one. That changes which seeds are filtered and not which ones count. The drawing does not learn what was hit.

**Tables.** To find what a seed may prove, a table of shapes is used, since trying every pair would take months. The table of Sprint 16 goes by the exact shape of a conclusion. A test before this amendment showed that it misses 21 of the 91 known hits: it cannot see that `Continuous (f ∘ g)` is `Continuous fun x => f (g x)`. So the later theorems are now looked up by a coarse shape. For an equation, an equivalence, an order, a membership or a negation it is the name in front of each side, and for everything else only the first name. This table misses 2 of the 91. The condition that no theorem of v4.34.0 proves the seed or the later theorem in one step has the same blind spot. It is checked with the exact table during the run, as in Sprint 18, and again with the coarse table afterwards, for every seed that is left. Only a seed that passes both is a hit.

**What is counted.** The number of *different later theorems* that each arm proves. A theorem that is proved many times counts once in an arm. Nothing is fitted, so both halves count. Of the test half only numbers are reported, as before.

**Gates, in this order.** A gate that fails ends the sprint, and that is written down.

1. *Control.* With the coarse table the program finds at least **0.95** of the 91 hits of Sprint 18. Shard 59 of Sprint 18, drawn again, gives its one random hit again.
2. *Enough hits.* The two arms together prove at least **10** different later theorems. With fewer, H21 is undecided.

**Predictions.**

1. The much used arm proves at least **2** times as many later theorems as the even arm.
2. The difference is not chance: the exact two-sided binomial test of the two counts gives p under **0.05**.

H21 holds if both are true.

**What is known now.** The weight was chosen after a look at the 40 hits of level 1 in the development half. With the chance that each of them has to be drawn from its named parents, a million draws give 0.37 of them when A is even, 0.81 with the square root of the weight above, 1.20 with its power 0.75, and 1.53 with the weight itself. So about four times as many are expected by that route. The weight without a power was taken because it is the simplest. Sprint 18 found one hit in 50,500 even draws, by another route. For a speed test 1,800 draws were made in each arm. They have other numbers and do not count, and only their times were read. The coarse table was also tried on 1,382 random seeds of Sprint 18, and none of them proved a later theorem.

**Reported without a threshold.** Hits in a million draws in each arm, with an interval; the time each arm takes; how many different pairs of parents and first parents are behind the hits; how many hits have the parents that the later proof names; and what was proved but does not count.

**Limits.** Later theorems come in families, and one good pair of parents can prove several. They are not independent, so the p-value is too small. The numbers of different parents show how much. Seeds of level 2 are not drawn. The coarse table still misses some proofs, in both arms. A hit is a lemma that Mathlib wanted, which is not the same as interesting mathematics.

**Further draws, added on 26 December 2026 while the draws of H21 were running and before any hit was read.** After the 2,000,000 draws of H21, both arms get 600,000 more, in 300 pairs of shards numbered from 1500, in a folder of their own. The aim is that this sprint makes more than a million seeds in all. They do not count for H21, for its gates or for its predictions, whatever they show. They are reported apart: the number of seeds made, and the hits in a million draws.

**A look at the total, 26 December 2026, 19:01.** With about six tenths of the 2,000,000 draws of H21 done, the hits so far were counted, for both arms together: 36 different seeds that prove 79 different later theorems, before the second look and before the kernel. No name was read and the arms were not told apart. The number of draws, the gates and the predictions stay as they are.

**A fault found after the count, 27 December 2026.** The first count gave 70 later theorems for the much used arm and 7 for the even one. In 49 of the 70 there is no proof: the one-step test leaves questions about universes open, and one seed with an impossible hypothesis passed for a proof of 49 negations. A hit is a seed that *proves* a later theorem, so all claims were asked again with written proofs that the kernel checks. That gives 22 and 7. This was done with the first count known. Nothing else was changed, and both counts are in the report.

## Stopping

Score the preregistered far set once. A miss on a sprint exit is written down as the result. It is not a reason to change the primary score in place. Do not start a sprint whose entry condition fails; write down why instead.
