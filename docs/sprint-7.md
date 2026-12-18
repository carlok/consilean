# Sprint 7

Sprint 7 hashes Lean declarations with every name removed and asks whether Mathlib's `to_additive` twins land on the same hash. It replaces the Sprint 6 positive control, which worked on source text and name segments. The definitions are the three H5 amendments of 18 December 2026 in [`PREREGISTRATION.md`](PREREGISTRATION.md). An equal hash is a pattern, not a claim. No claim of new mathematics is made.

## Built

- [`lean/AnonymousHash.lean`](../lean/AnonymousHash.lean) imports a compiled environment, hashes every constant, and writes one TSV row per constant. It is Lean core only and runs as a native binary.
- [`lean/ToAdditiveKey.lean`](../lean/ToAdditiveKey.lean) writes the gold key. The pinned source stores it in the environment extension `Mathlib.Tactic.ToAdditive.translations`.
- [`consilean/anonhash`](../consilean/anonhash) scores the two files and renders the tables.
- [`container/sprint7.sh`](../container/sprint7.sh) is the entry point. The host runs Podman and nothing else. Mathlib and its oleans are in a Podman volume.

## Prediction

Exact-collision recall on non-reorder pairs of at least 0.70. **It missed.** The recall, the reorder recall and the chance baseline are in [`generated/sprint7-control.md`](generated/sprint7-control.md). Recall is far above chance and far below the threshold. Reorder pairs mostly fail, as predicted.

The definition keeps literals. The multiplicative `1` and the additive `0` reach a statement through `One.toOfNat1` and `Zero.toOfNat0`, whose types differ only in that numeral. That pair does not collide, so nothing that refers to it can. `Mul`, `Inv`, `Semigroup` and `CommSemigroup` collide with their additive twins. `MulOneClass`, `Monoid` and `Group` do not. This was noted in the amendment before the run, and the prediction was left as fixed.

The miss table separates pairs that differ in their own terms from pairs that inherit a difference. Almost every miss is inherited. A pair counted as inherited may also differ in its own terms, so the table does not say what recall would be if the numerals were identified.

The hash was not retuned.

## Checks before scale

- `Mul` and `Add`, `Mul.mul` and `Add.add`, and `Semigroup` and `AddSemigroup` collide.
- The `Nat` instances of addition and multiplication do not collide.
- Every name in [`tests/fixtures/sprint7/Named.lean`](../tests/fixtures/sprint7/Named.lean) is replaced by a random code, twice. All hashes stay the same.
- The auxiliary flag equals Batteries' own `isAutoDecl` on every counted constant of a small import.

## Candidate lists

- [`generated/sprint7-classes.md`](generated/sprint7-classes.md): class sizes, and how many classes the gold key explains.
- [`generated/sprint7-unlabelled.md`](generated/sprint7-unlabelled.md): classes it does not explain. Some members are deprecated aliases of one statement, and the largest class is option declarations, which are opaques of one type. Nothing is labelled.
- [`generated/sprint7-missing-twins.md`](generated/sprint7-missing-twins.md): candidates only. A dependency such as `Eq` has no partner, so most declarations that mention equality are ruled out. The list is short for that reason.

Both lists cover the whole environment of `import Mathlib`, so they include Lean's own metaprograms.

## Runtime

Wall clock and peak memory per step are in [`generated/sprint7-run.md`](generated/sprint7-run.md). They change from run to run. The other tables do not.

## Deviations

- **Mathlib version.** The plan said to keep the `v4.34.0` pin. The operator then asked for the latest Mathlib, so this sprint runs on `v4.37.1`, pinned in [`corpora/mathlib-sprint7.toml`](../corpora/mathlib-sprint7.toml). Earlier sprints and the kernel checks stay on `v4.34.0`. The change was committed as an amendment before any hash was computed.
- **Universe levels.** The first version hashed levels as written. The renaming test failed, because Lean orders the arguments of `max` by parameter name. The arguments are now hashed in a name-free order. The amendment was committed before any gold pair was scored.
- **Command.** Earlier sprints use `uv run`. This one uses a shell script, because everything had to run in containers.
- **Additions.** The local and inherited split of the misses, the run table, and a JSON copy of the control were not in the plan.
- **Tests.** The container run deselects one Sprint 3 test that starts Podman itself. Three Sprint 3 sandbox tests and one other are skipped there, because their tools or trees are not in the container.

## Command

```bash
sh container/sprint7.sh image
```

```bash
sh container/sprint7.sh mathlib
```

```bash
sh container/sprint7.sh measure
```

`image` and `mathlib` use the network. `measure` does not. The tests are `sh container/sprint7.sh test`.

## Not measured

Recall with `1` and `0` identified. It would need a new amendment and a new definition. Recall on `v4.34.0`, and any comparison with Sprint 6 on the same set of pairs. The `to_dual` table. Whether any unlabelled class is a duplicate, or any missing-twin candidate lacks a twin. Invariance when a proof or instance inside a definition was built by a tactic that orders terms by name: the renaming test covers one small file. H1 is still unmeasured.
