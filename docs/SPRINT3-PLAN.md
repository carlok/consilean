# Sprint 3 plan: the first model calls

Status: plan only. No model call, no token spend. `corpora/sprint3-budget.toml` and `docs/PREREGISTRATION.md` are not edited by this plan. The operator reviews it first.

Read against `main` at `ea090c1`. Where the task prompt and the repository disagree, the repository wins. Each disagreement is marked **Repository note**.

## 0. What the repository says today

- `uv run consilean-sprint3` reads `corpora/sprint3-budget.toml` (both caps 0), writes `docs/generated/sprint3-targets.{json,md}`, and appends one `not_called` line to `docs/generated/sprint3-attempts.jsonl`. With both caps above 0 it logs "Budget is set, but no assistant is configured. No call was made." `tests/test_sprint3.py` asserts the committed budget is `Budget(0, 0)`.
- `consilean/agents/targets.py` holds eight rows. Seven repeat `CONTROLS` in `consilean/probes/lists.py`. The eighth, `a053067`, is a cross-project row with no Lean names.
- The Sprint 1 ranking is `consilean/sprint1/report.py`. Its JSON, `docs/generated/sprint1-leanfrontier-79800a5.json`, stores only the top 10 of each list, not the full bucket.
- The project has no runtime dependencies (`dependencies = []` in `pyproject.toml`). Tests that need a local resource use `pytest.mark.skipif` (see `tests/test_sprint1.py`).

I recomputed the Sprint 1 buckets from the pinned checkout, read-only, with the repository's own `_pairs` and `undirected_distances`:

| bucket (hub drop 0%) | pairs |
|---|---:|
| all cross-module pairs | 61978 |
| finite distance ≥ 4 | 7880 |
| finite distance ≥ 8 | 1343 |
| no import path | 49158 |

The recomputed top 10 at distance ≥ 4 matches the committed JSON. There is no tie at the cutoff: rank 10 scores 0.432816, rank 11 scores 0.423299.

**Repository note 1.** "d ≥ 4" in the repository means a *finite* import distance of at least 4. The no-path pairs are a separate bucket (`_far` in `consilean/sprint1/report.py`, and the H3 amendment). This plan keeps that meaning.

**Repository note 2.** The resolvable controls sit in the no-path bucket, not at d ≥ 4. I checked five: `fibonacci-spine-horadam`, `lucas-tribonacci`, `lucas-padovan`, `tribonacci-padovan`, `reflect`. Their modules have no undirected import path. My quick resolution of the two Paley rows failed (`PaleyZygmund.paleyZygmund: 0 matches`), although `docs/generated/sprint1-probes.md` shows them resolved. The controls cannot be matched pairs for H1.

**Repository note 3.** The "section 5" document the controls come from is not in the repository.

**Repository note 4.** Today `lake` runs on the host (`consilean/probes/runner.py`, `consilean/transport/rungs.py`, `docs/sprint-1.md`). The prompt says everything runs in Podman. This plan moves every Lean compile of model-written code into Podman. It does not touch the existing Sprint 1, 2 and 6 commands.

**Repository note 5.** `docs/sprint-3.md` lists "cost" as a log field. This plan logs tokens by type. Dollars are derived in the report from prices the operator supplies at run time. No price is stored in code.

## 1. What a bridge is

### The problem

Every endpoint is a closed, proved theorem. So `A ↔ B` holds by `⟨fun _ => B, fun _ => A⟩`. A bridge must say more than "both are true". The rules below are all mechanical. A trusted checker extracts facts from the compiled environment. A pure Python function applies the rules to those facts. No rule needs judgement.

### Shared definitions

- `cA`, `cB`: the full Lean names of the two endpoint theorems. `TA`, `TB`: their types, read from the pinned LeanFrontier oleans, never from model text.
- The **bridge module**: the one file the model submits, compiled as module `ConsileanBridge`. Every declaration it adds lives in `namespace Consilean`.
- **Forbidden kinds of declaration.** Any constant the bridge module adds must be a theorem. Exceptions: compiler-generated auxiliaries (matchers, `_proof_n`, `_auxLemma`). No `def`, `abbrev`, `instance`, `structure`, `inductive`, `axiom`, `opaque`. A declared axiom is caught twice: here and in the axiom list.
- **Axioms.** For every `Consilean.*` theorem, `collectAxioms` returns a subset of `{propext, Classical.choice, Quot.sound}`. This rejects `sorryAx`, the axiom `native_decide` adds, `Lean.trustCompiler`, and any declared axiom. At `v4.34.0`, `native_decide` in `theorem cheat` shows up as `cheat._native.native_decide.ax_1_1`, not `Lean.ofReduceBool` (found in step 1). The rule is an allowlist, so the name does not matter.
- **Kernel replay.** Every constant in the bridge module is re-added through the kernel by the checker, in a fresh process. A forged `.olean`, or a declaration added without checking during elaboration, fails here.
- **Endpoint-free.** `cA` and `cB` are not in the transitive constant closure of any `Consilean.*` theorem. The closure walks proof terms and types through every module. A declaration that depends on an endpoint has that endpoint in its own closure, so one membership test covers "anything that depends on it".
- **Shared cone.** `M(A)` and `M(B)` are the modules of `cA` and `cB`. `anc(M)` is the set of LeanFrontier modules that `M` imports transitively, excluding `M`. The shared cone is `anc(M(A)) ∩ anc(M(B))`. It excludes both endpoint modules by construction. A LeanFrontier constant is *shared* if it is declared in a shared-cone module. Mathlib and Lean core constants are always allowed in a bridge statement and proof.
- **Open statement.** A statement `S` is open when its leading `∀` telescope has at least one binder whose type is not a proposition, and no subterm of `S` (binder types included) is a closed proposition other than `True` and `False`. A subterm is closed when it has no loose bound variable and no telescope variable. This blocks `∀ m, m = 0 ∧ TA` and `∀ (h : TA), …`.
- **Glue.** A *transfer* is a theorem whose type is exactly `TA → TB`, `TB → TA`, `S → TA` or `S → TB`. The checker walks its proof's constants. It descends into constants of the bridge module and stops at every other constant. Each stopping constant must be one of:
  - `Consilean.bridge` (not descended into);
  - a constant that occurs in the type `TA`, `TB`, or the bridge statement `S`;
  - a constant declared in a Lean core module (`Init` or `Init.*`).

  Mathlib lemmas, LeanFrontier lemmas, and equation lemmas are not glue. Definitional unfolding by the kernel is allowed, because it adds no constant. So a transfer can instantiate and unfold, but it cannot re-prove an endpoint from library lemmas.
- **Transfer headers are fixed.** The template gives the model the exact header, for instance `theorem Consilean.to_right : type_of% @cA → type_of% @cB`. `type_of%` is elaborated away, so `cA` does not stay in the term. The checker compares the elaborated type with the type it builds from `TA` and `TB`, by `Expr` equality after instantiating metavariables and stripping metadata.
- **Refutation types are derived.** For a bridge `∀ x̄, L ↔ R`, the checker builds `¬ ∀ x̄, L` and `¬ ∀ x̄, R` itself. The model's `Consilean.refute_left` and `Consilean.refute_right` must have types that are definitionally equal at reducible transparency.

### The four kinds

| kind | the model declares | accepted when |
|---|---|---|
| `equivalence` | `Consilean.bridge : ∀ x̄, L ↔ R`; `refute_left`; `refute_right`; `to_right : TA → TB`; `to_left : TB → TA` | bridge open; bridge, refutations shared-cone only and endpoint-free; both transfers glue only; axioms clean; replay passes |
| `implication` | `Consilean.bridge : ∀ x̄, L → R`; `refute_right`; one of `to_right`, `to_left` | as above, with one transfer. The direction is logged |
| `instance_of` | no bridge; one of `to_right`, `to_left` | the transfer is glue only, and glue here excludes `Consilean.bridge` |
| `common_generalization` | `Consilean.bridge : G`; `gen_left : G → TA`; `gen_right : G → TB` | `G` open; `G` shared-cone only and endpoint-free; both transfers glue only |

Why each rule is there:

- **Refutation** makes a bridge a link. If `L` fails somewhere, the bridge cannot be proved by proving `L` everywhere. For `implication`, refuting `R` is enough: if `L` held everywhere, so would `R`. `L` holds at the instance, because the transfer derives it from an endpoint.
- **Shared cone** keeps the bridge in the common context, as in `lean/IsSquareModEq.lean`, which uses Mathlib only. To smuggle `TA` into a bridge, the model would need definitions from `A`'s side of the graph. Those are outside the shared cone.
- **Glue-only transfers** make the endpoints instances of the bridge. A transfer cannot re-prove an endpoint, because it has no library lemmas.
- **Open statements** block a closed proposition hidden inside a quantified wrapper.

`common_generalization` can be checked mechanically under these rules, so it is kept. `G = A ∧ B` fails three ways: it is closed, `TA` uses non-shared constants, and proving it needs non-shared lemmas. A trivial wrapper `∀ x : Unit, TA` contains a closed proposition.

### Residual risk, stated

A model could re-derive an endpoint from Mathlib alone, inline, inside a bridge whose statement copies the endpoint's definitions as lambda terms. The rules make this expensive. They do not make it impossible. Every accepted file is committed for anyone to read. Reading it does not change the score.

### A zero-token positive control

The √−1 twin has distance 2, so it is not an H1 pair. Its endpoints are `isSquare_neg_one_mod_markovNumber (n : OrientedNode) : IsSquare (-1 : ZMod n.markovNumber.natAbs)` and `exists_sq_modEq_neg_one_markovNumber (n : OrientedNode) : ∃ r : ℤ, r ^ 2 ≡ -1 [ZMOD n.markovNumber]`. `markovNumber` is an integer there, so `IsSquareModEq.lean` instantiated at `m := n.markovNumber` is a glue-only transfer. A hand-written fixture with that bridge, two refutations at `m = 3`, and two transfers must be accepted as `equivalence`. This proves the rules admit a real bridge before any token is spent.

## 2. The pair set

- **Top 10.** The first 10 pairs at finite distance ≥ 4, hub drop 0%, in Sprint 1 order: `(-primary, -normal_form, left, right)`. These are `top_distance_at_least_4` in the committed Sprint 1 JSON.
- **Random 10.** The bucket of 7880 pairs, minus the top 10, sorted by `(left, right)`. Draw `random.Random(0).sample(rest, 10)`. Seed `0`, stored with the run. The top 10 are removed so the two groups are disjoint and no pair is attempted twice. The H3 precision run drew from the whole bucket. This is a stated difference, written into the amendment.
- **Run order.** The 20 pairs, each labelled `top` or `random`, shuffled by `random.Random(1)`. Seed `1`, stored. Drift in the API then hits both groups alike.
- **The eight controls.** Not part of H1. Recommended: run them as a declared pilot, before the amendment is committed, with their own small cap. Report them in `docs/generated/sprint3-controls.md`. They are not in the d ≥ 4 bucket (Repository note 2), so they cannot bias H1.
- **`a053067`: drop it.** Neither side has a Lean name in `targets.py`. Neither `natFixedA` nor `A053067` occurs in the pinned LeanFrontier source; I searched `corpora/cache/LeanFrontier`. formal-conjectures is not pinned anywhere in `corpora/`. Pinning it would add a second corpus with its own Lean and Mathlib versions, for one row that is not an H1 pair. Remove the row from `FIRST_TARGETS`, say why in `docs/sprint-3.md`, and leave it for Sprint 4.
- **Not measured in this run.** d = 8, the no-path bucket, k = 50 and k = 100, and hub drops of 1% and 5%. The preregistration lists them as "also report". At 50 USD they are out of reach. The amendment says so, in the same way the H3 amendment did.
- **Dependence.** Several top-10 pairs share an endpoint. `DescartesCircle.eq_or_eq_reflect` appears four times, `MarkovEquation.isSolution_jump` twice. The report says so. Nothing is changed for it.

### Regeneration

```bash
uv run consilean-sprint3 pairs
```

It loads the pinned checkout, reruns the Sprint 1 ranking, and fails if the top 10 differs from `docs/generated/sprint1-leanfrontier-79800a5.json`. It draws the random 10, applies the run order, and resolves each endpoint's full Lean name and its `#check @name` output in the sandbox. Nothing here is model-written. It writes `docs/generated/sprint3-pairs.json` and `.md`, with both seeds, the bucket size, the Sprint 1 JSON's sha256, the corpus revision and the image digest. Zero tokens.

This needs one refactor: `consilean/sprint1/report.py` exposes `ranked_pairs(checkout, spec) -> list[dict]`, which `build_report` already computes. The Sprint 1 output does not change.

## 3. The runner

### Modules

All new code goes in `consilean/agents/`. Python standard library only.

| module | interface |
|---|---|
| `pairs.py` | `build_pair_set(root) -> PairSet`; `run_order(pairs, seed) -> list[Pair]` |
| `sandbox.py` | `class Sandbox(Protocol): check(file: str, job: CheckJob) -> CheckFacts`; `PodmanSandbox`; `podman_argv(...) -> list[str]` |
| `rules.py` | `verdict(kind, facts) -> Verdict` (pure; rule ids in `failures`) |
| `prompt.py` | `SYSTEM`, `USER`, `KIND_RULES`, `TOOL` constants; `render(pair, kind) -> Prompt`; `template_hash()`, `prompt_hash()` |
| `assistant.py` | `class Assistant(Protocol): send(request: dict) -> Reply`; `AnthropicAssistant` (urllib); `ScriptedAssistant` |
| `meter.py` | `usage_tokens(usage) -> Tokens`; `input_bound(...)`; `Meter.allow(bound) -> bool`; `Meter.charge(tokens)` |
| `journal.py` | write-ahead call journal; `resume_state(path) -> State` |
| `runner.py` | `run(config, budget, pairs, assistant, sandbox, paths) -> None` |
| `caps.py` | `caps(budget_usd, prices, pairs, reserve) -> (per_pair_tokens, total_tokens)` |
| `score.py` | H1 table from the attempts log |

### Plugging into `consilean-sprint3`

- `consilean-sprint3` with no subcommand keeps today's behaviour, byte for byte: status, targets, one `not_called` line. `tests/test_sprint3.py` still passes.
- New subcommands: `pairs`, `caps`, `run`, `score`, `dry-run`.
- `run` refuses to call unless all of these hold. Otherwise it logs `not_called` with the reason, as now.
  1. Both caps are above 0.
  2. `corpora/sprint3-run.toml` names a model, a `max_tokens`, and sandbox limits.
  3. `ANTHROPIC_API_KEY` is set.
  4. `docs/generated/sprint3-pairs.json` exists and its hash matches the run config.
  5. `docs/PREREGISTRATION.md` contains the template hash. The amendment states the hash, so a run cannot start against an unregistered template.
- The model id is never defaulted in code. An empty `model` means "no assistant is configured".
- The API key is read from the environment and never logged.

### The sandbox

- **Image.** `container/lean.Containerfile`. A slim Debian base pinned by digest. The Lean `v4.34.0` release tarball is fetched with a pinned sha256, so no elan is needed. The trusted checker `consilean-check` is built at image build time against Lean core only. This is the only step with network.
- **Corpus.** Mathlib packages are mounted read-only from `mathlib-v4.34.0-reuse/.lake/packages`; the path is set by `CONSILEAN_MATHLIB_PACKAGES`. LeanFrontier oleans are built once at the pin, inside the container, into a dedicated directory, then mounted read-only. That build runs only pinned corpus code. `LEAN_PATH` lists each package's `.lake/build/lib/lean`. `lean` is called directly, not `lake env`, so nothing tries to fetch or write.
- **Every model-file container** runs with:
  - `--network=none --read-only --cap-drop=ALL --security-opt=no-new-privileges`
  - `--userns=keep-id --pids-limit=<P>`. The local Mathlib oleans are owner-only (mode 600), so `nobody` cannot read them (found in step 1). keep-id runs the process as their owner, the unprivileged rootless user, never as root. The image has no `USER` line.
  - `--memory=<MEM> --memory-swap=<MEM> --cpus=<C>`
  - `--tmpfs /tmp:size=<T>`
  - `--rm`, plus a wall clock enforced twice: `timeout <S>` inside, and a host `subprocess` timeout followed by `podman kill`.
- **Two containers per check.**
  1. *Compile.* `lean --json -o /out/ConsileanBridge.olean /work/ConsileanBridge.lean`. The file is mounted read-only, `/out` is a fresh per-check directory, and the corpus is read-only. Model code may run here (`#eval`, macros, `IO`). It is contained by the sandbox. Its messages are returned to the model, but never trusted for axioms.
  2. *Check.* A fresh container runs `consilean-check` with `/out` read-only. It imports the module without running initializers. It replays every bridge-module constant through the kernel, then emits facts as JSON: per `Consilean.*` theorem, its axioms, direct constants, the glue walk's non-glue leaves, closure hits on `cA` and `cB`, non-shared LeanFrontier constants, openness, type-equality flags. It also lists forbidden kinds of declaration. Python parses this JSON strictly and caps its size.
- **Text pre-scan** before any container, as defence in depth. The file is at most 64 KiB. Imports are only `Mathlib`, `Mathlib.*` and `LeanFrontier.*`. Rejected tokens: `#eval`, `run_cmd`, `run_tac`, `run_elab`, `elab`, `macro`, `syntax`, `initialize`, `unsafe`, `implemented_by`, `extern`, `native_decide`. A hit returns `rejected: forbidden_token` without compiling. The same list is in the prompt.

### The one tool

```json
{
  "name": "lean_check",
  "description": "Compile one Lean 4 file against LeanFrontier at 79800a5 (Lean v4.34.0, Mathlib v4.34.0) with no network. Return compiler messages, the axioms and constants of each Consilean declaration, and the bridge verdict for this attempt.",
  "input_schema": {
    "type": "object",
    "properties": {"file": {"type": "string", "description": "The full contents of the .lean file."}},
    "required": ["file"]
  }
}
```

The result is JSON, capped at 8000 UTF-8 bytes with the same truncation for every pair:

```json
{"compiled": true, "timeout": false,
 "messages": [{"severity": "error", "line": 12, "text": "..."}],
 "declarations": [{"name": "Consilean.to_right", "axioms": ["propext"],
                   "non_glue": [], "endpoint_used": false, "non_shared": []}],
 "verdict": {"accepted": false, "kind": "equivalence", "direction": null,
             "failures": ["refute_left_missing"]}}
```

### Order and stopping

- **Kinds per pair.** `equivalence`, `implication`, `instance_of`, `common_generalization`, which is `ATTEMPT_ORDER`. Each kind is a fresh conversation.
- **Kind budget.** `floor(remaining_pair_tokens / remaining_kinds)`. A kind that ends early leaves its tokens to the next kind.
- **An attempt (one pair, one kind) ends at:**
  - the first `lean_check` result with `accepted: true` → `bridge`. **The pair stops.** Later kinds are logged as `not_called`, with reason `pair already bridged`.
  - `stop_reason` `end_turn` or `refusal` with no accepted check. The outcome is `rejected` if at least one file compiled and failed a rule, else `open`.
  - `stop_reason` `max_tokens` → `open`, reason `max_tokens`. A truncated tool call is not run.
  - the pre-call check refusing a call → `cap`.
  - more than `max_tool_calls` tool uses → `cap`, reason `turns`.
  - an API or sandbox failure after retries → `error`.
- **Pairs run one at a time, in the seeded order.** There is no concurrency.
- **Acceptance is re-derived.** The runner trusts only its own `rules.verdict` on checker facts. It never trusts the model's claim.

### Resume without paying twice

- Each attempt has a transcript file, `docs/generated/sprint3-transcripts/<run_id>/<order>-<label>-<kind>.jsonl`. It doubles as a write-ahead journal.
  - Before each HTTP request, append `{"event": "call_start", "call": n, "request_sha256": …, "bound": …}` and fsync.
  - After it, append `{"event": "call_end", "call": n, "usage": …, "response": …}` and fsync.
  - Each tool run appends `{"event": "tool", "file_sha256": …, "result": …}`.
- `run_id` is the sha256, cut to 12 hex digits, of the run config, the pairs file and the template hash. A resume with a different `run_id` is refused.
- On start, the runner skips every attempt that already has a line in `sprint3-attempts.jsonl`. For an attempt in progress, it rebuilds the conversation from stored responses and stored tool results. No completed call is sent again. No completed compile is redone.
- A `call_start` without a `call_end` means a crash mid-call. The runner charges the full `bound` as `unknown_charged`, which is conservative. Only then may it issue the call again, under the same cap rule.

## 4. Token accounting

- **Usage fields.** From each response's `usage`: `input_tokens`, `output_tokens`, `cache_creation_input_tokens`, `cache_read_input_tokens`. A missing or `null` field counts 0.
- **What counts.** All four count toward `per_pair_tokens` and `total_tokens`, unweighted. Add `unknown_charged` from crashes.
- **No prompt caching** in this run. No `cache_control` is sent, so the cache fields should be 0. They are still read and logged.
- **The pre-call bound.**
  - `bound = input_bound + max_tokens`.
  - `input_bound` for the first call of an attempt is the UTF-8 byte length of the JSON of `system`, `tools` and `messages`.
  - `input_bound` for a later call is the previous call's billed input (input + cache read + cache write), plus the UTF-8 byte length of the previous assistant content's JSON, plus that of the new tool-result blocks, plus a fixed margin `M`.
  - This assumes no token is shorter than one byte. That is an assumption to verify. The alternative is the API's token-counting endpoint, if the operator prefers it.
- **The stop rule.** A call is made only if all three hold. Otherwise no call is made and the attempt is logged as `cap`. This is "stop before a call that could cross the cap".
  - `kind_spent + bound ≤ kind_budget`
  - `pair_spent + bound ≤ per_pair_tokens`
  - `run_spent + bound ≤ total_tokens`
- **Retries.** HTTP 429, 529 and 5xx get up to 3 retries with backoff. An HTTP error with an error body is charged 0. A transport failure after the request was sent (timeout, reset) is charged `bound`. HTTP 400 or 401 stops the whole run: a misconfigured model id should not burn pairs.
- **Same conditions for both groups.** Top and random pairs get the same `per_pair_tokens`, `max_tokens`, `max_tool_calls`, template, tool, sandbox limits and model. Interleaving comes from seed `1`.

## 5. The log

One line per attempt in `docs/generated/sprint3-attempts.jsonl`, appended, with sorted keys as today. The existing `not_called` lines stay. The new line:

```json
{
  "schema": "sprint3-attempt/1",
  "run_id": "…", "model": "<operator value>", "temperature": null,
  "template_hash": "…", "tool_hash": "…", "prompt_hash": "…",
  "corpus_revision": "79800a5709a415e43230ffe1349bf89946f697c1",
  "lean": "v4.34.0", "image_digest": "sha256:…",
  "group": "top|random|control", "order_index": 7, "rank": 3,
  "pair": {"left": "…", "right": "…", "left_const": "…", "right_const": "…",
           "distance": 12, "primary": 0.4677},
  "kind": "equivalence", "direction": null,
  "calls": 3, "tool_calls": 2,
  "tokens": {"input": 0, "output": 0, "cache_read": 0, "cache_write": 0,
             "unknown_charged": 0, "total": 0},
  "pair_tokens_after": 0, "run_tokens_after": 0,
  "per_pair_tokens": 0, "total_tokens": 0, "max_tokens": 0,
  "outcome": "bridge|rejected|open|cap|error|not_called",
  "reason": "…",
  "lean_file_sha256": "…", "lean_file_path": "docs/generated/sprint3-bridges/…lean",
  "axioms": ["propext"], "failures": [],
  "started_at": "…", "finished_at": "…"
}
```

- `prompt_hash` is the sha256 of the rendered system text, tool JSON and first user message for that pair and kind.
- `lean_file_sha256` is the accepted file's hash for a `bridge`, and the last checked file's hash otherwise (null if none).
- Accepted files are copied to `docs/generated/sprint3-bridges/`.
- A skipped call is logged with `calls: 0`: a closed budget, no assistant, a pair already bridged, or a cap.

## 6. The caps

Inputs at run time, supplied by the operator and never stored in code:

- `B`: the budget in USD. The operator's is 50.
- `p_in`, `p_out`, `p_cw`, `p_cr`: the model's USD prices per million tokens for input, output, cache write and cache read.
- `N`: the number of pairs, which is 20.
- `r`: the reserve for retries and crash charges. Recommended 0.2.

```text
p_max           = max(p_in, p_out, p_cw, p_cr)
total_tokens    = floor(B × 1_000_000 / p_max)
per_pair_tokens = floor((1 − r) × total_tokens / N)
```

Then `N × per_pair_tokens ≤ (1 − r) × total_tokens`. The total cap cannot bind before every pair has had its full per-pair cap, unless crash charges exceed the reserve. Spend in dollars is at most `total_tokens × p_max / 10⁶ ≤ B`, whatever the token mix.

The cost of this guarantee: it prices every token at the output rate. A weighted meter would allow more tokens. That would change what "the same per-pair budget" means, so it is an open question (item 9), not the default.

`uv run consilean-sprint3 caps --budget-usd 50 --price-input <p_in> --price-output <p_out> --price-cache-write <p_cw> --price-cache-read <p_cr> --pairs 20 --reserve 0.2` prints the two numbers. The operator copies them into `corpora/sprint3-budget.toml` by hand.

Placeholders, to fill in at run time: `total_tokens = <TOTAL>`, `per_pair_tokens = <PER_PAIR>`.

Sanity check, which `run` enforces: `per_pair_tokens ≥ 4 × (first-call bound)`. Otherwise every attempt would be `cap` before its first call, and the run stops with an explanation.

## 7. The amendment (text to commit before the first call; not applied)

```markdown
## Amendment <YYYY-MM-DD> — H1 agent run

H1 is measured once, with one model, under the rules below. They are frozen here, before any model call on an H1 pair.

**Model.** `<MODEL_ID>`, through the Anthropic Messages API, default temperature. The id is in `corpora/sprint3-run.toml` and in every log line. One model for the whole run. `max_tokens` per request: `<MAX_TOKENS>`. At most `<MAX_TOOL_CALLS>` tool calls per attempt. No prompt caching.

**Pairs.** Hub drop 0%. The far bucket is finite import distance at least 4, as in Sprint 1. It holds 7880 cross-module theorem and lemma pairs at `79800a5`. Top 10: the first ten of that bucket by the primary score, in Sprint 1 order. They equal `top_distance_at_least_4` in `docs/generated/sprint1-leanfrontier-79800a5.json`. Random 10: `random.Random(0).sample` over the rest of the bucket, sorted by `(left, right)`, without replacement. The top 10 are excluded, so the groups are disjoint. Run order: the 20 pairs shuffled by `random.Random(1)`. Seeds `0` and `1` are stored with the run. The list is `docs/generated/sprint3-pairs.json`, sha256 `<PAIRS_SHA256>`. The section 5 controls are not H1 pairs. The A053067 row is dropped: neither side is in a pinned corpus. Not measured in this run: d = 8, no-path, k = 50, k = 100, hub drops of 1% and 5%.

**Budget.** The same for every pair. `per_pair_tokens` and `total_tokens` in `corpora/sprint3-budget.toml` come from `total_tokens = floor(B × 10⁶ / p_max)` and `per_pair_tokens = floor((1 − r) × total_tokens / 20)`. Here `p_max` is the largest of the model's four token prices per million, `B` is the operator's budget, and `r = 0.2`. Every token counts toward the caps: input, output, cache read and cache write, unweighted. A call is made only if the tokens spent plus the request's input bound plus `max_tokens` fit under the kind, pair and run caps. A call interrupted after sending is charged that bound.

**Attempts.** Per pair, in order: equivalence, implication, instance_of, common_generalization. Each is a fresh conversation. Each kind may use `floor(remaining pair tokens / remaining kinds)`. The pair stops at its first accepted bridge or at its cap.

**Tool.** One tool, `lean_check`. It compiles one file against LeanFrontier `79800a5`, Lean and Mathlib `v4.34.0`, in a container with no network, the corpus read-only, and limits of `<CPUS>` CPUs, `<MEMORY>` memory, `<PIDS>` processes and `<SECONDS>` seconds. It returns the messages, the axioms, the constants and the verdict. Tool JSON sha256: `<TOOL_SHA256>`.

**Prompt.** Template sha256 `<TEMPLATE_SHA256>`. Verbatim:

<the SYSTEM, USER and KIND_RULES blocks of section 7a of the plan, pasted unchanged>

**Bridge.** A pair has a bridge if some kind is accepted. Acceptance is mechanical:
- Every declaration in the submitted file is a theorem in namespace `Consilean`, apart from compiler auxiliaries.
- Each passes kernel replay in a fresh process.
- Its axioms are within `propext`, `Classical.choice`, `Quot.sound`.
- Neither endpoint is in the transitive constant closure of any declaration in the file.
- A bridge or generalization statement has a leading non-proposition binder and no closed proposition other than `True` and `False` inside it. Its statement and proof use Mathlib, Lean core, and LeanFrontier modules imported by both endpoint modules, nothing else.
- Transfers have the fixed types `TA → TB`, `TB → TA`, `G → TA`, `G → TB`. Their proofs reach, outside the file, only the bridge, constants that occur in the endpoint or bridge statements, and Lean core (`Init`).
- Equivalence also needs kernel-checked refutations of both sides. Implication needs a refutation of its conclusion side.
- Instance_of has no bridge statement.

**Score.** For each group, the number of pairs with a bridge, out of 10. Primary test: one-sided Fisher exact test on the 2 × 2 table, top above random, α = 0.05. H1 is supported if p < 0.05. With 10 pairs per group this needs, for example, at least 4 against 0. Reported alongside, and not a test: each group's rate with a 1000-draw bootstrap 95% percentile interval, seed `0`, as in the H3 section, and the same interval for the difference. Tokens by group, outcomes by kind, and every accepted file are reported.

**Stopping.** Score once. Do not change the template, the tool, the rules, the caps rule or the pairs after the first H1 call. A pair lost to an API error is reported as an error, not redrawn.
```

### 7a. The prompt template (verbatim, goes into the amendment)

SYSTEM:

```text
You are looking for a formal connection between two theorems of the LeanFrontier library, pinned at revision 79800a5709a415e43230ffe1349bf89946f697c1, with Lean v4.34.0 and Mathlib v4.34.0.

Both theorems are already proved. You may not cite either of them. A proof that uses either one, directly or through another declaration, is rejected.

You have one tool, lean_check. It compiles one Lean file against the pinned library, with no network. It returns the compiler messages, the axioms and constants of each Consilean declaration, and the verdict of the bridge rules for this attempt.

The attempt succeeds when lean_check returns "accepted": true. Stop then. If you cannot find a connection, say so in one sentence and stop.

Rules for every file:
- Every declaration is a theorem inside `namespace Consilean`. No def, abbrev, instance, structure, inductive, axiom or opaque.
- Import only Mathlib and LeanFrontier modules.
- No sorry, native_decide, #eval, run_cmd, run_tac, run_elab, elab, macro, syntax, initialize, unsafe, implemented_by or extern.
- Allowed axioms: propext, Classical.choice, Quot.sound.
- A transfer proof may use, besides the bridge, only constants that already occur in the two theorem statements or in the bridge statement, and declarations from Lean core (Init). No Mathlib or LeanFrontier lemma.
- A bridge statement must have at least one variable that is not a proof, and must not contain a closed proposition. Its statement and proof may use Mathlib, Lean core, and only these LeanFrontier modules: {shared_modules}.
```

USER:

````text
Left theorem `{left_const}`, module `{left_module}`:

```lean
{left_check}
```

Right theorem `{right_const}`, module `{right_module}`:

```lean
{right_check}
```

Attempt kind: {kind}.

{kind_rules}
````

KIND_RULES:

- `equivalence`:

  ```text
  Declare `theorem Consilean.bridge : ∀ x₁ … xₙ, L ↔ R`.
  Declare `theorem Consilean.refute_left : ¬ ∀ x₁ … xₙ, L` and `theorem Consilean.refute_right : ¬ ∀ x₁ … xₙ, R`, with the same binders.
  Declare both transfers with exactly these headers:
  theorem Consilean.to_right : type_of% @{left_const} → type_of% @{right_const}
  theorem Consilean.to_left : type_of% @{right_const} → type_of% @{left_const}
  ```

- `implication`:

  ```text
  Declare `theorem Consilean.bridge : ∀ x₁ … xₙ, L → R` and `theorem Consilean.refute_right : ¬ ∀ x₁ … xₙ, R`.
  Declare one transfer, with exactly one of these headers:
  theorem Consilean.to_right : type_of% @{left_const} → type_of% @{right_const}
  theorem Consilean.to_left : type_of% @{right_const} → type_of% @{left_const}
  ```

- `instance_of`:

  ```text
  Declare no bridge. Declare one transfer, with exactly one of these headers:
  theorem Consilean.to_right : type_of% @{left_const} → type_of% @{right_const}
  theorem Consilean.to_left : type_of% @{right_const} → type_of% @{left_const}
  ```

- `common_generalization`:

  ```text
  Declare `theorem Consilean.bridge : G`, a statement more general than both theorems.
  Declare both transfers with exactly these headers:
  theorem Consilean.gen_left : type_of% @Consilean.bridge → type_of% @{left_const}
  theorem Consilean.gen_right : type_of% @Consilean.bridge → type_of% @{right_const}
  ```

Placeholders are filled from `docs/generated/sprint3-pairs.json`. `{left_check}` is the `#check @name` output from the resolution step. `{shared_modules}` is the shared cone, or `none`. A pilot may change this text. After the amendment, it is frozen.

## 8. A zero-cost dry run

`uv run consilean-sprint3 dry-run --script tests/fixtures/sprint3/<name>.json`

- `ScriptedAssistant` replays recorded replies (text, `tool_use` blocks with a Lean file, `stop_reason`, `usage`) from a JSON fixture. It needs no API key and opens no socket.
- With Podman present, the real `PodmanSandbox` compiles and checks each scripted file. Without it, `FakeSandbox` returns recorded checker JSON.
- It writes to a temporary log and transcript directory, never to `docs/generated/`.

Tests (pytest, no network). Tests marked *podman* are `skipif` without Podman, the image, or `mathlib-v4.34.0-reuse`, following `tests/test_sprint1.py`.

1. `test_default_budget_is_closed`: unchanged.
2. `test_cli_without_subcommand_unchanged`: same files, same `not_called` line.
3. `test_run_refuses_without_model_or_key`: logs `not_called` with the reason and makes no call.
4. `test_run_refuses_unregistered_template`: the template hash is absent from `PREREGISTRATION.md`, so there is no call.
5. `test_podman_argv_is_locked_down`: `--network=none`, `--read-only`, `:ro` mounts, pids, memory, cpus, `--cap-drop=ALL`, timeout.
6. `test_prescan_rejects_forbidden_tokens_and_imports`.
7. `test_rules_*`, one per rule, on checker-fact fixtures. Cases: endpoint in closure (`⟨fun _ => B, fun _ => A⟩`); `sorryAx`; a `native_decide` axiom; declared axiom; `def` in file; closed proposition (`∀ m, m = 0 ∧ TA`); unrefuted side; transfer with a Mathlib lemma; non-shared LeanFrontier constant; wrong transfer type; `instance_of` that uses `Consilean.bridge`; accepted twin.
8. `test_usage_tokens_sums_four_fields_and_treats_missing_as_zero`.
9. `test_meter_stops_before_crossing_kind_pair_and_total_caps`: the refused call is never sent, and the outcome is `cap`.
10. `test_input_bound_grows_with_tool_results`.
11. `test_kind_budget_carries_leftover`.
12. `test_bridge_on_first_kind_stops_pair`: later kinds are `not_called`.
13. `test_open_and_rejected_are_distinguished`.
14. `test_max_tokens_stop_does_not_run_truncated_tool_call`.
15. `test_http_400_stops_run`; `test_retry_then_error`.
16. `test_resume_after_crash_mid_call_charges_bound_and_does_not_resend_completed_calls`.
17. `test_resume_refuses_different_run_id`.
18. `test_attempt_line_schema`: every field, sorted keys, one line per attempt.
19. `test_pairs_top10_matches_sprint1_json` (needs the checkout, `skipif`); `test_random_draw_is_seeded_disjoint_and_in_bucket` on a synthetic bucket.
20. `test_run_order_interleaves_by_seed`.
21. `test_caps_formula` and `test_caps_guarantees_total_covers_all_pairs`.
22. `test_fisher_exact_known_values` (4/10 against 0/10 gives p = 210/4845 ≈ 0.0433); `test_bootstrap_is_seeded`.
23. `test_request_json_and_response_parsing` for `AnthropicAssistant`, offline from fixtures.
24. *podman*: `test_twin_bridge_fixture_is_accepted`, which is the positive control end to end.
25. *podman*: `test_negative_fixtures_rejected`: native_decide, sorry, axiom, closed bridge, unrefuted side.
26. *podman*: `test_sandbox_has_no_network` (a file whose elaboration tries a socket, run with the pre-scan bypassed); `test_infinite_loop_times_out`; `test_memory_bomb_is_contained`.
27. *podman*: `test_forged_declaration_fails_replay`, if the forging route is reachable at `v4.34.0`. Otherwise it is recorded as not testable.
28. *podman*: `test_dry_run_end_to_end`: the scripted run gives bridge, then cap, then a crash and resume, and the log matches a golden file except for timestamps.

## 9. Risks and open questions

Ranked by how much they can spoil the result. Each has a recommended answer.

1. **The rules may be too strict, giving 0 bridges in both groups.** Then H1 has no information. *Recommendation:* keep the rules. The twin fixture shows they admit a real bridge. Run a declared pilot on two or three controls before the amendment, with at most 5 USD. Fix tooling and wording only. No H1 pair is touched. Write the pilot in the amendment.
2. **Power.** With 10 against 10, only a strong effect is detectable (4 against 0). *Recommendation:* keep k = 10 as preregistered, and say in the amendment that a null result is weak evidence. Do not raise k inside 50 USD.
3. **Residual loophole:** an inline re-derivation of an endpoint from Mathlib. *Recommendation:* accept it, commit every accepted file, and do not let reading the files change the score.
4. **Olean portability.** Are oleans built on macOS valid in a Linux container? *Answered in step 1: yes.* `lean/IsSquareModEq.lean` compiles in the container against the macOS-built oleans in about 15 seconds, with the expected three axioms.
5. **Lean APIs at `v4.34.0`.** Kernel replay (`Lean.Environment.replay`, or code adapted from lean4checker), `importModules` without initializers, `--json`, `type_of%`, `collectAxioms`. *Recommendation:* verify each in step 3 before writing rules. If replay is not in core, vendor lean4checker's replay at a pinned commit. Look at leanprover/comparator as prior art for statement matching and axiom checks.
6. **Unweighted cap against dollars.** *Recommendation:* use the unweighted token cap with `p_max`. It is the simplest reading of "the same per-pair budget". The alternative is a dollar-weighted meter: more tokens, a new definition.
7. **Charging failed calls.** *Recommendation:* 0 for an HTTP error with a body; `bound` for a transport failure after send; a 20% reserve.
8. **Where the Python runner runs.** The prompt says everything runs in Podman. The repository runs `uv` on the host. *Recommendation:* keep the runner on the host via `uv`, which is trusted code and today's practice. Run every Lean compile in Podman. If the operator wants the runner containerized too, it needs the Podman socket. That widens what the runner can do and gains little.
9. **Container limits.** Importing Mathlib needs several GB. *Recommendation:* a Podman machine with at least 12 GB, containers at 8 GB, 2 CPUs, 256 pids, 300 s per compile. Measure in step 1 and write the numbers into the amendment.
10. **Transcripts in git.** *Recommendation:* commit them under `docs/generated/sprint3-transcripts/`. They are the audit trail and the resume journal. Check their size after the pilot.
11. **Temperature.** *Recommendation:* the API default, recorded as `null`. One model id for the whole run.
12. **Prices and the model id.** These are operator inputs. *Recommendation:* the operator reads current prices from Anthropic's pricing page on the day, runs `consilean-sprint3 caps`, and pastes the model id and the two caps into the amendment before committing it.
13. **Shared endpoints in the top 10.** *Recommendation:* report it. No change.

## Implementation steps

One commit each. Each lists the test that proves it.

1. **Lean image.** `container/lean.Containerfile` and `sandbox.podman_argv`. Test 5. Manual: `podman build`, then compile `lean/IsSquareModEq.lean` in the container. That answers risk 4.
2. **Corpus build in the container.** `consilean-sprint3 setup` builds LeanFrontier oleans at the pin into a dedicated directory, with Mathlib read-only. Test: argv unit test. *podman*: importing an endpoint module compiles. Done: plain `lean -R /src -D autoImplicit=false`, level by level in import order, no Lake. 90 modules (89 files plus the root `LeanFrontier.lean`) in about 8 minutes with 4 jobs, into `corpora/cache/sprint3-corpus/`, stamped with the revision and the image id. A second run with the same stamp is skipped.
3. **Trusted checker.** `container/checker/ConsileanCheck.lean`, built into the image. It does replay, axioms, closure, glue walk, openness, shared cone, type checks, and JSON facts. Tests 24–27, with the twin and negative fixtures in `tests/fixtures/sprint3/`.
4. **Pre-scan and `PodmanSandbox.check`.** Two containers, strict JSON parse, size caps. Tests 6 and 26.
5. **Rule engine.** `rules.py` on fact fixtures. Test 7.
6. **Expose `ranked_pairs`** in `consilean/sprint1/report.py`, with no output change. Test: the existing `tests/test_sprint1.py` passes, and the regenerated Sprint 1 JSON is byte-identical.
7. **Pair set.** `pairs.py` and `consilean-sprint3 pairs`, including `#check` resolution. Drop the `a053067` row and update the generated targets. Tests 19 and 20.
8. **Prompt and tool.** `prompt.py` constants, render, hashes. Test: golden hashes, and the same template for both groups.
9. **Meter and caps.** `meter.py`, `caps.py`, `consilean-sprint3 caps`. Tests 8–11 and 21.
10. **Assistants.** `assistant.py`: `ScriptedAssistant`, and `AnthropicAssistant` over urllib, model id from config, key from the environment. Tests 15 and 23.
11. **Journal and resume.** `journal.py`. Tests 16 and 17.
12. **Runner.** `runner.py`, `run` and `dry-run` subcommands, and the attempt log line. Tests 2–4, 12–14, 18 and 28.
13. **Score.** `score.py`, `consilean-sprint3 score`, writing `docs/generated/sprint3-h1.{json,md}`. Test 22.
14. **Run config scaffold.** `corpora/sprint3-run.toml` with an empty `model` and placeholder limits. Update `docs/sprint-3.md` and the README. Test: the default stays closed, and `run` logs "no assistant is configured".
15. **Pilot** (operator, optional, before the amendment). Controls only, at most 5 USD. Writes `docs/generated/sprint3-controls.md`. Test: the log shows no H1 pair.
16. **Amendment** (operator). Fill the placeholders in section 7 and commit it. Test: test 4 now passes the hash gate.
17. **Open the budget** (operator). Edit `corpora/sprint3-budget.toml`. In the same commit, `test_default_budget_is_closed` changes to assert the committed caps match the amendment. Then `uv run consilean-sprint3 run`.

## What I could not verify from the repository

- That Lean `v4.34.0` provides kernel replay in core, `importModules` without initializers, `lean --json`, and `type_of%` as used here.
- The memory, CPU and time a Mathlib import needs inside the Podman machine.
- That no Lean token is shorter than one UTF-8 byte, which the byte bound relies on.
- The current Anthropic API details: the `anthropic-version` header value, whether failed requests are billed, and whether the token-counting endpoint costs anything. Prices were deliberately not looked up.
- That the twin fixture compiles as sketched. In particular, the refutation `¬ ∀ m : ℤ, ∃ r : ℤ, r ^ 2 ≡ -1 [ZMOD m]` at `m = 3` needs a short proof.
- Why my quick resolution of the two Paley control rows failed, while `sprint1-probes.md` resolved them.
- The contents of the "section 5" plan behind the controls.
- Whether any LeanFrontier revision or formal-conjectures checkout defines the A053067 objects. Neither occurs at the pin.
- The exact Lean constant names of the H1 endpoints. Source namespaces (for example `namespace LeanFrontier.DescartesCircle`) mean the module path is not the constant name. The `pairs` step resolves them.
