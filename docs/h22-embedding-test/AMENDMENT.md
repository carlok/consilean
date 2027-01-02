# Amendment 2027-01-02 — H22: an embedding model against word search

Written on 2027-01-02 07:28 CET, before any embedding model was run on any statement and before any score, of any method, on the blind set. Later changes are dated notes at the end. H22 is the next free number in PREREGISTRATION.md of carlok/consilean at 0bea1fe78338eefacc2942e517c1bcb682d14d6a (its last hypothesis is H21).

## Question

Given the statement of a deprecated Mathlib theorem, does a text-embedding model find the statement of its named replacement clearly more often than plain word search?

## What was known when this was written

- Word search on the development set: 181 pairs evaluated, 8 missing, recovered at 1/5/10/50/100: 41/75/93/125/135 (stage 0, same as the plan).
- The blind set was built and counted, not scored: 137 pairs, both sides found by the declaration reader for 112 of them.
- Counts of statements and of possible training pairs (corpus-counts.json).

## Pairs

- **Development set.** The 189 frozen pairs of docs/generated/sprint2-ground-truth.json, on Mathlib v4.34.0 (5ed2965256430c3649e86755f9576b54eca72435).
- **Blind set.** Mathlib v4.37.1 (58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), deprecations with a "since" date after 2026-09-14, from consilean's own collect_ground_truth with its exclusions. 137 pairs, sha256 of the pairs 6f2b7db4fb6e0bd5d5ff1e5fde0c9bc1e86562d87edc9f68cfc0497d4971bbe3 (blind-set.json). Searched among all declarations of v4.37.1.
- Fewer than 80 evaluated blind pairs: the result is "inconclusive", whatever the scores.

## Texts

raw_sig from load_declarations, namespace "Mathlib", whitespace normalised. No names, no docstrings. The key of a declaration is module + "." + name. An empty statement is embedded as an empty text.

## Arms

- A: Qwen3-Embedding-0.6B as it is, revision 97b0c614be4d77ee51c0cef4e5f07c00f9eb65b3.
- B: the same model fine-tuned as below.
- C: Qwen3-Embedding-4B as it is, revision 5cf2132abc99cad020ac570b19d031efec650f2b. Dropped if the projected card time is over 8 hours.
- A+W, B+W, C+W: each of them joined with word search by reciprocal rank fusion, constant 60.

From the model cards: last-token pooling, left padding, normalised vectors, full dimension, query written as "Instruct: {task}\nQuery:{text}" with the task "Given a Lean 4 theorem statement, retrieve statements that express the same fact". Documents get no instruction. Weights in bfloat16, as published. At most 512 tokens, the instruction included. Vectors stored in 16-bit floats, compared by exact cosine.

## Ranking

As in the word-search code, for every arm: the query is the first declaration with the old key; all declarations with the old key are removed; the partner is the best-placed declaration with the new key; its rank is 1 plus the number of declarations with a strictly higher score; a pair with a side that the reader does not find is not evaluated but is counted. In word search a declaration with score 0 is not found.

Fusion: each declaration gets 1/(60 + rank in word search) + 1/(60 + rank in the embedding arm), over the complete lists, with ranks as above (equal scores share the better rank). A declaration that word search does not find gets nothing from that side.

## Choice of one arm

By recall@10 on the development set. Ties go to the first in this order: A, A+W, B, B+W, C, C+W. The choice is written to CHOICE.json before the blind set is scored.

## Test

The blind set is scored once. Only the chosen arm counts; the others are reported as secondary. **Success** needs both:

1. recall@10 at least 0.15 above word search on the same pairs;
2. the 95% paired bootstrap interval of that difference is above 0: percentile interval, 10,000 resamples of pairs, numpy default_rng seed 0.

Otherwise it is a failure. Also reported: recall at 1, 5, 10 and 50, and the pairs that one side finds in the first 10 and the other does not.

## Fine-tuning of B

Training pairs come only from v4.28.0 and v4.34.0.

- Source 1: keys with exactly one declaration in each of the two versions and a different statement. Query: the v4.28.0 statement. Document: the v4.34.0 statement.
- Source 2: docstring (query) and statement (document) of a declaration of v4.34.0, both not empty. A random sample, seed 0, of at most twice the number in source 1.
- Every declaration whose key is in the development or the blind set, old or new, is removed from both. Fewer than 1,000 pairs in source 1: B is skipped.
- 5% of the pairs are held out (seed 0), only to watch for overfitting.
- Same instruction on the query side as in use. At most 256 tokens. Contrastive loss from query to document with in-batch negatives, temperature 0.05; documents with the same text as the right one are not negatives.
- LoRA on all attention and MLP projections, rank 16, alpha 32, no dropout. AdamW, learning rate 1e-4, weight decay 0.01, 10% warm-up, then linear to 0. Batches of 64 pairs, 2 epochs, seed 0. The final weights are used, whatever the held-out loss says. At most 3 hours. One run, no search.

## After a success only

Statements of the public repositories carlok/LeanFrontier and carlok/diaz-modulus-lean against Mathlib v4.37.1, with the embedding of the chosen arm (without the word-search half), no instruction on either side. The 100 closest pairs, identical texts left out. They are candidates for Lean to check, not claims.

## Dated notes

**2 January 2027, 11:25 Italian time, before any score was computed.** No rule above is changed (sha256 of this file before this note: `370946387a539ceb87bd67a4eaba05cd802fe02fce3139acb9f5fc71e49b50a9`).

- The run stopped at 10:26 because the graphics driver of the first machine hung; that machine was then deleted. The run continues on another card of a different type: RTX 3090 Ti, 24 GB, in place of RTX 3080 Ti. Same driver version (580.65.06), PyTorch, packages and model revisions.
- Arm B continues from its saved state at step 288 of 576, with the same training pairs.
- The 0.6B vectors of arm A were not kept; they are made again on the new card, so the three arms are all embedded on the same card.
- The scripts changed only in how they wait for the card: they look at `PAUSE` and no longer call `nvidia-smi`.
