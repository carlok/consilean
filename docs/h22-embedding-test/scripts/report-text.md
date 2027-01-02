# Can an embedding model find the replacement of a deprecated Mathlib theorem clearly better than word search?

Test H22 for consilean, 2 January 2027. The rules are in `AMENDMENT.md`, written before any model ran.

## Executive summary

**No, by the rule set before the test.** On the blind set, word search finds the right replacement among its first 10 answers for 78 of 112 pairs (69.6%). The chosen arm, the 4B model joined with word search, finds 86 (76.8%). The difference is 7.1 points, with a 95% interval from 1.8 to 12.5. The rule asked for at least 15 points.

- **Something useful?** A little. The gain is probably real, because the interval is above zero, but it is about half of what was asked. {{NEAR}} of the {{NWINS}} pairs won had been at rank 11 to 16 in word search, so just outside the first 10.
- **Best number in the table:** the small model with fine-tuning (B), 90 of 112 (80.4%). It was not the arm chosen on the development set, so it is an observation and not a result. It is also below 15 points.
- **A post?** Not on a forum. A short blog post is possible only as an honest "no": word search is hard to beat here.
- **Another library?** Not now. Tau Ceti is smaller than Mathlib, so it probably has fewer such pairs, and a gain of this size does not justify the work. Searching Tau Ceti for theorems that Mathlib already has made sense only after a clear yes.
- **Recommendation:** use word search.

If somebody wants to test B properly, it needs new pairs: Mathlib deprecations dated after 11 December 2026. This blind set covers 12 weeks and gave 112 usable pairs, so a similar one would be ready in spring. The bar would have to be fixed again before looking.

## Blind set: Mathlib v4.37.1, 137 pairs, 112 evaluated

{{BLINDTABLE}}

The last two columns count the pairs found in the first 10 by that arm and not by word search, and the other way round. Only the chosen arm counts for the verdict.

Ranks of the chosen arm against word search: better for {{BETTER}} pairs, worse for {{LOWER}}, equal for {{EQUAL}}.

## Development set: Mathlib v4.34.0, 189 pairs, 181 evaluated

{{DEVTABLE}}

The arm was chosen here, by the third column, and written to `CHOICE.json` 54 seconds before the blind set was scored.

Word search does much better on the blind set than on the development set (69.6% against 51.4%), so the newer deprecations are easier for it.

## Checks

- Word search gave the numbers of the plan (41/75/93/125/135) on both machines.
- An independent script (`scripts/check_scores.py`) computed every rank again on the processor: word search with the plan's own code, the models from the stored vectors. On the blind set all ranks are identical. On the development set the counts in the first 10 are identical, and 13 ranks differ by less than 0.1%, because of rounding between card and processor.
- Texts cut at 512 tokens: 174 of 217,933 statements (0.08%), no query.
- Fine-tuning: loss on held-out pairs 0.510 before, 0.107 at half, 0.096 at the end, so no sign of overfitting.

## What departed from the plan

- The blind set has 137 pairs and not about 180; 112 could be evaluated, above the minimum of 80.
- The first machine's graphics driver hung at about 9:57 and the machine was deleted. One `nvidia-smi` call of this test was stuck in the driver; whether the repeated calls caused the hang is not known. The run continued on another card (RTX 3090 Ti in place of RTX 3080 Ti), from the saved fine-tuning state at step 288 of 576. The 0.6B vectors were made again. See the dated note in `AMENDMENT.md`.
- The short trial of stage 2 was done on the first card only.
- There are {{NWINS}} wins and {{NLOSSES}} loss to show, not 10 and 10. All are below, with {{NWORSE}} more pairs where the chosen arm ranks the replacement lower.
- Stage 6 (the two Lean repositories) did not run, because it was only for a success.

Remarks, all inside the rules: 8 of the 18,491 training pairs have a text equal to a statement of the test sets (the plan removes by key, not by text). In 2 of the 112 blind pairs the old and the new theorem have the same key, so no method can find them; they count as not found for everybody. The reader gives the same key to some theorems with equal short names, so 3 of the 112 pairs repeat another one; counted once each, the numbers are 78 and 85 of 109, a difference of 6.4 points, and the verdict is the same.

Card time: about {{HOURS}} hours, trials included.

## Wins: found in the first 10 by the chosen arm, not by word search

{{WINS}}

## Losses: found in the first 10 by word search, not by the chosen arm

{{LOSSES}}

## Ranked lower by the chosen arm, without changing side of rank 10

{{WORSE}}
