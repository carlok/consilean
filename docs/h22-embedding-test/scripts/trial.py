"""trial.py ARM (A or C): stage 2. 2,000 random statements: NaN, self-similarity, stop and resume, speed, peak card memory. Scores nothing."""
import random, sys, time
import numpy as np
from lib import *

arm = sys.argv[1]; BUDGET = {"A": 32768, "C": 12288}[arm]; docs = documents(); queries()
if paused(): leave()
import torch
say("trial", arm, "card:", card()); t = time.time(); tok, model = load_model(arm); load = time.time() - t
# the example of the model card
q = [f"Instruct: Given a web search query, retrieve relevant passages that answer the query\nQuery:{x}" for x in ("What is the capital of China?", "Explain gravity")]
d = ["The capital of China is Beijing.", "Gravity is a force that attracts two bodies towards each other. It gives weight to physical objects and is responsible for the movement of planets around the sun."]
v = pool(model, tok(q + d, padding=True, return_tensors="pt").to(DEV)).detach(); example = (v[:2] @ v[2:].T).tolist()
card_says = {"A": [[0.7646, 0.1414], [0.1355, 0.6000]], "C": [[0.7534, 0.1147], [0.0320, 0.6258]]}[arm]

texts = random.Random(0).sample(docs, 2000); order, n = sorted_by_length(tok, texts); S = [texts[i] for i in order]; tokens = int(np.minimum(n, MAX).sum())
def leave_if_paused(got):
    if paused(): leave()
encode(tok, model, S[:200], BUDGET); torch.cuda.reset_peak_memory_stats(); t = time.time(); one = encode(tok, model, S, BUDGET, before=leave_if_paused); seconds = time.time() - t; peak = torch.cuda.max_memory_allocated() / 2**20

class Stop(Exception): pass
kept = []
def stop(got):
    if sum(map(len, got)) >= 900: kept.append(np.concatenate(got)); raise Stop
try: encode(tok, model, S, BUDGET, before=stop)
except Stop: pass
resumed = encode(tok, model, S, BUDGET, rows=kept[0])
other = encode(tok, model, S, BUDGET // 3)  # other batches, so other padding
unit = lambda x: x.astype(np.float32) / np.linalg.norm(x.astype(np.float32), axis=1, keepdims=True)
itself = (unit(one) * unit(other)).sum(1); near = unit(one) @ unit(other).T; np.fill_diagonal(near, -1)
r = {"arm": arm, "example": [[round(x, 4) for x in y] for y in example], "model_card_says": card_says, "largest_difference_from_model_card": round(float(np.abs(np.array(example) - card_says).max()), 4),
     "statements": len(S), "tokens": tokens, "seconds": round(seconds, 1), "tokens_per_second": round(tokens / seconds), "load_seconds": round(load, 1), "peak_card_MB": round(peak), "nan": int((~np.isfinite(one)).sum()),
     "similarity_with_itself_same_vector": [float((unit(one) ** 2).sum(1).min()), float((unit(one) ** 2).sum(1).max())], "similarity_with_itself_in_other_batches": {"min": float(itself.min()), "median": float(np.median(itself))},
     "itself_is_the_nearest": int((itself >= near.max(1)).sum()), "stopped_after": len(kept[0]), "resumed_is_identical": bool(np.array_equal(one, resumed))}
write(JOB / f"trial-{arm}.json", r); say(json.dumps(r))
