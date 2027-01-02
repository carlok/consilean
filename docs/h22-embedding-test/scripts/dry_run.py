"""Tests the code without the card: CONSILEAN_TEST=folder dry_run.py STEP. Uses no blind pair."""
import sys, time
import numpy as np
from lib import *
assert TEST; step = sys.argv[1]
if step == "fake":  # random vectors, in which the partner of every third pair is put close to the old statement
    P = json.load(open(SETS["development"][1]))["pairs"]; write(SETS["blind"][1], {"pairs": P[:95]}); docs, qs = documents(), queries(); rng = np.random.default_rng(1)
    for arm, dim in (("A", 64), ("C", 96)):
        V = rng.normal(size=(len(docs), dim)).astype(np.float32); V /= np.linalg.norm(V, axis=1, keepdims=True); Q = rng.normal(size=(len(qs), dim)).astype(np.float32); at = {t: i for i, t in enumerate(docs)}; qa = {t: i for i, t in enumerate(qs)}
        D = declarations("v4.34.0"); m = index(D); n = 0
        for j, p in enumerate(P):
            if m.get(p["old"]) and m.get(p["new"]) and j % 3 == 0: Q[qa[norm(D[m[p["old"]][0]].raw_sig)]] = V[at[norm(D[m[p["new"]][0]].raw_sig)]]; n += 1
        write(VEC / arm / "documents.npy", V.astype(np.float16)); write(VEC / arm / "queries.npy", Q.astype(np.float16)); write(VEC / arm / "done.json", {}); print(arm, n, "planted", flush=True)
if step == "ranks":
    s = np.array([5., 3., 3., 1., 0., 9.]); f = np.array([1, 1, 1, 1, 0, 0], bool); print(ranks(s, f)); assert ranks(s, f).tolist()[:4] == [1, 2, 2, 4]; print(batches([1, 2, 3, 3, 9], 9))
if step == "model":  # the example of the model card on the processor, and padding
    import torch
    tok, model = load_model("A"); t = time.time(); q = [f"Instruct: Given a web search query, retrieve relevant passages that answer the query\nQuery:{x}" for x in ("What is the capital of China?", "Explain gravity")]
    d = ["The capital of China is Beijing.", "Gravity is a force that attracts two bodies towards each other. It gives weight to physical objects and is responsible for the movement of planets around the sun."]
    with torch.inference_mode(): v = pool(model, tok(q + d, padding=True, return_tensors="pt"))
    print("example", (v[:2] @ v[2:].T).tolist(), "card says [[0.7646, 0.1414], [0.1355, 0.6000]]", round(time.time() - t), "s", flush=True)
    a = encode(tok, model, sorted(["x = y", "(a b : ℕ) : a + b = b + a", ""], key=lambda s: len(tok(s)["input_ids"])), 64); print(a.shape, a.dtype, np.isfinite(a).all())
