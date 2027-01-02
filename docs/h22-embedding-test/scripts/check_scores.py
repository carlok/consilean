"""Independent check of the scores, on the processor: word search with the plan's own code, the arms from the stored vectors with separately written ranking. Compares every rank with the results files."""
import sys, json, re, math, collections, time
from pathlib import Path
import numpy as np
B = Path("/home/consilean"); J = B / "job"; sys.path.insert(0, str(B / "consilean"))
src = (J / "scripts/stage0_word_search.py").read_text()
plan_tokens = src[src.index("def toks"):src.index("D = load")]; plan_search = src[src.index("D = load"):src.index("P = json.load")]
docs = json.load(open(B / "vectors/documents.json")); qs = json.load(open(B / "vectors/queries.json")); at = {t: i for i, t in enumerate(docs)}; qat = {t: i for i, t in enumerate(qs)}; flat = lambda s: " ".join(s.split())
def positions(score):  # rank of every entry: 1 + number of strictly better ones
    s = np.sort(score); return 1 + len(s) - np.searchsorted(s, score, side="right")
bad = 0
for name, tag, pairs in (("development", "v4.34.0", B / "consilean/docs/generated/sprint2-ground-truth.json"), ("blind", "v4.37.1", J / "blind-set.json")):
    g = {}; exec("import sys, json, re, math, collections\nfrom pathlib import Path\nfrom consilean.ingest.declarations import load_declarations\n" + plan_tokens + plan_search.replace("sys.argv[1]", repr(str(B / "mathlib" / tag))), g)
    D, N, L, post, idx, avg, toks = (g[k] for k in ("D", "N", "L", "post", "idx", "avg", "toks")); place = np.array([at[flat(d.raw_sig)] for d in D])
    use = [p for p in json.load(open(pairs))["pairs"] if idx.get(p["old"]) and idx.get(p["new"])]; q = [qat[flat(D[idx[p["old"]][0]].raw_sig)] for p in use]; sim = {}
    for a in "ABC":
        V = np.load(B / f"vectors/{a}/documents.npy", mmap_mode="r"); Q = np.load(B / f"vectors/{a}/queries.npy")[q].astype(np.float32); Q /= np.linalg.norm(Q, axis=1, keepdims=True); got = np.empty((len(use), len(docs)), np.float32)
        for k in range(0, len(V), 10000): v = V[k:k + 10000].astype(np.float32); v /= np.linalg.norm(v, axis=1, keepdims=True); got[:, k:k + 10000] = Q @ v.T
        sim[a] = got
    want = json.load(open(J / f"out/{name}-results.json")); hits = collections.Counter(); differ = collections.Counter(); far = 0
    for j, p in enumerate(use):
        o, n = idx[p["old"]], idx[p["new"]]; s = np.zeros(N)
        for w in set(toks(D[o[0]].raw_sig)):
            pl = post[w]
            if len(pl) > N * 0.2: continue
            idf = math.log(1 + (N - len(pl) + .5) / (len(pl) + .5))
            for i, f in pl: s[i] += idf * f * 2.2 / (f + 1.2 * (.25 + .75 * L[i] / avg))
        ok = np.ones(N, bool); ok[o] = False; live = np.flatnonzero(ok); where = {int(i): k for k, i in enumerate(live)}; t = [where[i] for i in n if i in where]; w = s[live]; rw = positions(w); mine = {"W": int(min(rw[i] for i in t)) if t and max(w[i] for i in t) > 0 else None}
        part = np.where(w > 0, 1 / (60 + rw), 0)
        for a in "ABC":
            r = positions(sim[a][j][place][live]); f = part + 1 / (60 + r); mine[a] = int(r[t].min()) if t else None; mine[a + "+W"] = int(1 + (f > f[t].max()).sum()) if t else None  # t is empty when old and new have the same key
        for k, r in mine.items():
            hits[k, 10] += r is not None and r <= 10; z = want["ranks"][j][k]; differ[k] += r != z
            if r != z: far = max(far, abs((r or 10**9) - (z or 10**9)) / (z or 1)); bad += (r is not None and r <= 10) != (z is not None and z <= 10)
    print(name, len(use), "evaluated; found in the first 10:", {k[0]: v for k, v in hits.items()}, "| same as the results file:", all(v == want["table"][k[0]]["recovered"]["10"] for k, v in hits.items()), "| ranks that differ:", dict(differ), "largest relative change", round(far, 4), flush=True)
print("pairs on the other side of rank 10:", bad)
