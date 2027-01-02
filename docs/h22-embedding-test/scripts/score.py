"""score.py choose   development table for all arms, then CHOICE.json
score.py blind    the blind set, once, after CHOICE.json"""
import sys, time
import numpy as np
from lib import *

ORDER = ["A", "A+W", "B", "B+W", "C", "C+W"]; KS = (1, 5, 10, 50); RRF = 60; what = sys.argv[1]
name = {"choose": "development", "blind": "blind"}[what]; target = OUT / f"{name}-results.json"
if what == "choose" and (OUT / "CHOICE.json").exists() or target.exists() and what == "blind": sys.exit(0)
if what == "blind": choice = json.load(open(OUT / "CHOICE.json"))["arm"]
arms = [a for a in "ABC" if (VEC / a / "done.json").exists()]
if paused(): leave()

tag, _ = SETS[name]; D = declarations(tag); m = index(D); P = pairs(name); row = {t: i for i, t in enumerate(documents())}; place = np.array([row[norm(d.raw_sig)] for d in D])
qrow = {t: i for i, t in enumerate(queries())}; E = [p for p in P if m.get(p["old"]) and m.get(p["new"])]; Q = [qrow[norm(D[m[p["old"]][0]].raw_sig)] for p in E]
say(name, len(P), "pairs,", len(E), "evaluated; arms", arms)

def cosines(arm):
    """Exact cosine of each query with each distinct statement, on the card, in blocks."""
    import torch
    unit = lambda x: torch.nn.functional.normalize(torch.from_numpy(np.asarray(x)).to(DEV).float(), dim=1)
    q = unit(np.load(VEC / arm / "queries.npy")[Q]); V = np.load(VEC / arm / "documents.npy", mmap_mode="r")
    return np.concatenate([(q @ unit(V[i:i + 20000]).T).cpu().numpy() for i in range(0, len(V), 20000)], axis=1)

W = WordSearch(D); C = {a: cosines(a) for a in arms}; kinds = ["W"] + [k for k in ORDER if k[0] in arms]
rank = {k: [] for k in kinds}; top = []; sims = []
for j, p in enumerate(E):
    keep = np.ones(len(D), bool); keep[m[p["old"]]] = False; new = m[p["new"]]; w = W.scores(D[m[p["old"]][0]].raw_sig); rw = ranks(w, keep & (w > 0)); lists = {"old": p["old"], "new": p["new"]}
    def add(kind, score, found):
        best = max(score[i] for i in new); ok = any(found[i] for i in new); rank[kind].append(1 + int((score[found] > best).sum()) if ok else None)
        s = np.where(found, score, -np.inf); idx = np.argpartition(-s, 50)[:50]; idx = idx[np.lexsort((idx, -s[idx]))]; lists[kind] = [[key(D[i]), round(float(s[i]), 5)] for i in idx if np.isfinite(s[i])]
    add("W", w, keep & (w > 0))
    for a in arms:
        c = C[a][j][place].astype(np.float64); add(a, c, keep); add(a + "+W", 1 / (RRF + rw) + 1 / (RRF + ranks(c, keep)), keep)
    top.append(lists)
if name == "development":
    got = [sum(r is not None and r <= k for r in rank["W"]) for k in (1, 5, 10, 50, 100)]; say("word search", got)
    if got != [41, 75, 93, 125, 135]: raise SystemExit("word search does not give the numbers of stage 0")

hit = {k: np.array([r is not None and r <= 10 for r in rank[k]]) for k in kinds}; table = {}
for k in kinds:
    table[k] = {"recovered": {n: sum(r is not None and r <= n for r in rank[k]) for n in KS}, "recall": {n: sum(r is not None and r <= n for r in rank[k]) / len(E) for n in KS}}
    if k != "W":
        d = hit[k].astype(float) - hit["W"]; pick = np.random.default_rng(0).integers(0, len(d), (10000, len(d))); lo, hi = np.percentile(d[pick].mean(1), [2.5, 97.5])
        table[k]["against_W_at_10"] = {"difference": float(d.mean()), "interval_95": [float(lo), float(hi)], "only_this": int((d > 0).sum()), "only_W": int((d < 0).sum())}
result = {"set": name, "corpus": tag, "declarations": len(D), "pairs": len(P), "evaluated": len(E), "missing": len(P) - len(E), "scored_at_utc": time.strftime("%F %T", time.gmtime()), "table": table,
          "ranks": [{"old": p["old"], "new": p["new"], "old_statement": norm(D[m[p["old"]][0]].raw_sig), "new_statement": norm(D[m[p["new"]][0]].raw_sig), **{k: rank[k][j] for k in kinds}} for j, p in enumerate(E)]}
write(OUT / f"{name}-top50.json", json.dumps(top, ensure_ascii=False))
if what == "choose":
    write(target, result); k = max((k for k in kinds if k != "W"), key=lambda k: (table[k]["recovered"][10], -ORDER.index(k)))
    write(OUT / "CHOICE.json", {"arm": k, "chosen_at_utc": result["scored_at_utc"], "rule": "highest recall@10 on the development set, ties to the first of " + ", ".join(ORDER), "recovered_at_10_of": len(E), "recovered_at_10": {a: table[a]["recovered"][10] for a in kinds}, "amendment_sha256": hashlib.sha256((JOB / "AMENDMENT.md").read_bytes()).hexdigest()})
    say("chosen", k)
else:
    t = table[choice]["against_W_at_10"]; verdict = "inconclusive" if len(E) < 80 else "success" if t["difference"] >= .15 and t["interval_95"][0] > 0 else "failure"
    write(target, {**result, "chosen": choice, "verdict": verdict}); say("blind set scored:", choice, t, verdict)
