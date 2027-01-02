"""Only after a success: the 100 closest pairs between Carlo's two public Lean repositories and Mathlib v4.37.1."""
import subprocess, sys
import numpy as np
from lib import *

r = json.load(open(OUT / "blind-results.json")); target = OUT / "closest-100.json"
if r["verdict"] != "success" or target.exists(): sys.exit(0)
arm = r["chosen"][0]; mine = {}; revisions = {}
for repo in ("LeanFrontier", "diaz-modulus-lean"):
    d = BASE / "own" / repo
    if not d.exists(): subprocess.run(["git", "clone", "-q", "--depth", "1", f"https://github.com/carlok/{repo}", str(d)], check=True, timeout=600)
    revisions[repo] = subprocess.run(["git", "-C", str(d), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    for x in load_declarations(d, search_root=d):
        if norm(x.raw_sig): mine.setdefault(norm(x.raw_sig), []).append(f"{repo}: {x.module}.{x.name}")
texts = sorted(mine); say(len(texts), "own statements", revisions)
if paused(): leave()
if not (BASE / "models" / MODEL[arm]).exists(): subprocess.run([sys.executable, str(JOB / "scripts/download_models.py"), MODEL[arm]], check=True)
import torch
tok, model = load_model(arm)
if arm == "B": model = with_adapter(model)
order, n = sorted_by_length(tok, texts)
def before(got):
    if paused(): leave()
own = np.empty((len(texts), model.config.hidden_size), np.float32); own[order] = encode(tok, model, [texts[i] for i in order], 12288, before=before)
where = {}
for x in declarations("v4.37.1"): where.setdefault(norm(x.raw_sig), []).append(key(x))
docs = documents(); keep = np.array([i for i, t in enumerate(docs) if t and t in where]); V = np.load(VEC / arm / "documents.npy")[keep]; unit = lambda x: torch.nn.functional.normalize(torch.from_numpy(x).to(DEV).float(), dim=1)
q = unit(own); best = []
for i in range(0, len(V), 20000):
    s = q @ unit(V[i:i + 20000]).T
    for j in range(i, min(i + 20000, len(V))):
        if docs[keep[j]] in mine: s[texts.index(docs[keep[j]]), j - i] = -2  # identical text
    v, k = s.flatten().topk(min(400, s.numel())); best += [(float(a), int(b) // s.shape[1], i + int(b) % s.shape[1]) for a, b in zip(v, k)]
best.sort(key=lambda t: (-t[0], t[1], t[2])); best = [(s, texts[a], docs[keep[b]]) for s, a, b in best if s > -2]
write(target, {"note": "Candidates for Lean to check, not claims.", "arm": arm, "revisions": revisions, "pairs": [{"similarity": round(s, 4), "own": mine[a], "mathlib": where[b][:5], "own_statement": a, "mathlib_statement": b} for s, a, b in best[:100]]})
say("closest pairs written")
