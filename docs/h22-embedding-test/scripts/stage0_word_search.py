import sys, json, re, math, collections
from pathlib import Path
sys.path.insert(0, ".")
from consilean.ingest.declarations import load_declarations

def toks(s):
    out = []
    for w in re.findall(r"[^\W\d_][\w'₀-₉]*(?:\.[\w']+)*|[^\s\w(){}\[\],:.]", s):
        out.append(w)
        p = re.findall(r"[A-Z]?[a-z]+|[A-Z]+(?![a-z])", w)
        if len(p) > 1:
            out += [x.lower() for x in p]
    return out

D = load_declarations(Path(sys.argv[1]), namespace="Mathlib")
N = len(D); L = [0] * N
post = collections.defaultdict(list); idx = collections.defaultdict(list)
for i, d in enumerate(D):
    c = collections.Counter(toks(d.raw_sig)); L[i] = sum(c.values())
    for w, f in c.items(): post[w].append((i, f))
    idx[d.module + "." + d.name].append(i)
avg = sum(L) / N
P = json.load(open("docs/generated/sprint2-ground-truth.json"))["pairs"]
ranks, missing = [], 0
for p in P:
    o, n = idx.get(p["old"]), idx.get(p["new"])
    if not o or not n: missing += 1; continue
    s = collections.defaultdict(float)
    for w in set(toks(D[o[0]].raw_sig)):
        pl = post[w]
        if len(pl) > N * 0.2: continue
        idf = math.log(1 + (N - len(pl) + .5) / (len(pl) + .5))
        for i, f in pl:
            s[i] += idf * f * 2.2 / (f + 1.2 * (.25 + .75 * L[i] / avg))
    for i in o: s.pop(i, None)
    best = max(s.get(i, 0) for i in n)
    ranks.append(1 + sum(v > best for v in s.values()) if best > 0 else 10**9)
print(N, "declarations;", len(ranks), "evaluated;", missing, "missing")
for k in (1, 5, 10, 50, 100):
    print(k, sum(r <= k for r in ranks), round(sum(r <= k for r in ranks) / len(ranks), 3))
