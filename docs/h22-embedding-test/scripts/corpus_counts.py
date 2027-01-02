"""Counts only, no scores: statements, lengths in tokens, and the two sources of training pairs."""
import collections, hashlib, json, sys, time
from pathlib import Path
sys.path.insert(0, "/home/consilean/consilean")
from consilean.ingest.declarations import load_declarations
from transformers import AutoTokenizer

B = Path("/home/consilean"); J = B / "job"; norm = lambda s: " ".join(s.split())
tok = AutoTokenizer.from_pretrained(B / "models/Qwen3-Embedding-0.6B")
decls = {v: load_declarations(B / "mathlib" / v, namespace="Mathlib") for v in ("v4.28.0", "v4.34.0", "v4.37.1")}
texts = {v: {norm(d.raw_sig) for d in D} for v, D in decls.items()}
info = {v: {"declarations": len(D), "distinct_statements": len(texts[v]), "distinct_keys": len({d.module + "." + d.name for d in D}), "empty": sum(not norm(d.raw_sig) for d in D)} for v, D in decls.items()}
every = sorted(texts["v4.34.0"] | texts["v4.37.1"])
t = time.time(); lens = [len(x) for x in tok(every, add_special_tokens=True)["input_ids"]]; lens.sort()
info["to_embed"] = {"distinct": len(every), "only_in_v4.37.1": len(texts["v4.37.1"] - texts["v4.34.0"]), "tokens_cut_512": sum(min(n, 512) for n in lens), "over_512": sum(n > 512 for n in lens),
    "over_256": sum(n > 256 for n in lens), "median": lens[len(lens) // 2], "p99": lens[int(len(lens) * .99)], "max": lens[-1], "tokenizer_seconds": round(time.time() - t)}
held = {k for f in (B / "consilean/docs/generated/sprint2-ground-truth.json", J / "blind-set.json") for p in json.load(open(f))["pairs"] for k in (p["old"], p["new"])}
def by_key(D):
    m = collections.defaultdict(list)
    for d in D: m[d.module + "." + d.name].append(d)
    return m
a, b = by_key(decls["v4.28.0"]), by_key(decls["v4.34.0"])
one = [k for k in a if k in b and len(a[k]) == len(b[k]) == 1 and norm(a[k][0].raw_sig) != norm(b[k][0].raw_sig)]
info["source_1"] = {"keys_in_both": sum(k in b for k in a), "single_in_both_and_changed": len(one), "after_held_out_keys_removed": sum(k not in held for k in one)}
info["source_2"] = {"with_docstring_and_statement": sum(bool(norm(d.raw_doc)) and bool(norm(d.raw_sig)) for d in decls["v4.34.0"]), "after_held_out_keys_removed": sum(bool(norm(d.raw_doc)) and bool(norm(d.raw_sig)) and d.module + "." + d.name not in held for d in decls["v4.34.0"])}
for name, f, v in (("development", B / "consilean/docs/generated/sprint2-ground-truth.json", "v4.34.0"), ("blind", J / "blind-set.json", "v4.37.1")):
    m = by_key(decls[v]); P = json.load(open(f))["pairs"]
    info[name] = {"pairs": len(P), "both_sides_found": sum(p["old"] in m and p["new"] in m for p in P), "sides_with_several_declarations": sum(len(m.get(p[s], [])) > 1 for p in P for s in ("old", "new"))}
(J / "corpus-counts.json").write_text(json.dumps(info, indent=1)); print(json.dumps(info, indent=1))
