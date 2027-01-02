"""embed.py ARM: vectors of every distinct statement and of the queries. Shards of 5,000, resumes, leaves the card within seconds on PAUSE."""
import sys, time
import numpy as np
from lib import *

arm = sys.argv[1]; folder = VEC / arm; BUDGET = {"A": 32768, "B": 32768, "C": 12288}[arm]
if (folder / "done.json").exists(): sys.exit(0)
docs, qs = documents(), queries()
if paused(): leave()
say("embed", arm, len(docs), "statements,", len(qs), "queries; card:", card())
import torch
t0 = time.time(); tok, model = load_model(arm)
if arm == "B": model = with_adapter(model)
say("model ready in", round(time.time() - t0), "s")

def job(name, texts):
    """Writes name.npy, one row for each text, in the order of `texts`."""
    final = folder / f"{name}.npy"
    if final.exists(): return
    order, n = sorted_by_length(tok, texts); parts = []
    for k in range(0, len(order), SHARD):
        f = folder / f"{name}-{k // SHARD:03d}.npy"; part = f.with_suffix(".part.npy"); parts.append(f)
        if f.exists(): continue
        def before(got):
            if paused():
                if got: write(part, np.concatenate(got))
                leave()
        t = time.time(); chunk = order[k:k + SHARD]
        v = encode(tok, model, [texts[i] for i in chunk], BUDGET, before=before, rows=np.load(part) if part.exists() else None)
        assert len(v) == len(chunk) and np.isfinite(v).all(), f"bad vectors in {f.name}"
        write(f, v); part.unlink(missing_ok=True); tokens = int(np.minimum(n[chunk], MAX).sum())
        write(JOB / "progress.json", {"arm": arm, "what": name, "done": min(k + SHARD, len(order)), "of": len(order), "tokens_per_second": round(tokens / (time.time() - t))})
        say(name, k // SHARD, len(chunk), "texts", tokens, "tokens", round(tokens / (time.time() - t)), "tokens/s")
    v = np.concatenate([np.load(f) for f in parts]); back = np.empty_like(v); back[order] = v; write(final, back)
    write(folder / f"{name}.json", {"texts": len(texts), "cut": int((n > MAX).sum()), "share_cut": float((n > MAX).mean()), "tokens": int(np.minimum(n, MAX).sum())})
    for f in parts: f.unlink()

job("queries", [query(q) for q in qs]); job("documents", docs)
info = {k: json.load(open(folder / f"{k}.json")) for k in ("queries", "documents")}
write(folder / "done.json", {**info, "peak_card_MB": round(torch.cuda.max_memory_allocated() / 2**20)}); say("embed", arm, "finished")
