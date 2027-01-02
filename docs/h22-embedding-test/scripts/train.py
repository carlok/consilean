"""Arm B: LoRA on the 0.6B model with the rules of AMENDMENT.md. Resumes from its checkpoint, leaves the card on PAUSE.
train.py            the real run
train.py trial N    N steps for timing only, nothing is kept"""
import math, random, sys, time
import numpy as np
from lib import *

TEMP, RANK, ALPHA, LR, WD, BATCH, EPOCHS, LEN = 0.05, 16, 32, 1e-4, 0.01, 64, 2, 256
trial = int(sys.argv[2]) if sys.argv[1:2] == ["trial"] else 0
CKPT = VEC / "train-checkpoint.pt"; DATA = VEC / "training-pairs.json"; LOG = OUT / "training.json"
if ADAPTER.exists() and not trial: sys.exit(0)

def build():
    old, new = declarations("v4.28.0"), declarations("v4.34.0"); a, b = index(old), index(new)
    held = {k for s in SETS for p in pairs(s) for k in (p["old"], p["new"])}
    one = [(norm(old[a[k][0]].raw_sig), norm(new[b[k][0]].raw_sig)) for k in sorted(a) if k in b and k not in held and len(a[k]) == len(b[k]) == 1]
    one = [p for p in one if p[0] != p[1]]
    two = [(norm(d.raw_doc), norm(d.raw_sig)) for d in new if key(d) not in held and norm(d.raw_doc) and norm(d.raw_sig)]
    rng = random.Random(0); pick = rng.sample(two, min(len(two), 2 * len(one))); every = one + pick; rng.shuffle(every); cut = round(len(every) * .05)
    tested = {p[s] for name in SETS for p in pairs(name) for s in ("old_statement", "new_statement")}
    counts = {"source_1": len(one), "source_2_available": len(two), "source_2": len(pick), "held_out": cut, "training": len(every) - cut,
              "pairs_with_a_text_equal_to_a_test_statement": sum(q in tested or d in tested for q, d in every)}
    write(OUT / "training-counts.json", counts); write(DATA, {"training": every[cut:], "held_out": every[:cut]}); say(counts)

if not DATA.exists(): build()
data = json.load(open(DATA)); T, H = data["training"], data["held_out"]
if json.load(open(OUT / "training-counts.json"))["source_1"] < 1000: write(OUT / "B-skipped.json", {"why": "source 1 has fewer than 1,000 pairs"}); sys.exit(0)
if paused(): leave()
import torch
from peft import LoraConfig, get_peft_model, get_peft_model_state_dict, set_peft_model_state_dict
say("train: card", card()); tok, model = load_model("B"); torch.manual_seed(0)
model = get_peft_model(model, LoraConfig(r=RANK, lora_alpha=ALPHA, lora_dropout=0.0, bias="none", target_modules=["q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj"]))
model.enable_input_require_grads(); model.base_model.model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False}); model.train()
params = [p for p in model.parameters() if p.requires_grad]; opt = torch.optim.AdamW(params, lr=LR, weight_decay=WD)
per = len(T) // BATCH; total = per * EPOCHS; warm = max(1, round(total * .1)); step, used, log = 0, 0.0, []
rate = lambda s: LR * (min(1, (s + 1) / warm) if s < warm else (total - s) / (total - warm))
if CKPT.exists() and not trial:
    c = torch.load(CKPT, map_location=DEV, weights_only=True); set_peft_model_state_dict(model, c["lora"]); opt.load_state_dict(c["opt"]); step, used, log = c["step"], c["used"], c["log"]; say("resumed at step", step)

def loss_of(chunk):
    side = lambda texts: pool(model, tok(texts, truncation=True, max_length=LEN, padding=True, return_tensors="pt").to(DEV))
    q, d = side([query(a) for a, _ in chunk]), side([b for _, b in chunk]); s = q @ d.T / TEMP
    same = torch.tensor([[i != j and chunk[i][1] == chunk[j][1] for j in range(len(chunk))] for i in range(len(chunk))], device=DEV)
    s = s.masked_fill(same, float("-inf")); y = torch.arange(len(chunk), device=DEV)
    return torch.nn.functional.cross_entropy(s, y), (s.argmax(1) == y).float().mean()

def held():
    model.eval(); got = []
    with torch.no_grad():
        for i in range(0, len(H) - BATCH + 1, BATCH): l, a = loss_of(H[i:i + BATCH]); got.append((l.item(), a.item()))
    model.train(); return {"held_out_loss": float(np.mean([g[0] for g in got])), "held_out_first_in_batch": float(np.mean([g[1] for g in got]))}

def save(): 
    tmp = CKPT.with_suffix(".tmp"); torch.save({"lora": get_peft_model_state_dict(model), "opt": opt.state_dict(), "step": step, "used": used + time.time() - begun, "log": log}, tmp); os.replace(tmp, CKPT)

begun = saved = time.time()
if step == 0 and not trial: log.append({"step": 0, **held()}); say(log[-1])
order = {e: random.Random(1000 + e).sample(range(len(T)), len(T)) for e in range(EPOCHS)}; recent = []
while step < (trial or total):
    if paused():
        if not trial: save()
        leave()
    if used + time.time() - begun > 3 * 3600: say("three hours are over"); log.append({"step": step, "stopped": "three hours"}); break
    e, i = divmod(step, per); chunk = [T[j] for j in order[e][i * BATCH:(i + 1) * BATCH]]
    for g in opt.param_groups: g["lr"] = rate(step)
    loss, _ = loss_of(chunk); opt.zero_grad(); loss.backward(); opt.step(); step += 1; recent.append(loss.item())
    if not math.isfinite(recent[-1]): raise SystemExit("the loss is not a number")
    if step % 25 == 0 or step == trial:
        log.append({"step": step, "loss": float(np.mean(recent))}); recent = []; say(log[-1], "of", total, round((time.time() - begun) / 60, 1), "min")
        write(JOB / "progress.json", {"arm": "B", "what": "training", "done": step, "of": total})
    if step % per == 0 and not trial: log.append({"step": step, **held()}); say(log[-1])
    if time.time() - saved > 600 and not trial: save(); saved = time.time()
if trial:
    write(JOB / "trial-train.json", {"steps": step, "seconds_per_step": (time.time() - begun) / step, "steps_in_all": total, "peak_card_MB": round(torch.cuda.max_memory_allocated() / 2**20)}); sys.exit(0)
tmp = OUT / "lora-B.tmp"; model.save_pretrained(str(tmp), safe_serialization=True); os.replace(tmp, ADAPTER)
write(LOG, {"minutes": round((used + time.time() - begun) / 60, 1), "steps": step, "peak_card_MB": round(torch.cuda.max_memory_allocated() / 2**20), "log": log}); CKPT.unlink(missing_ok=True); say("training finished")
