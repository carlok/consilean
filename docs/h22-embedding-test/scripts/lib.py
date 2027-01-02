"""Shared parts of the consilean test: texts, word search, models, ranks. The rules are in AMENDMENT.md."""
import collections, hashlib, json, math, os, re, subprocess, sys, time
from pathlib import Path
import numpy as np

BASE = Path("/home/consilean"); JOB = BASE / "job"; VEC = BASE / "vectors"; OUT = JOB / "out"
sys.path.insert(0, str(BASE / "consilean"))
from consilean.ingest.declarations import load_declarations

TASK = "Given a Lean 4 theorem statement, retrieve statements that express the same fact"
MODEL = {"A": "Qwen3-Embedding-0.6B", "B": "Qwen3-Embedding-0.6B", "C": "Qwen3-Embedding-4B"}
ADAPTER = JOB / "out" / "lora-B"
SHARD, MAX = 5000, 512
SETS = {"development": ("v4.34.0", BASE / "consilean/docs/generated/sprint2-ground-truth.json"), "blind": ("v4.37.1", JOB / "blind-set.json")}
TEST = os.environ.get("CONSILEAN_TEST"); DEV = os.environ.get("CONSILEAN_DEV", "cpu") if TEST else "cuda"  # dry run of the code: processor, own folder, development pairs in place of the blind set
if TEST: VEC, OUT = Path(TEST) / "vectors", Path(TEST) / "out"; ADAPTER = OUT / "lora-B"; SETS["blind"] = ("v4.34.0", Path(TEST) / "fake-blind.json")
AGAIN = 75  # exit code: LabZero needs the card, everything is saved, run me again

norm = lambda s: " ".join(s.split())
key = lambda d: d.module + "." + d.name
query = lambda s: f"Instruct: {TASK}\nQuery:{s}"
paused = lambda: (JOB / "PAUSE").exists() or bool(TEST) and (Path(TEST) / "PAUSE").exists()
def say(*a): print(time.strftime("%F %T", time.gmtime()), *a, flush=True)
def leave(): say("PAUSE: saved, leaving the card"); sys.stdout.flush(); os._exit(AGAIN)

def write(path, data):
    path = Path(path); path.parent.mkdir(parents=True, exist_ok=True); tmp = path.with_name(path.name + ".tmp")
    if isinstance(data, np.ndarray):
        with open(tmp, "wb") as f: np.save(f, data)
    else: tmp.write_text(data if isinstance(data, str) else json.dumps(data, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    os.replace(tmp, path)

def declarations(tag): return load_declarations(BASE / "mathlib" / tag, namespace="Mathlib")
def pairs(name): return json.load(open(SETS[name][1]))["pairs"]
def index(D):
    m = collections.defaultdict(list)
    for i, d in enumerate(D): m[key(d)].append(i)
    return m

def documents():
    """All distinct statements of v4.34.0 and v4.37.1, each once, in a fixed order."""
    f = VEC / "documents.json"
    if not f.exists(): write(f, sorted({norm(d.raw_sig) for t in ("v4.34.0", "v4.37.1") for d in declarations(t)}))
    return json.load(open(f))

def queries():
    """The old statements of both sets, as the word search takes them: the first declaration with the old key."""
    f = VEC / "queries.json"
    if not f.exists():
        q = set()
        for name, (tag, _) in SETS.items():
            D = declarations(tag); m = index(D); q |= {norm(D[m[p["old"]][0]].raw_sig) for p in pairs(name) if m.get(p["old"]) and m.get(p["new"])}
        write(f, sorted(q))
    return json.load(open(f))

# --- word search: the code of the plan, as a function that returns every score ---
def toks(s):
    out = []
    for w in re.findall(r"[^\W\d_][\w'₀-₉]*(?:\.[\w']+)*|[^\s\w(){}\[\],:.]", s):
        out.append(w)
        p = re.findall(r"[A-Z]?[a-z]+|[A-Z]+(?![a-z])", w)
        if len(p) > 1: out += [x.lower() for x in p]
    return out

class WordSearch:
    def __init__(self, D):
        self.N = len(D); self.L = [0] * self.N; self.post = collections.defaultdict(list)
        for i, d in enumerate(D):
            c = collections.Counter(toks(d.raw_sig)); self.L[i] = sum(c.values())
            for w, f in c.items(): self.post[w].append((i, f))
        self.avg = sum(self.L) / self.N
    def scores(self, raw):
        N, s = self.N, collections.defaultdict(float)
        for w in set(toks(raw)):
            pl = self.post.get(w, ())
            if len(pl) > N * 0.2: continue
            idf = math.log(1 + (N - len(pl) + .5) / (len(pl) + .5))
            for i, f in pl: s[i] += idf * f * 2.2 / (f + 1.2 * (.25 + .75 * self.L[i] / self.avg))
        a = np.zeros(N)
        if s: a[np.fromiter(s.keys(), int)] = np.fromiter(s.values(), float)
        return a

def ranks(score, found):
    """1 + the number of strictly higher scores; infinite where `found` is false. Equal scores share the better rank."""
    s = np.sort(score[found]); r = np.full(len(score), np.inf)
    r[found] = 1 + len(s) - np.searchsorted(s, score[found], side="right"); return r

# --- models ---
def load_model(arm):
    """Plain reads of the safetensors files, one tensor at a time: memory-mapped files would count against the memory limit."""
    import torch
    from transformers import AutoConfig, AutoModel, AutoTokenizer
    torch.set_num_threads(1)
    d = BASE / "models" / MODEL[arm]; tok = AutoTokenizer.from_pretrained(d, padding_side="left")
    with torch.device(DEV): model = AutoModel.from_config(AutoConfig.from_pretrained(d), torch_dtype=torch.bfloat16, attn_implementation="sdpa")
    want = dict(model.named_parameters()); seen = set()
    for f in sorted(d.glob("*.safetensors")):
        with open(f, "rb") as h:
            n = int.from_bytes(h.read(8), "little"); head = json.loads(h.read(n))
            for name, t in head.items():
                if name == "__metadata__": continue
                k = name.removeprefix("model.")
                if k not in want: raise SystemExit(f"unknown tensor {name}")
                a, b = t["data_offsets"]; h.seek(8 + n + a); assert t["dtype"] == "BF16", t["dtype"]
                x = torch.frombuffer(bytearray(h.read(b - a)), dtype=torch.bfloat16).reshape(t["shape"])
                with torch.no_grad(): want[k].copy_(x)
                seen.add(k)
    if seen != set(want): raise SystemExit(f"tensors missing: {sorted(set(want) - seen)[:5]}")
    return tok, model.eval()

def with_adapter(model, path=ADAPTER):
    from peft import PeftModel
    return PeftModel.from_pretrained(model, str(path)).eval()

def pool(model, batch):
    import torch
    with torch.autocast(DEV, dtype=torch.bfloat16): h = model(**batch, use_cache=False).last_hidden_state
    return torch.nn.functional.normalize(h[:, -1].float(), dim=1)

def batches(lengths, budget):
    """Cuts a list sorted by length into batches of at most `budget` tokens, padding included."""
    out, start = [], 0
    for i in range(len(lengths)):
        if i > start and lengths[i] * (i - start + 1) > budget: out.append((start, i)); start = i
    return out + [(start, len(lengths))] if len(lengths) else out

def encode(tok, model, texts, budget, maxlen=MAX, before=lambda got: None, rows=None):
    """Vectors of `texts`, which are sorted by length. `before` runs before each batch with the rows done so far."""
    import torch
    ids = tok(texts, truncation=True, max_length=maxlen)["input_ids"]; done = 0 if rows is None else len(rows); got = [] if rows is None else [rows]
    for a, b in batches([len(x) for x in ids], budget):
        if a < done: continue
        before(got)
        batch = tok.pad({"input_ids": ids[a:b]}, padding=True, return_tensors="pt").to(DEV)
        with torch.inference_mode(): got.append(pool(model, batch).cpu().numpy().astype(np.float16))
    return np.concatenate(got)

def sorted_by_length(tok, texts):
    """Order by (length, position); lengths are cut at MAX, so the order does not depend on the batch."""
    n = np.array([min(len(x), 10**6) for x in tok(texts)["input_ids"]]); return np.lexsort((np.arange(len(n)), n)), n

def card():
    """Memory of the card, asked once by the job itself just before it loads a model; never in a loop and never with nvidia-smi
    (one hung in the driver on 2 January 2027). Leaves when somebody else is using the card."""
    if DEV != "cuda": return DEV
    import torch
    free, total = (x // 2**20 for x in torch.cuda.mem_get_info())
    if total - free > 1500: say("the card is in use:", total - free, "of", total, "MB; leaving"); sys.stdout.flush(); os._exit(AGAIN)
    return f"{total - free} of {total} MB in use"
