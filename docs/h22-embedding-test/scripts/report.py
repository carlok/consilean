"""Writes results.json, configuration.json and the tables of REPORT.md from the results files. Run in the home folder."""
import json
L = lambda p: json.load(open(p)); dev, bl, ch, st = L("out/development-results.json"), L("out/blind-results.json"), L("out/CHOICE.json"), L("state-all.json"); ARMS = ["W", "A", "A+W", "B", "B+W", "C", "C+W"]
TRIAL, PAUSE_TEST = 231, 180; seconds = st["card_seconds"] + TRIAL + PAUSE_TEST
NAME = {"W": "word search", "A": "A: 0.6B model", "A+W": "A + word search", "B": "B: 0.6B fine-tuned", "B+W": "B + word search", "C": "C: 4B model", "C+W": "**C + word search (chosen)**"}
pc = lambda x: f"{100 * x:.1f}%"; pt = lambda x: f"{100 * x:+.1f}"
def table(r):
    out = ["| | first 1 | first 5 | first 10 | first 50 | difference at 10, points | 95% interval | only this one | only word search |", "|---|---|---|---|---|---|---|---|---|"]
    for a in ARMS:
        t = r["table"][a]; x = t.get("against_W_at_10"); cells = [f"{t['recovered'][k]} ({pc(t['recall'][k])})" for k in ("1", "5", "10", "50")]
        out.append("| " + " | ".join([NAME[a], *cells, *([pt(x["difference"]), f"{pt(x['interval_95'][0])} to {pt(x['interval_95'][1])}", str(x["only_this"]), str(x["only_W"])] if x else ["", "", "", ""])]) + " |")
    return "\n".join(out)
k = ch["arm"]; I = 10**9; w = lambda r: r["W"] or I; c = lambda r: r[k] or I; R = bl["ranks"]; show = lambda v: "not found" if v is None else str(v)
def pair(r): return f"- `{r['old']}` → `{r['new']}`\n  word search: {show(r['W'])}, chosen arm: {show(r[k])}\n  - old: `{r['old_statement']}`\n  - new: `{r['new_statement']}`"
wins = sorted((r for r in R if c(r) <= 10 < w(r)), key=lambda r: c(r) - w(r)); losses = [r for r in R if w(r) <= 10 < c(r)]; worse = sorted((r for r in R if c(r) > w(r) and r not in losses), key=lambda r: -c(r) / w(r))[:10 - len(losses)]
json.dump({"hypothesis": "H22", "verdict": bl["verdict"], "chosen_arm": k, "rule": "success: recall@10 at least 0.15 above word search and the 95% interval above 0, on the blind set",
           "recall_at_10": {"word_search": bl["table"]["W"]["recall"]["10"], "chosen_arm": bl["table"][k]["recall"]["10"], **bl["table"][k]["against_W_at_10"]}, "choice": ch,
           **{n: {x: r[x] for x in ("corpus", "declarations", "pairs", "evaluated", "missing", "scored_at_utc", "table")} for n, r in (("development", dev), ("blind", bl))},
           "card_hours": round(seconds / 3600, 2), "card_seconds": {"stages": st["card_seconds"], "trial": TRIAL, "pause_test_about": PAUSE_TEST}, "stages": st["done"]}, open("results.json", "w"), indent=1)
json.dump({"models": L("models.json"), "mathlib": {"v4.28.0": "8f9d9cff6bd728b17a24e163c9402775d9e6a365", "v4.34.0": "5ed2965256430c3649e86755f9576b54eca72435", "v4.37.1": "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"}, "consilean": "0bea1fe78338eefacc2942e517c1bcb682d14d6a",
           "embedding": {"task": "Given a Lean 4 theorem statement, retrieve statements that express the same fact", "max_tokens": 512, "pooling": "last token, left padding", "weights": "bfloat16", "stored": "float16", "tokens_in_a_batch": {"A": 32768, "B": 32768, "C": 12288}}, "fusion_constant": 60,
           "fine_tuning": {"rank": 16, "alpha": 32, "learning_rate": 1e-4, "weight_decay": 0.01, "warm_up": 0.1, "batch": 64, "epochs": 2, "temperature": 0.05, "max_tokens": 256, "seed": 0}, "bootstrap": {"resamples": 10000, "seed": 0}, "card": {"first machine": "RTX 3080 Ti", "second machine": "RTX 3090 Ti"}}, open("configuration.json", "w"), indent=1)
text = open("scripts/report-text.md").read()
for a, b in {"DEVTABLE": table(dev), "BLINDTABLE": table(bl), "WINS": "\n".join(map(pair, wins)), "LOSSES": "\n".join(map(pair, losses)), "WORSE": "\n".join(map(pair, worse)), "NWINS": str(len(wins)), "NLOSSES": str(len(losses)), "NWORSE": str(len(worse)), "HOURS": f"{seconds / 3600:.1f}",
             "BETTER": str(sum(c(r) < w(r) for r in R)), "LOWER": str(sum(c(r) > w(r) for r in R)), "EQUAL": str(sum(c(r) == w(r) for r in R)), "NEAR": str(sum(w(r) <= 16 for r in wins))}.items(): text = text.replace("{{" + a + "}}", b)
assert "{{" not in text; open("REPORT.md", "w").write(text); print(len(wins), len(losses), len(worse), round(seconds / 3600, 2))
