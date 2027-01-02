"""The blind set: deprecations of Mathlib v4.37.1 with a "since" date after 2026-09-14.
Built by consilean's own Sprint 2 code, with its exclusions. Nothing is scored here."""
import hashlib, json, sys
from pathlib import Path
sys.path.insert(0, "/home/consilean/consilean")
from consilean.replay.ground_truth import collect_ground_truth

CUT = "2026-09-14"
root, out = Path(sys.argv[1]), Path(sys.argv[2])
full = collect_ground_truth(root)
pairs = [p for p in full["pairs"] if (p["since"] or "") > CUT]
dev = json.load(open("/home/consilean/consilean/docs/generated/sprint2-ground-truth.json"))["pairs"]
dev_keys = {k for p in dev for k in (p["old"], p["new"])}
payload = json.dumps(pairs, sort_keys=True, ensure_ascii=False)
info = {
    "count": len(pairs), "sha256": hashlib.sha256(payload.encode()).hexdigest(), "since_after": CUT,
    "since_first": min((p["since"] for p in pairs), default=None), "since_last": max((p["since"] for p in pairs), default=None),
    "corpus": "Mathlib", "tag": "v4.37.1", "revision": (root / ".done").read_text().strip(),
    "whole_release": {k: v for k, v in full.items() if k not in ("pairs", "sha256")},
    "without_date_left_out": sum(p["since"] is None for p in full["pairs"]),
    "distinct_old": len({p["old"] for p in pairs}),
    "pairs_with_old_key_in_development": sum(p["old"] in {q["old"] for q in dev} for p in pairs),
    "pairs_with_any_key_in_development": sum(p["old"] in dev_keys or p["new"] in dev_keys for p in pairs),
}
tmp = out.with_suffix(".tmp")
tmp.write_text(json.dumps({"pairs": pairs, **info}, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
tmp.rename(out)
print(json.dumps(info, indent=1))
