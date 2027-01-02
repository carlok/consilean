"""Downloads the two models anonymously at the revision that is current now, safetensors only, and records the revisions."""
import json, sys
from pathlib import Path
from huggingface_hub import HfApi, snapshot_download

out = Path("/home/consilean/job/models.json")
done = json.loads(out.read_text()) if out.exists() else {}
for name in sys.argv[1:]:
    repo = f"Qwen/{name}"
    if repo not in done:
        done[repo] = HfApi(token=False).model_info(repo, token=False).sha
        out.write_text(json.dumps(done, indent=1))
    path = snapshot_download(repo, revision=done[repo], token=False, max_workers=1, local_dir=f"/home/consilean/models/{name}",
                             allow_patterns=["*.safetensors", "*.json", "*.txt", "README.md", "LICENSE"])
    files = {p.name: p.stat().st_size for p in Path(path).glob("*.safetensors")}
    print(repo, done[repo], files, flush=True)
print("models finished", flush=True)
