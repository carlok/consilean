"""Goes through the stages alone. run.py trial | run.py all [without-C] [after=2027-01-02T10:30, UTC]. Waits while PAUSE exists, starts a stage again after an interruption, writes state.json."""
import fcntl, shutil, sys
from lib import *

which = sys.argv[1]; lock = open(JOB / "run.lock", "w"); fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB); PY = str(BASE / "venv/bin/python"); S = JOB / "scripts"
STAGES = {"trial": [("trial-A", ["trial.py", "A"]), ("trial-C", ["trial.py", "C"]), ("trial-train", ["train.py", "trial", "25"])],
          "all": [("embed-A", ["embed.py", "A"]), ("train-B", ["train.py"]), ("embed-B", ["embed.py", "B"]), ("embed-C", ["embed.py", "C"]), ("choose", ["score.py", "choose"]), ("blind", ["score.py", "blind"]), ("closest", ["stage6.py"])]}[which]
if "without-C" in sys.argv: STAGES = [s for s in STAGES if s[0] != "embed-C"]
STATE = JOB / f"state-{which}.json"; st = json.load(open(STATE)) if STATE.exists() else {"done": {}, "card_seconds": 0}
def state(s, stage=None, **k): st.update(state=s, stage=stage, at_utc=time.strftime("%F %T", time.gmtime()), **k); write(STATE, st); say(s, stage or "", k or "")

AFTER = next((a[6:] for a in sys.argv if a.startswith("after=")), "")

def wait(stage):
    told = False
    while time.strftime("%FT%H:%M", time.gmtime()) < AFTER:
        if not told: state("waiting for the hour", stage, after=AFTER); told = True
        time.sleep(20)
    told = False
    while True:
        if not paused(): return  # PAUSE alone tells whether the card is free; the job asks for its memory once
        if not told: state("waiting for the card", stage); told = True
        time.sleep(20)

for name, cmd in STAGES:
    if name in st["done"]: continue
    if name == "embed-B" and (OUT / "B-skipped.json").exists(): st["done"][name] = "skipped"; continue
    failures = 0
    while True:
        wait(name); state("running", name); t = time.time()
        with open(JOB / "logs" / f"{name}.log", "a") as log: rc = subprocess.run([PY, str(S / cmd[0]), *cmd[1:]], stdout=log, stderr=subprocess.STDOUT, cwd=JOB).returncode
        s = time.time() - t; st["card_seconds"] += round(s)
        if rc == 0: st["done"][name] = {"seconds": round(s), "ended_utc": time.strftime("%F %T", time.gmtime())}; break
        if rc in (AGAIN, -9): say(name, "was interrupted, code", rc); time.sleep(20 if paused() else 300); continue
        failures += 1; say(name, "failed with code", rc)
        if failures == 3: state("failed", name, code=rc); sys.exit(1)
        time.sleep(60)
    if name == "embed-C": shutil.rmtree(BASE / "models" / MODEL["C"], ignore_errors=True); say("4B model deleted")
state("finished")
