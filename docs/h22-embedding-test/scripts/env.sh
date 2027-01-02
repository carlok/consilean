# Common settings of the consilean test. Everything stays inside /home/consilean.
export BASE=/home/consilean
export JOB=$BASE/job
export VENV=$BASE/venv
export HF_HOME=$BASE/hf
export PIP_CACHE_DIR=$BASE/pipcache
export TMPDIR=$BASE/tmp
export XDG_CACHE_HOME=$BASE/cache
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 TOKENIZERS_PARALLELISM=false
export HF_HUB_DISABLE_TELEMETRY=1 HF_HUB_DISABLE_IMPLICIT_TOKEN=1 DO_NOT_TRACK=1
export HF_HUB_DOWNLOAD_MAX_WORKERS=1
export GIT_TERMINAL_PROMPT=0
mkdir -p "$TMPDIR" "$HF_HOME" "$JOB/logs" "$JOB/scripts"
