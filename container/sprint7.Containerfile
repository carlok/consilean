# Sprint 7: Lean v4.37.1, Python 3.12, and the locked test dependencies.
# Build and run through container/sprint7.sh.
#
# The release tarball is checked against the sha256 GitHub publishes for it.
# No Mathlib inside: it is a Podman volume, filled once by the `fetch` stage and
# mounted read-only afterwards. Only the build and that fetch have network.

FROM docker.io/library/debian:bookworm-slim AS fetch
ARG TARGETARCH
ARG LEAN_VERSION=4.37.1
ARG LEAN_SHA256_ARM64=58a922df91f3ffb084639f0cacc2cf370716c520a41d26c2a4da7e22fc31078f
ARG LEAN_SHA256_AMD64=dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1
RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates curl git zstd \
    && rm -rf /var/lib/apt/lists/*
RUN set -eu; \
    case "$TARGETARCH" in \
      arm64) asset="lean-${LEAN_VERSION}-linux_aarch64"; sum="$LEAN_SHA256_ARM64" ;; \
      amd64) asset="lean-${LEAN_VERSION}-linux"; sum="$LEAN_SHA256_AMD64" ;; \
      *) echo "unsupported arch: $TARGETARCH" >&2; exit 1 ;; \
    esac; \
    curl -fsSL -o /tmp/lean.tar.zst \
      "https://github.com/leanprover/lean4/releases/download/v${LEAN_VERSION}/${asset}.tar.zst"; \
    echo "${sum}  /tmp/lean.tar.zst" | sha256sum -c -; \
    mkdir -p /opt/lean; \
    tar --zstd -xf /tmp/lean.tar.zst -C /opt/lean --strip-components=1; \
    rm /tmp/lean.tar.zst
ENV PATH=/opt/lean/bin:/usr/local/bin:/usr/bin:/bin
COPY container/sprint7-mathlib.sh /opt/sprint7-mathlib.sh

FROM docker.io/library/debian:bookworm-slim
# git: the older tests read the pinned checkouts in corpora/cache.
RUN apt-get update && apt-get install -y --no-install-recommends git && rm -rf /var/lib/apt/lists/*
COPY --from=docker.io/library/python:3.12-slim-bookworm /usr/local /usr/local
COPY --from=ghcr.io/astral-sh/uv:0.10.4 /uv /usr/local/bin/uv
RUN /sbin/ldconfig
COPY pyproject.toml uv.lock /opt/consilean/
RUN cd /opt/consilean \
    && UV_PROJECT_ENVIRONMENT=/opt/venv UV_PYTHON_DOWNLOADS=never UV_CACHE_DIR=/tmp/uv \
       uv sync --frozen --no-install-project \
    && rm -rf /tmp/uv
COPY --from=fetch /opt/lean /opt/lean
ENV PATH=/opt/venv/bin:/opt/lean/bin:/usr/local/bin:/usr/bin:/bin
WORKDIR /src
CMD ["lean", "--version"]
