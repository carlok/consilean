# Lean v4.34.0 for Sprint 3 compiles. No Mathlib inside: it is mounted read-only.
#
#   podman build -f container/lean.Containerfile -t localhost/consilean-lean:v4.34.0 container
#
# The release tarball is checked against the sha256 GitHub publishes for it.
# This build is the only step with network. Compiles run with --network=none.

FROM docker.io/library/debian:bookworm-slim AS fetch
ARG TARGETARCH
ARG LEAN_VERSION=4.34.0
ARG LEAN_SHA256_ARM64=40b04fdb7fb849d3c80e10c3bbeebc7b7354b6d3f07450b9168c2149b40d2a82
ARG LEAN_SHA256_AMD64=caaa98356098c85dc0fcbbd28e1ec66f39eb6551829972b752ff20e1286b646b
RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates curl zstd \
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

FROM docker.io/library/debian:bookworm-slim
COPY --from=fetch /opt/lean /opt/lean
ENV PATH=/opt/lean/bin:/usr/bin:/bin
# The trusted fact extractor. Lean core only, no Mathlib, no network needed.
COPY checker /opt/checker
RUN cd /opt/checker \
    && HOME=/tmp lake build \
    && cp .lake/build/bin/consilean-check /opt/lean/bin/consilean-check \
    && rm -rf .lake /tmp/.cache
# No USER line. Compiles run with --userns=keep-id, so the process is the
# unprivileged rootless user, which can read the owner-only Mathlib oleans.
WORKDIR /tmp
CMD ["lean", "--version"]
