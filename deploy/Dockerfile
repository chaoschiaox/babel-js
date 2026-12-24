# Reproducible verification & deployment container for babel-js
FROM rust:1.85-bookworm AS verifier

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates curl git z3 clang nodejs wget apt-transport-https \
    && rm -rf /var/lib/apt/lists/*

# Install Lean 4.16.0 via elan for kernel checking of docs/verification-plan/**/*.lean & babel-js-lean
RUN curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | \
    sh -s -- -y --default-toolchain leanprover/lean4:v4.16.0
ENV PATH="/root/.elan/bin:${PATH}"

WORKDIR /workspace
COPY . .

RUN make build && make test && make verify
CMD ["./build/artifacts/babel-js", "verify-all"]
