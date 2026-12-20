# Deployment & Release Verification (`deploy/`)

This directory holds reproducible packaging, post-package verification, and containerization definitions for `babel-js`.

## Contents

- [`package-release.sh`](package-release.sh) — Builds release binaries (`babel-js`, `phase0`..`phase5`), stages binaries, sample `.js` programs, Core Lean 4 proofs, and the Phase 5 JSON verification receipt under `build/dist/verified-js-compiler/`, computes `SHA256SUMS`, and writes `build/dist/verified-js-compiler-release.tar.gz`.
- [`verify-release.sh`](verify-release.sh) — Unpacks `build/dist/verified-js-compiler-release.tar.gz` into a clean temporary directory (`tmp/deploy-verify/`), verifies `SHA256SUMS`, runs the packaged `babel-js` CLI and `phase5` verification binary in isolation, and asserts `all_passed == true` in the emitted receipt.
- [`Dockerfile`](Dockerfile) — Multi-stage Linux container recipe bundling Rust, Z3, Clang++, .NET 9 SDK, Node.js, and Lean 4 (`elan`) so all three verification layers run inside one self-contained image.

## Usage

```bash
# From the repository root:
make dist           # Run deploy/package-release.sh
make deploy-check   # Package + run deploy/verify-release.sh
```
