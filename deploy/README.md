# Deployment & Release Verification (`deploy/`)

This directory holds reproducible packaging, post-package verification, and containerization definitions for `babel-js`.

## Contents

- [`package-release.sh`](package-release.sh) — Stages release binaries (`babel-js`, `phase0`..`phase6`), sample `.js` programs, all 22 standalone Core Lean 4 proof modules + the `babel-js-lean` Rattle meta-verification package, and Phase 5/6 JSON verification receipts under `build/dist/verified-js-compiler/`, computes `SHA256SUMS`, and writes `build/dist/verified-js-compiler-release.tar.gz`.
- [`verify-release.sh`](verify-release.sh) — Unpacks `build/dist/verified-js-compiler-release.tar.gz` into a clean temporary directory (`tmp/deploy-verify/`), verifies `SHA256SUMS`, and gates byte-for-byte source equality (`cmp -s`) across all four directions (`JS -> C++20 -> JS`, `C++20 -> JS -> C++20`, `JS -> C# 13 -> JS`, and `C# 13 -> JS -> C# 13`) on every packaged sample file.
- [`Dockerfile`](Dockerfile) — Multi-stage Linux container recipe bundling Rust, Z3, Clang++, Node.js, and Lean `4.16.0` (`elan`) so the verification gates run inside one self-contained image.

## Usage

```bash
# From the repository root:
make dist           # Run deploy/package-release.sh
make deploy-check   # Package + run deploy/verify-release.sh
```
