# Claude Code Project Rules (`babel-js`)

## Project Overview

`babel-js` is a formally verified compiler converting a statically typed JavaScript subset to **freestanding C++20**, **C# 13 (.NET 9)**, and **native executables** via a structured intermediate representation (**`JS-MIR`**). Every optimization pass and lowering rule is backed by Core Lean 4 metatheory (`0 sorry`s), live Z3 SMT translation validation, and 4-way differential execution (`Node.js` ↔ `JS-MIR` ↔ `Clang++` ↔ `.NET 9`).

## Core Principles

1. **Ground Truth First** — Never claim a proof checker, compiler, or test ran unless it actually executed; document host vs. CI verification transparently.
2. **Semantic Preservation** — Optimizations must preserve observable return values, stdout traces, and deterministic trap behavior (including IEEE-754 `-0.0` / `NaN` and `ToInt32` bitwise rules).
3. **Zero `sorry` & Non-Vacuity** — Lean 4 files must contain zero `sorry` placeholders, and Z3 SMT checks must be paired with `NonVacuousProgress` and adversarial compiler mutants (`SAT` witnesses).
4. **Dual-Agent A/B Verification** — Every formal verification phase (`Phase 0`–`Phase 6`) is verified by a two-team A/B protocol (`Team A`: True-Positive & Precondition-`SAT` Non-Vacuity Prover vs. `Team B`: False-Negative Red-Team Adversary; enforced in `sources/src/verify/ab_duel.rs` and via `14` independent `fable` A/B Lean 4 proof modules in `docs/verification-plan/ab-duel/`).
5. **`#![forbid(unsafe_code)]` Executable Rust** — Every compiler and bijective round-trip phase (`phase0`..`phase6`, `babel-js`, and isolated `babel_js_roundtrip_verify`) is implemented in safe Rust under `sources/`.
6. **Mandatory `JS <=> C++20` & `JS <=> C# 13` Source Byte-Identity Gates** — Every conversion direction (`JS -> C++20 -> JS`, `C++20 -> JS -> C++20`, `JS -> C# 13 -> JS`, and `C# 13 -> JS -> C# 13`) MUST preserve exact original source bytes (`[u8] == [u8]`, including BOM, CRLF/LF, comments, indentation, and IEEE-754 `-0.0` spellings), enforced by converter self-gates, isolated `VerifierDoor`, `make verify`, CI, and `make deploy-check`.

## Languages and Tools

- **Rust** — Compiler, `JS-MIR` interpreter, optimizer, C++20/C# 13 emitters, and Z3 verifier (`sources/`)
- **Lean 4** — Universal inductive metatheory (`Init` + `Std.Tactic.BVDecide` in `docs/verification-plan/`)
- **Z3** — Live bit-precise `QF_FPBV` / `QF_BV` / Floyd-Hoare translation validation
- **Clang++ / .NET SDK / Node.js** — Live 4-way compilation and behavioral refinement oracles
- **English Only** — All documentation, comments, diagnostics, and commit messages in English

## Code Standards

### Rust Code (`sources/`)
- Enforce `#![forbid(unsafe_code)]`
- Run `cargo fmt --check` and `cargo clippy --all-targets -- -D warnings` with zero warnings
- Document public modules and APIs with `///` / `//!`
- Include unit tests, `proptest` property-based tests, Z3 SMT checks, and 4-way integration tests
- No `TODO` placeholder comments in committed code

### Lean 4 Proofs (`docs/verification-plan/`)
- Zero `sorry` placeholders in committed `.lean` files (`make verify` enforces `! grep -w sorry`)
- Self-contained Core Lean 4 (`Init` and `Std.Tactic.BVDecide` only — no unconfigured external imports; never derive `DecidableEq` on `Float` or use `rfl` on opaque `Float` FFI ops)
- Prove counterexample refutation theorems (`∃ x, ... ≠ ...`) for intentionally buggy demos instead of leaving `sorry`

### File Organization

```text
babel-js/
├── sources/                 # Cargo package (`verified_js_compiler`)
│   ├── build.rs             # Build directory setup (std-only)
│   ├── Cargo.toml
│   ├── roundtrip-verify/    # Zero-shared-code `Door::exchange` verifier (`babel_js_roundtrip_verify`)
│   ├── samples/             # Typed JavaScript `.js` corpus (`01_*.js`..`08_*.js`)
│   └── src/
│       ├── lib.rs           # Shared library root
│       ├── main.rs          # Unified `babel-js` CLI (`compile`, `reverse`, `roundtrip-verify`, `ab-duel`, `verify-all`)
│       ├── phase0/          # Phase 0 minimal verified IR (`core_ir.rs`, `main.rs`)
│       ├── frontend/        # Lexer, recursive-descent parser, static type/subset checker
│       ├── ir/              # Structured `JS-MIR`, closure conversion, monotonic heap & GC
│       ├── opt/             # Verified passes + Z3 advice/fallback gate
│       ├── backend/         # Freestanding C++20 & C# 13 emitters + live decompilers & `BJR1` round-trip lens
│       ├── verify/          # Z3 5.5.0 theorems, mutants, `ids.rt`, `.verdict.axioms`, `recheck`, 4-way & Phase 6 runners
│       └── bin/             # Phase 1–6 executable demos (`phase1.rs`..`phase6.rs`)
├── docs/
│   ├── SCHEMA.md            # Wiki control document
│   ├── llms.txt             # Concise document index
│   ├── raw/                 # 30 audited raw research documents
│   ├── wiki/                # 50 cross-linked synthesis pages
│   └── verification-plan/   # Redesigned specs, 21 Lean 4 files (`0 sorry`s), AnTT proof, A/B duels & report
├── deploy/                  # Release packager, checksum/smoke verifier, Dockerfile
└── build/                   # Untracked outputs (`artifacts/`, `generated/`, `reports/`, `dist/`)
```

## Git & Commit Guidelines

- **Sole branch: `main`. NEVER create branches.** Commit and push directly on `main`.
- Use conventional commits: `<type>(<scope>): <subject>` (`feat`, `fix`, `docs`, `test`, `verify`, `refactor`, `perf`)
- End commit messages with:
  ```text
  Co-Authored-By: Claude Code <noreply@anthropic.com>
  ```

## Review Gate Before Commit / Push

1. `make check-fmt` (`cargo fmt --check`) passes
2. `make clippy` (`cargo clippy --all-targets -- -D warnings`) passes with 0 warnings
3. `make test` (`cargo test` including `proptest`) passes
4. `make verify` (zero `sorry` check + live Z3 `12/12 UNSAT` + `12/12` mutants + 4-way refinement) passes
5. `make deploy-check` packages and verifies the release archive cleanly
