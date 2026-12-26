# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Project Overview

`babel-js` is a formally verified compiler converting a statically typed JavaScript subset to **freestanding C++20**, **C# 13 (.NET 9)**, and **native executables** via a structured intermediate representation (**`JS-MIR`**), plus a byte-identical bidirectional source converter (`JS <=> C++20`, `JS <=> C# 13`). Every optimization pass and lowering rule is backed by Core Lean 4 metatheory (`0 sorry`s), live Z3 SMT translation validation, and 4-way differential execution (`Node.js` ↔ `JS-MIR` ↔ `Clang++` ↔ `.NET 9`).

## Core Principles

1. **Ground Truth First** — Never claim a proof checker, compiler, or test ran unless it actually executed; document host vs. CI verification transparently.
2. **Semantic Preservation** — Optimizations must preserve observable return values, stdout traces, and deterministic trap behavior (including IEEE-754 `-0.0` / `NaN` and `ToInt32` bitwise rules).
3. **Zero `sorry` & Non-Vacuity** — Lean 4 files must contain zero `sorry` placeholders, and Z3 SMT checks must be paired with `NonVacuousProgress` and adversarial compiler mutants (`SAT` witnesses).
4. **Dual-Agent A/B Verification** — Every formal verification phase (`Phase 0`–`Phase 6`) is verified by a two-team A/B protocol (`Team A`: True-Positive & Precondition-`SAT` Non-Vacuity Prover vs. `Team B`: False-Negative Red-Team Adversary; enforced in `sources/src/verify/ab_duel.rs` and via `14` independent `fable` A/B Lean 4 proof modules in `docs/verification-plan/ab-duel/`).
5. **`#![forbid(unsafe_code)]` Executable Rust** — Every compiler and bijective round-trip phase (`phase0`..`phase6`, `babel-js`, and isolated `babel_js_roundtrip_verify`) is implemented in safe Rust under `sources/`.
6. **Mandatory `JS <=> C++20` & `JS <=> C# 13` Source Byte-Identity Gates** — Every conversion direction (`JS -> C++20 -> JS`, `C++20 -> JS -> C++20`, `JS -> C# 13 -> JS`, and `C# 13 -> JS -> C# 13`) MUST preserve exact original source bytes (`[u8] == [u8]`, including BOM, CRLF/LF, comments, indentation, and IEEE-754 `-0.0` spellings), enforced by converter self-gates, isolated `VerifierDoor`, `make verify`, CI, and `make deploy-check`.

## Commands

Makefile targets, run from the repository root (GNU `make` + POSIX shell):

```bash
make build          # cargo build --release; copies babel-js + phase0..phase6 into build/artifacts/
make test           # cargo test in sources/roundtrip-verify, then in sources/
make check-fmt      # cargo fmt --check in both crates   (make fmt rewrites)
make clippy         # cargo clippy --all-targets -- -D warnings in both crates
make verify         # build + zero-sorry grep + Lean (if installed) + `babel-js verify-all` + CLI `cmp -s` byte gates
make ci             # check-fmt + clippy + test + verify
make deploy-check   # verify + package build/dist/*.tar.gz + unpack and smoke-verify it
make run-phase0     # ... run-phase6: per-phase demo binaries
```

The Makefile is a thin wrapper. `sources/` and `sources/roundtrip-verify/` are two separate Cargo packages (not a workspace), so run cargo inside each:

```bash
cd sources
cargo test --lib                                        # every test lives in the lib target (--lib skips the 8 empty bin harnesses)
cargo test --lib test_round47_fable_ab_regression_suite # a single test by name
cargo test --lib phase0::core_ir::tests                 # one module (includes the two proptest properties)
cargo test --lib <filter> -- --nocapture
cargo run --release --bin babel-js -- run samples/07_loops_collatz_sum.js
cargo run --release --bin babel-js -- compile samples/03_closures_counter.js --out-dir ../build/generated --roundtrip
cargo run --release --bin babel-js -- reverse ../build/generated/03_closures_counter.cs --out ../build/generated/from_cs.js
```

CLI subcommands (`print_help` in `sources/src/main.rs`): `compile`, `cpp-to-js`, `cs-to-js`, `reverse`, `paste-back`, `roundtrip-verify`, `run`, `ab-duel`, `verify-all`.

Lean (pinned to `leanprover/lean4:v4.16.0`):

```bash
lean docs/verification-plan/demo/ConstFold.lean     # each standalone module is checked alone; there is no Lake project around them
cd docs/verification-plan/babel-js-lean && lake build && lake exe babel-js-recheck
```

## What a Green Run Proves on a Given Host

Core Principle 1 depends on knowing which gates were live. When reporting results, say which external tools were present.

- **Hard requirements:** `babel-js verify-all`, `make verify`, `phase5`, and `phase6` fail without `z3`, a C++20 compiler (`clang++` or `g++`), `dotnet`, and `node`. `phase0`..`phase3` need `z3`; `phase4` also needs the C++ compiler and `dotnet`.
- **Skipped when absent:** `lean` / `lake` and `antt`. `make verify` prints a note and the Phase 6 receipt records `lean_recheck_passed` / `antt_cubical_checked` as `false` while the gate still passes. The CI `lean` job is what kernel-checks the proofs. `antt` is only looked up at `build/antt-target/release/antt` or the original author's absolute path, so treat the AnTT proof as unchecked unless its run is visible in the output.
- **Unit tests self-skip tool-dependent assertions** (`if let Some(..) = find_z3()` / `find_node()` / `find_cpp_compiler()` / `find_dotnet()`). A green `cargo test` on a host missing those tools covers less than the same run in CI.
- **.NET 9 runtime:** generated C# is built with `<TargetFramework>net9.0</TargetFramework>`. A `dotnet` on `PATH` without the .NET 9 runtime builds the project but cannot run it, so the dotnet-guarded tests fail instead of skipping.
- **No Z3:** `optimize_with_z3_gate` keeps the unoptimized baseline for every function the optimizer changed, round-trip artifacts are stamped `tier=baseline`, and a `tier=verified-opt` artifact cannot be reversed.
- **Tool lookup** (`find_z3`, `find_cpp_compiler`, `find_dotnet`, `find_node`) tries hard-coded macOS/Homebrew paths first, then `PATH`.
- **Baked checkout path:** `sources/build.rs` sets `BABEL_JS_REPO_ROOT` at compile time. `verify-all`, `roundtrip-verify`, the phase demos, and the default `compile --out-dir` read `sources/samples/` and write `build/` under that path, wherever the binary is copied.
- **Platforms:** CI runs on `ubuntu-latest`; the reference development host is macOS. The Makefile and `deploy/*.sh` need a POSIX shell with `cmp`, `shasum`, and `tar`. On a host without `make`, run the cargo commands above directly.

## Architecture

### Compile pipeline (`sources/src/`, crate `verified_js_compiler`)

```text
JS bytes ── frontend::parse_program ──► JsProgram ── frontend::typecheck_program
        ── ir::lower_to_mir ──► MirProgram (baseline)
        ── opt::optimize_with_z3_gate ──► MirProgram (per function: validated candidate, else baseline)
        ──► backend::emit_cpp_program ──► clang++        backend::emit_csharp_program ──► dotnet
        └─► ir::interpret_mir (reference semantics)
```

- **Frontend (`frontend/`)** — the typechecker is also the subset gate (spec: `docs/verification-plan/01-language-subset.md`). Every program must define `function main(): number`. `lexer.rs` additionally holds the token-level type stripper that lets Node.js execute the same source as the reference oracle.
- **`JS-MIR` (`ir/mod.rs`)** — structured, with no basic blocks: `If`, `While { step }`, `Break`, `Continue`, `Seq`, `Return`. `ir/lower.rs` has already alpha-renamed locals and closure-converted the program (lifted top-level functions, capture records, cell records for captured-and-mutated locals), so the optimizer and both backends only see closed functions. `MirExpr` equality is IEEE-754 bit-exact (`-0.0 != +0.0`, `NaN == NaN`); the round-trip code relies on that when it compares whole programs.
- **Optimizer (`opt/mod.rs`)** — `inline_small_functions → const_fold → algebraic_simplify → const_fold → dce` is **untrusted advice**. `optimize_with_z3_gate` accepts a changed function only when `verify::z3_smt::validate_function_opt_z3` proves it equivalent and it introduces no new host axiom; otherwise that function silently stays baseline. An optimization Z3 cannot validate therefore never ships, and `verify-all` treats any fallback on the sample corpus as a failure.
- **Observable behavior (`ir/interp.rs`, `backend/mod.rs`)** — every engine is reduced to an `ExecSnapshot { status, return_val, stdout_lines }`. Generated C++/C# and the Node wrapper print `__RETURN__:<value>` as the final stdout line; exit code `101` is a deterministic trap (`Panicked`), `102` is fuel or timeout (`Overflowed`), anything else is `Crashed`. Engines are compared with `rattle_refines(spec, target)` plus `non_vacuous_progress`, which refuses to count an `Overflowed` target as a pass. Number formatting must agree with `ir::fmt_js_num` in all four engines.

### Round-trip converter (`backend/roundtrip.rs`; design: `docs/verification-plan/06-roundtrip-bijective-design.md`)

- `compile --roundtrip` emits live target code followed by a comment footer (`// @babel-js-roundtrip-v1 target=… tier=…`, `// @rt-seal:`, `// @rt-data:` hex lines, `// @babel-js-roundtrip-end`). The payload (`BJR1`) is a lossless token-and-trivia stream of the original JS in which identifiers, numbers, and strings are indices into pools **derived from the MIR** (`MirCoupledPools`).
- `reverse_cpp_to_js` / `reverse_csharp_to_js` never trust the footer alone. They decompile the live target text back to a `MirProgram` (`parse_emitted_cpp_to_mir`, `parse_emitted_csharp_to_mir`), rebuild the pools from it, decode the JS, recompile that JS, and require identical MIR, identical live body, identical payload, and a matching SHA-256 seal. Editing the code or the footer makes the reversal fail.
- The symmetric direction (`cpp-to-js` / `cs-to-js`, then `reverse file.js`) wraps emitter-shaped C++/C# into JS with a `BJC1` / `BJN1` footer (`target=origin-cpp20` / `origin-csharp13`). `paste-back` is the footer-less decompilation to canonical typed JS.
- **The emitters and the decompilers are inverse functions.** Any change to emitted text (runtime prelude, naming, parenthesization, a new MIR node) needs the matching change in that target's decompiler, in `decompile_mir_to_canonical_js`, and usually in the isolated verifier. Emitted names follow `fn_<ident>` / `Rec_<ident>` with `'Z'`-escaped identifiers; lowering prefixes (`p_`, `v_<name>_<n>`, `cell_`, `c_`, `cp_`, `cpcell_`) are parsed back by `extract_source_var_stem`.

### Isolated verifier (`sources/roundtrip-verify/`, crate `babel_js_roundtrip_verify`)

- Zero dependencies, and it must stay that way: the main crate depends on it, never the reverse. It re-implements what it checks (`independent_sanitize_ident` next to the emitters' `sanitize_ident`, its own SHA-256, footer parser, and JS/C++/C# lexical classifier) so a compiler bug cannot be shared with its checker. Do not "deduplicate" these.
- `VerifierDoor::verify_roundtrip_bundle` and `verify_target_origin_roundtrip_pair` take an optional `VerifierFault` that disables exactly one check. The statement-faults matrix in `verify/rattle_roundtrip.rs` requires every hostile converter to be rejected by the clean verifier and every fault to be witnessed by at least one hostile converter. A new check therefore needs a new fault plus a hostile case that only that check catches.
- `smt_meta.rs` holds the `RT_Z*` 4-gate Z3 meta-theorems. The crate has no tests of its own; it is exercised from `backend::roundtrip::tests` and the runners.

### Verification runners (`verify/`)

`babel-js verify-all` runs `run_phase5_full_verification` (`verify/mod.rs`: 4-way corpus, `Z3_T*` theorems, mutants `M*`, seeded fuzzer, A/B duels from `ab_duel.rs`) and then `run_phase6_roundtrip_verification` (`verify/rattle_roundtrip.rs`: byte identity in all four directions, `RT_Z*`, the fault matrix, the Lean recheck and live Rust ↔ Lean differential bridge, AnTT). Receipts are written to `build/reports/phase5-verification-receipt.json` and `build/reports/phase6-roundtrip-receipt.json`.

### Proofs (`docs/verification-plan/`)

- Standalone Core Lean 4 modules (`demo/`, `phase0-implementation/`, `phase5-verification/`, `phase6-roundtrip/`, `phase7-ir-lens/lean/`, `ab-duel/Phase<N>Team{A,B}.lean`), each checked alone with `lean <file>`.
- `babel-js-lean/` — a dependency-free Lake package: `Model`, `Validator`, pinned theorems (`Theorems`, `Converse`), the compile-time audit `Proofs/Proved.lean`, the standalone replay and poison tests `Recheck.lean` (`babel-js-recheck`), and the batch oracle `Main.lean` (`babel-js-live`) that the Rust bridge drives. Its trust boundary is written down in `babel-js-lean/TRUST.md`.
- `antt-roundtrip/` — the AnTT proof; its project file mounts libraries from the original author's machine.
- `07-hub-ir-zero-sidecar-lens.md` and `phase7-ir-lens/` — **a design proposal, not implemented**: a textual hub form (`BJS`) and a zero-sidecar `JS <=> BJS <=> C# 13` lens meant to replace the C# footer lens. Nothing under `sources/` reads them, `make verify` does not run `phase7-ir-lens/check.sh` (design-stage evidence: perl, `cmp`, and `dotnet` and Lean when present), and Core Principle 6 keeps its wording until that lens exists and is gated. The one part `make verify` and CI do check is `phase7-ir-lens/lean/JsBjsLens.lean`, a Lean model of the `JS <=> BJS` leg: its theorems hold for every untrusted elaborator, but they are about a model of a design, and neither completeness of its reader nor agreement with the frontend's parse is proved. Section 2 of the document lists the owner's decisions; section 23 says what was executed.

`PROJECT-STRUCTURE.md` has the complete file map.

## Changes That Must Move Together

- **New standalone `.lean` module** → add it to the explicit file lists in both `Makefile` (`verify`) and `.github/workflows/ci.yml` (`lean` job). A new proof directory also needs a `cp` line in `deploy/package-release.sh`.
- **New Z3 theorem, mutant, A/B duel phase, hostile converter, verifier fault, pinned Lean theorem, or poison test** → update the exact-count gate in `verify/mod.rs` or `verify/rattle_roundtrip.rs` (for example `z3_theorems.len() == 12`, `ab_duels.len() == 7`, `hostile_caught == 189`, `pinned_count >= 34`, `poisons_count >= 307`) and the documents that quote the number. Prose counts in `README.md`, `PROJECT-STRUCTURE.md`, and `docs/verification-plan/*.md` lag the code in places (the "12 × 12" fault matrix is 189 hostile converters × 12 faults in code); the Rust gates are authoritative.
- **Emitter change** → decompiler, canonical JS decompiler, isolated verifier, and the Lean model if the modeled behavior changed (see above).
- **Regression found by an A/B red-team round** → append `test_round<N>_fable_ab_regression_suite` in `backend/roundtrip.rs`.
- **New sample** in `sources/samples/NN_*.js` → picked up by glob in the runners, the Makefile gate, and the release smoke test; it must pass all four engines and all four round-trip directions.

## Code Standards

### Languages and tools

- **Rust** — compiler, `JS-MIR` interpreter, optimizer, C++20/C# 13 emitters, and Z3 verifier (`sources/`)
- **Lean 4** — universal inductive metatheory (`Init` + `Std.Tactic.BVDecide` in `docs/verification-plan/`)
- **Z3** — live bit-precise `QF_FPBV` / `QF_BV` / Floyd-Hoare translation validation, invoked as a subprocess (`z3 -T:10 -in -smt2`)
- **Clang++ / .NET SDK / Node.js** — live 4-way compilation and behavioral refinement oracles
- **English Only** — all documentation, comments, diagnostics, and commit messages in English

### Rust Code (`sources/`)

- Enforce `#![forbid(unsafe_code)]`
- Run `cargo fmt --check` and `cargo clippy --all-targets -- -D warnings` with zero warnings
- Document public modules and APIs with `///` / `//!`
- Include unit tests, `proptest` property-based tests, Z3 SMT checks, and 4-way integration tests
- No `TODO` placeholder comments in committed code
- Neither crate has third-party runtime dependencies (SHA-256, JSON receipts, and argument parsing are hand-written; see the comments in both `Cargo.toml` files). Keep new crates in `[dev-dependencies]`.

### Lean 4 Proofs (`docs/verification-plan/`)

- Zero `sorry` placeholders in committed `.lean` files (`make verify` enforces `! grep -w sorry`, which also matches the word inside comments)
- Self-contained Core Lean 4 (`Init` and `Std.Tactic.BVDecide` only — no unconfigured external imports; never derive `DecidableEq` on `Float` or use `rfl` on opaque `Float` FFI ops)
- Prove counterexample refutation theorems (`∃ x, ... ≠ ...`) for intentionally buggy demos instead of leaving `sorry`

### Research wiki (`docs/`)

`docs/SCHEMA.md` is the control document. `docs/raw/` is read-only during routine maintenance, `docs/wiki/` is agent-maintained, `docs/wiki/log.md` is append-only, and `docs/wiki/index.md` plus `docs/llms.txt` must be updated whenever pages are added or removed. Third-party figures stay labeled as project claims and carry the snapshot date of their source: 2026-12-20, or 2026-12-26 for the lifetime-management series (`docs/raw/lifetime-management/`).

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
