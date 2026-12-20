# Verified JavaScript-to-C++/C# Compiler (`babel-js`)

A formally verified multi-target compiler from a statically typed JavaScript subset to **freestanding C++20**, **C# 13 (.NET 9)**, and **native executables**, backed by a three-layer formal verification stack: **Core Lean 4** universal metatheory (`0 sorry`s), **live Z3 `5.5.0` SMT translation validation**, and **Rattle-methodology 4-way differential behavioral refinement** (`Node.js` ↔ `JS-MIR` ↔ `Clang++` ↔ `.NET 9`).

---

## Architecture

```text
Typed JS Subset (.js)
    │  [Frontend: Lexer + Recursive-Descent Parser + Strict Type/Subset Gate]
    ▼
Structured Core IR (`JS-MIR`)
    │  • Explicit types (`f64`, `i32`, `bool`, `string`, `void`, `Array<T>`, `Record`, `Closure`)
    │  • Structured control flow (Rattle MIR style: `If`, `While`, `Break`, `Continue`, `Seq`, `Ret`)
    │  • Closure-converted top-level functions + monotonic `BlockId` heap + mark-compact GC
    │
    ├──► [Untrusted Optimizer "Advice" + Z3 SMT Gate + Baseline Fallback]
    │      • Bottom-up constant folding (`const_fold`)
    │      • Backward-liveness effect-safe dead code elimination (`dce`)
    │      • IEEE-754-safe algebraic simplification (`algebraic_simplify`)
    │      • Non-recursive function inlining (`inline_small`)
    │
    ├──► [Backend 1: Freestanding C++20 (`emit_cpp`)] ──► `clang++ -std=c++20 -O2` ──► Native Binary
    └──► [Backend 2: Self-Contained C# 13 (`emit_csharp`)] ──► `dotnet build -c Release` ──► `.NET 9` Binary
```

---

## Three-Layer Verification Stack

1. **Layer 1 — Universal Inductive Metatheory & Dual-Agent A/B Proofs in Core Lean 4 (`docs/verification-plan/**/*.lean`):**
   Eighteen self-contained Core Lean 4 modules (`6` foundational modules + `12` independent `fable` Team A / Team B adversarial proof modules in `docs/verification-plan/ab-duel/`, `Init` + `Std.Tactic.BVDecide`, **`0 sorry`s**, kernel-checked live by Lean `4.16.0` and in GitHub Actions CI) proving `constFold_correct`, `assigned_after`-aware backward-liveness `dceProg_correct`, `closureConvert_body_sim` (including nested mutated closure parameters), monotonic `BlockId` freshness & cyclic mark-sweep GC completeness, `ToInt32` shift-mask bounds (`bv_decide`), bijective `'Z'`-escaped C++20/C# 13 identifier mangling, Rattle 6-state `IsCompiledFrom` + `NonVacuousProgress`, length-prefixed `VerdictCacheKey` injectivity, explicit `∃` non-vacuity witnesses, and existential refutation counterexamples (`∃ x, ... ≠ ...`).
2. **Layer 2 — Live Z3 `5.5.0` SMT Proof & Translation Validation Engine (`sources/src/verify/`):**
   Checks **`12 / 12` `UNSAT` theorems (`Z3_T01`–`Z3_T12`)** across `QF_FPBV` (IEEE-754 `-0.0` / `NaN`), `QF_BV` (`ToInt32` bitwise ops), `QF_AUFBV` (closures), and Floyd-Hoare loop VCs, plus per-function optimizer equivalence checking with automatic Rattle-style baseline fallback.
3. **Layer 3 — Live 4-Way Multi-Target Refinement & `12 / 12` Adversarial Mutant Gate:**
   Executes every sample program across **Node.js**, **`JS-MIR` (`SplitMix64` x4 seeds + GC graph-isomorphism verifier)**, **Clang++ C++20 native binaries**, and **.NET 9 C# binaries**, paired with `proptest` randomized property testing, `PathIdOriginTable` (`ids.rt`) symbol-collision checks, `.verdict.axioms` FFI allowlists, standalone `recheck`, and **`12 / 12` adversarial compiler mutants (`M01`–`M12`)**.

*Host transparency note:* When `lean` is installed (`Lean 4.16.0` on the reference macOS host and in `.github/workflows/ci.yml`), `make verify` kernel-checks all `18` `.lean` files with zero `sorry`s alongside the full live Z3 `5.5.0` + 4-way compilation/execution + `12/12` mutant + `6/6` A/B duel gate.

---

## Quick Start

### Prerequisites

- **Rust 1.75+** (`cargo`, `rustfmt`, `clippy`)
- **Z3 4.12+ / 5.x** (`z3` in `PATH` for live SMT proofs & translation validation)
- **Clang++ / G++** (`-std=c++20` for native executable compilation)
- **.NET SDK 8.0 / 9.0+** (`dotnet` for C# 13 compilation & execution)
- **Node.js 20+** (`node` for ECMAScript reference differential execution)
- **Lean 4** (optional locally; automatically checked in CI via `elan`)

### Build, Test, and Execute All Phases

```bash
# Build all binaries (`babel-js`, `phase0`..`phase5`) into `build/artifacts/`
make build

# Run unit, integration, and `proptest` property-based tests
make test

# Run individual phase demonstrations
make run-phase0   # Phase 0: Core IR + Constant Folding + Backward-Liveness DCE
make run-phase1   # Phase 1: Typed JS Frontend + Closures + Inlining
make run-phase2   # Phase 2: Monotonic Heap + Arrays + Records + Verified GC
make run-phase3   # Phase 3: Loops + ToInt32 Bitwise + Floyd-Hoare Z3 VCs
make run-phase4   # Phase 4: C++20 Native & C# 13 Codegen + Z3 Translation Validation
make run-phase5   # Phase 5: End-to-End 4-Way Refinement + Rattle 7-Stage Suite

# Run full CI & formal verification gate + package release
make ci
make deploy-check
```

### Compile a Typed JavaScript File Directly

```bash
./build/artifacts/babel-js compile sources/samples/03_closures_counter.js --out-dir build/generated --build-native
```

---

## Repository Layout

- [`sources/`](sources/) — `#![forbid(unsafe_code)]` Rust compiler, `JS-MIR` interpreter, optimizer, C++20/C# 13 emitters, Z3 verifier, and sample `.js` corpus
- [`docs/verification-plan/`](docs/verification-plan/README.md) — Redesigned verification architecture, Core Lean 4 proofs (`0 sorry`s), and verification reports
- [`docs/wiki/`](docs/wiki/index.md) & [`docs/raw/`](docs/raw/README.md) — 50-page LLM wiki and 30 audited research documents on ECMA-262, ISO C++23, ECMA-334, JS converters, CompCert, CakeML, CertiGC, SafeJIT, R2C2, and Rattle/AnTT/`x86-model`
- [`deploy/`](deploy/README.md) — Release packaging (`package-release.sh`), checksum/smoke verifier (`verify-release.sh`), and `Dockerfile`
- `build/` — Untracked build outputs (`artifacts/`, `generated/`, `reports/`, `dist/`)

See [`PROJECT-STRUCTURE.md`](PROJECT-STRUCTURE.md) for the complete file map and [`CONTRIBUTING.md`](CONTRIBUTING.md) for contribution rules.

---

## Research Foundations

- **CompCert** (Leroy, CACM 2009; v3.18, Aug 2026) & **Rideau–Leroy** (CC 2010): Simulation relations and verified translation-validation checkers
- **CakeML** (POPL 2014; ICFP 2016; v3757, Dec 2026): Verified closure conversion and generational copying GC
- **CertiGC** (OOPSLA 2019; mutable-reference completion 2026) & **CertiRocq** (end-to-end C theorem merged Dec 2026): Graph-isomorphism GC verification
- **Alive2** (PLDI 2021) & **R2C2** (Nov 2026): Bit-precise SMT (`QF_FPBV`/`QF_BV`) and per-translation refinement validation
- **SafeJIT** (Nov/Dec 2026): Lean 4 binary safety verification of a JavaScript-subset runtime (`~485k–502k` LOC Lean)
- **Anthropic Rattle, AnTT & `x86-model`** (Dec 2026) + **Sibling `babel` Project**: Structured MIR without basic blocks, 6-state `ExecStatus` + `NonVacuousProgress`, untrusted optimizer advice with baseline fallback, `.verdict.axioms`, `ids.rt` collision guards, `bootstrap/recheck`, and adversarial mutant red-teaming

---

## License

MIT License — see [`LICENSE`](LICENSE) for details. Repository: `https://github.com/chaoschiaox/babel-js`.
