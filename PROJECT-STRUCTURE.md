# Project Structure (`babel-js`)

Complete directory layout separating source code (`sources/`), documentation & formal proofs (`docs/`), deployment recipes (`deploy/`), generated build artifacts (`build/`), and scratch space (`tmp/`).

---

## 1. Root Directory

```text
babel-js/
├── README.md                 # Architecture overview, quick start, and verification summary
├── CLAUDE.md                 # Project engineering and verification rules
├── CONTRIBUTING.md           # Setup, quality gates, and git workflow
├── PROJECT-STRUCTURE.md      # This file
├── LICENSE                   # MIT License
├── Makefile                  # Build, test, verify, phase0..phase6, dist, and deploy automation
├── .gitignore                # Ignores target/, build/, tmp/, .lake/, *.tar.gz
└── .github/workflows/
    ├── ci.yml                # Rust + Proptest + Z3 + Lean 4 (0 sorry) + Docs CI
    └── markdown-link-check.json
```

---

## 2. Compiler & Verification Source Code (`sources/`)

```text
sources/
├── Cargo.toml                # Package configuration (`verified_js_compiler`)
├── Cargo.lock                # Pinned dependency lockfile
├── build.rs                  # Standard-library build script creating `../build/` layout
├── samples/                  # Real Typed JavaScript sample programs compiled end-to-end
│   ├── README.md
│   ├── 01_arithmetic_fold.js
│   ├── 02_pure_dce.js
│   ├── 03_closures_counter.js
│   ├── 04_recursion_fib_gcd.js
│   ├── 05_arrays_binary_search.js
│   ├── 06_records_geometry.js
│   ├── 07_loops_collatz_sum.js
│   └── 08_bitwise_murmur3.js
└── src/
    ├── lib.rs                # Library root exporting all compiler & verification modules
    ├── main.rs               # Unified `babel-js` CLI (`compile`, `run`, `verify-all`)
    ├── phase0/
    │   ├── mod.rs
    │   ├── core_ir.rs        # Phase 0 IR, bottom-up `const_fold`, backward-liveness pure `dce`, proptests
    │   └── main.rs           # `phase0` binary entry point
    ├── frontend/
    │   ├── mod.rs
    │   ├── ast.rs            # Typed JS surface AST & types
    │   ├── lexer.rs          # Deterministic tokenizer
    │   ├── parser.rs         # Recursive-descent parser with TypeScript type annotations
    │   └── typecheck.rs      # Static type checker & subset gate (refuses `eval`/`Proxy`/`var`/`==`/`async`)
    ├── ir/
    │   ├── mod.rs            # Structured `JS-MIR` types, expressions, statements, programs
    │   ├── lower.rs          # Surface AST -> Structured `JS-MIR` + closure conversion
    │   ├── heap.rs           # Monotonic `BlockId` heap + mark-compact GC + graph-isomorphism verifier
    │   └── interp.rs         # Seeded `SplitMix64` reference interpreter + 6-state Rattle `ExecStatus`
    ├── opt/
    │   └── mod.rs            # `const_fold`, backward-liveness `dce`, `algebraic_simplify`, `inline_small` + Z3 fallback gate
    ├── backend/
    │   ├── mod.rs
    │   ├── cpp_emitter.rs    # Freestanding C++20 code generator + `clang++` native builder
    │   ├── csharp_emitter.rs # Self-contained C# 13 / .NET 9 code generator + `dotnet` builder
    │   └── roundtrip.rs      # Live C++20/C# 13 `JS-MIR` decompilers + `BJR1` `compact.rt` round-trip lens
    ├── verify/
    │   ├── mod.rs            # Phase 5 4-way runner, `ids.rt` table, `.verdict.axioms`, `recheck`, fuzzer, mutants
    │   ├── ab_duel.rs        # Programmatic Phase 0..6 Team A vs. Team B adversarial duels
    │   ├── rattle_roundtrip.rs # Phase 6 8-stage `Door::exchange`, 4-gate Z3, `12x12` `statement-faults`, AnTT runner
    │   └── z3_smt.rs         # Live Z3 5.5.0 `QF_FPBV`/`QF_BV`/Hoare theorem prover & per-function TV
    └── bin/
        ├── phase1.rs         # Phase 1 demo (Frontend + Functions + Closures + Inlining)
        ├── phase2.rs         # Phase 2 demo (Monotonic Heap + Arrays + Records + GC Isomorphism)
        ├── phase3.rs         # Phase 3 demo (Structured Loops + `ToInt32` Bitwise + Floyd-Hoare Z3)
        ├── phase4.rs         # Phase 4 demo (C++20 Native & C# 13 Codegen + Z3 TV Fallback)
        ├── phase5.rs         # Phase 5 demo (Full End-to-End 4-Way + Rattle 7-Stage Verification)
        └── phase6.rs         # Phase 6 demo (Byte-Identical JS <-> C++20/C#13 Round-Trip + Rattle 8-Stage Gate)
```

---

## 3. Documentation & Formal Proofs (`docs/`)

```text
docs/
├── SCHEMA.md                 # LLM wiki schema & citation rules
├── llms.txt                  # Complete index of wiki, verification plan, and 36 raw files
├── verification-plan/        # Redesigned `babel-js` formal verification specifications & Lean 4 proofs
│   ├── README.md
│   ├── 00-executive-summary.md
│   ├── 01-language-subset.md
│   ├── 02-core-ir-design.md
│   ├── 03-verification-strategy.md
│   ├── 04-syntax-semantic-conversion.md
│   ├── 05-execution-plan.md
│   ├── 06-roundtrip-bijective-design.md
│   ├── 07-hub-ir-zero-sidecar-lens.md # Design proposal (not implemented): Phase 7 `BJS` hub form, zero-sidecar `JS <=> BJS <=> C# 13` lens, object model, `using` disposal, lifetime
│   ├── ab-duel/              # 14 `fable` Team A / Team B Lean 4 proof modules (`Phase0`..`Phase6`, 0 sorry)
│   ├── antt-roundtrip/       # `AnTT` cubical proof (`RoundtripProof.antt`, 0 holes)
│   ├── babel-js-lean/        # Rattle-methodology `BabelJs` Lean 4.16.0 package (`28` theorems, `Proved.lean`, `248`-poison `Recheck.lean`, `634`-vector `Main.lean`)
│   ├── demo/
│   │   ├── ConstFold.lean    # Parametric constant-folding proof (0 sorry)
│   │   ├── BugDemo.lean      # Refutation proofs for 3 classic compiler bugs (0 sorry)
│   │   └── TestSuite.lean    # Concrete reduction & op-count suite (0 sorry)
│   ├── phase0-implementation/
│   │   ├── Complete.lean     # Phase 0 Core IR & constant folding (0 sorry)
│   │   ├── DCE-Complete.lean # Backward-liveness Dead Code Elimination proof (0 sorry)
│   │   └── VERIFICATION-REPORT.md
│   ├── phase5-verification/
│   │   └── JsMirRefinement.lean # Closures, heap, `ToInt32` `bv_decide`, Rattle `IsCompiledFrom` (0 sorry)
│   ├── phase6-roundtrip/
│   │   └── RoundtripBijection.lean # `compact.rt`, lossless CST, pool-coupled `JS <-> C++20/C#13` bijection (0 sorry)
│   └── phase7-ir-lens/       # Design-stage checked examples for `07-hub-ir-zero-sidecar-lens.md` (`check.sh`, prototype C# prelude, samples in three forms, hazard probes, and `lean/JsBjsLens.lean`, the Lean 4 model of the `JS <=> BJS` leg, which `make verify` checks; `check.sh` itself is not run by `make`)
├── wiki/                     # 52 cross-linked synthesis pages (`analyses/`, `concepts/`, `entities/`, `sources/`)
└── raw/                      # 30 audited raw research documents (`converters/`, `formal-verification/`) plus 6 lifetime-management documents of 2026-12-26 (`lifetime-management/`)
```

---

## 4. Deployment (`deploy/`) & Untracked Outputs (`build/`, `tmp/`)

```text
deploy/
├── README.md                 # Packaging & container deployment instructions
├── package-release.sh        # Builds `build/dist/verified-js-compiler-release.tar.gz` + `SHA256SUMS`
├── verify-release.sh         # Unpacks & smoke-verifies release tarball in `tmp/deploy-verify/`
└── Dockerfile                # Self-contained Rust + Z3 + Clang++ + Node + Lean 4 verification image

build/                        # Auto-generated, git-ignored
├── artifacts/                # Release binaries (`babel-js`, `phase0`..`phase5`) and compiled C++ native binaries
├── generated/                # Generated `.cpp` and `.cs` outputs (`cpp/`, `csharp/`)
├── reports/                  # `phase5-verification-receipt.json`
└── dist/                     # Staged release bundle & `.tar.gz` archive
```
