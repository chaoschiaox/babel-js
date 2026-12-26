# Redesigned Verification Plan: `babel-js` (`Typed JS → Structured JS-MIR → C++20 / C# 13 / Native Executable`)

**Date:** 2026-12-21  
**Status:** Redesigned from ground truth; Phases 0–6 implemented in `sources/` and live-verified with **Lean `4.16.0`** (`22` proof modules = `8` core + `14` `fable` A/B duel suites, `0 sorry`s; the eighth core module models the Phase 7 design proposal, not implemented code), **AnTT Cubical Kernel** (`RoundtripProof.antt`, `0` holes), **Z3 `5.5.0`** (`12/12` compiler theorems + `12/12` 4-gate round-trip meta-theorems), **Dual-Agent `fable` A/B Verification (`Team A` vs. `Team B`)**, **4-way differential execution** (`Node.js v22.23.0` ↔ `JS-MIR` ↔ `Clang++ 23.1.7` ↔ `.NET 9.0.300`), and **Byte-Identical `JS ↔ C++20 / C# 13` Round-Trip Conversion (`8/8` corpus + `12×12` `statement-faults` `GREEN`)**

---

## 1. Why the Plan Was Redesigned (Ground-Truth Audit Summary)

A line-by-line audit of the initial draft plan, Lean files, `sources/` implementation, `~/Documents/GitHub/rattle`, and `~/Documents/GitHub/babel` exposed four critical defects in the earlier design that this redesign eliminates completely:

1. **Eliminated the "LLVM Generates C++/C#" Myth:** The earlier plan assumed `Core IR → LLVM IR → C++/C#` via "Clang/LLVM's existing C++ (and experimental C#) backend". In ground truth, Clang compiles C++ *into* LLVM IR; LLVM removed its obsolete `-march=cpp` API-call backend in LLVM 3.9 (2016) and has never had a C# backend; and Rocq's `Vellvm 3.0` cannot be imported directly into Lean 4.
   - **Redesigned solution:** Following Rattle's structured MIR (`Syntax.antt`, which has **no basic blocks and no terminators**) and `babel`'s canonical multi-backend AST hub, `babel-js` lowers Typed JavaScript into **Structured `JS-MIR`** and emits **both freestanding C++20 (`clang++` → native binary) and self-contained C# 13 (`dotnet` → `.NET 9` binary)** directly.
2. **Eliminated Unchecked & Mathematically False Proofs:** Earlier `.lean` files contained `deriving DecidableEq` and `rfl` over Lean's opaque `Float` FFI, unconfigured `import Mathlib`, two `sorry`s, and a **mathematically false** naive `dce_correct` theorem (broken on left-nested `Seq`, returned-environment comparison, and trapping dead expressions), while falsely claiming local Lean 4 kernel execution on a host without `lean` installed.
   - **Redesigned solution:** All six `.lean` files now use pure Core Lean 4 (`Init` + `Std.Tactic.BVDecide`) with **zero `sorry`s** (verified in `.github/workflows/ci.yml`), proving the repaired backward-liveness `dceProg_correct`, `constFold_correct`, `closureConvert_body_sim`, `ToInt32` `bv_decide` laws, and Rattle `IsCompiledFrom` + `NonVacuousProgress` theorems — paired on the local host with **live Z3 `5.5.0` (`QF_FPBV`/`QF_BV`/Hoare) proofs**.
3. **Adopted Rattle & `babel` 7-Stage Compiler Verification Methodology:**
   - **6-state `ExecStatus` (`Running | Deadlocked | Panicked | Overflowed | Exited | Crashed`) + `NonVacuousProgress` (`status != Overflowed`)** across 4 live execution engines (`Node.js` ↔ `JS-MIR` x4 `SplitMix64` seeds ↔ `Clang++` ↔ `.NET 9`);
   - **Untrusted optimizer "advice"** (`const_fold`, backward-liveness pure `dce`, `algebraic_simplify`, `inline_small`) gated per function by Z3 SMT translation validation with automatic baseline fallback;
   - **Threat-model infrastructure guards:** `.verdict.axioms` FFI allowlists (`NeedsNoMore`), `ids.rt`-style `PathIdOriginTable` symbol-hash collision detection, `bootstrap/recheck` dual-oracle verdict rechecker with sealed SHA-256 cache keys, and **`12 / 12` adversarial compiler mutants (`M01`–`M12`)** falsifying vacuity.
4. **Completed All Phases (`Phase 0`–`Phase 5`) in `#![forbid(unsafe_code)]` Rust (`sources/`):** Replaced the 329-line Phase 0 stub with the full multi-phase compiler, lexer/parser/typechecker, structured `JS-MIR` + closure converter + monotonic-`BlockId` heap & mark-compact GC, verified optimizer, C++20 & C# 13 backends, Z3 SMT engine, and Phase 5 end-to-end verification runner.

---

## 2. Redesigned Three-Layer Verification Architecture

```text
Typed JS Subset (.js)
   │  [Frontend: Lexer + Recursive-Descent Parser + Strict Type/Subset Gate]
   ▼
Structured JS-MIR (Explicit Types, Closure-Converted, Monotonic BlockId Heap)
   │
   ├──► Layer 1: Universal Lean 4 Metatheory (`Init` + `BVDecide`, 0 `sorry`s, CI-checked)
   │      • constFold_correct, dceProg_correct (backward liveness), closureConvert_body_sim
   │      • js_shift_mask_always_in_bounds (`bv_decide`), rattleRefines_trans & NonVacuousProgress
   │
   ├──► Layer 2: Live Z3 5.5.0 SMT Engine (`QF_FPBV` + `QF_BV` + Floyd-Hoare Loop VCs)
   │      • 12 Foundational & Rattle Theorems (`Z3_T01`–`Z3_T12`: `12/12 UNSAT`)
   │      • Per-Function Optimizer Translation Validation + Automatic Baseline Fallback
   │      • 12 Adversarial Compiler Mutants (`M01`–`M12`: `12/12 SAT` / Refused)
   │
   └──► Layer 3: Live 4-Way Multi-Target Execution (`IsCompiledFrom` + `NonVacuousProgress`)
          ├─► Oracle 1: Node.js `v22.23.0` (Original `.js` source)
          ├─► Oracle 2: `JS-MIR` Reference Interpreter (`SplitMix64` x4 seeds + GC isomorphism check)
          ├─► Target 1: `emit_cpp` → C++20 → `clang++ -std=c++20 -O2` → Native Mach-O/ELF Binary
          └─► Target 2: `emit_csharp` → C# 13 → `dotnet build -c Release` → `.NET 9` Managed Binary
```

---

## 3. Plan & Proof Files in `docs/verification-plan/`

### Architecture & Execution Specifications
- [`00-executive-summary.md`](00-executive-summary.md) — Redesigned architecture, TCB inventory, and realistic effort/verification model
- [`01-language-subset.md`](01-language-subset.md) — Typed JavaScript subset specification (`number` IEEE-754 + `ToInt32`, `boolean`, `string`, `Array<T>`, records, closures, loops, explicit compile-time refusals)
- [`02-core-ir-design.md`](02-core-ir-design.md) — Structured `JS-MIR` syntax, operational semantics, closure conversion, monotonic `BlockId` heap, and C++20/C# 13 lowering rules
- [`03-verification-strategy.md`](03-verification-strategy.md) — Three-layer hybrid verification stack (Lean 4 + Z3 `5.5.0` + Rattle 7-stage methodology & mutant gate)
- [`04-syntax-semantic-conversion.md`](04-syntax-semantic-conversion.md) — Lexing, parsing, structured source emission, and bridging the C++/C# formal-semantics gap
- [`05-execution-plan.md`](05-execution-plan.md) — Complete Phase 0 → Phase 6 engineering & verification roadmap (all phases implemented in `sources/`)
- [`06-roundtrip-bijective-design.md`](06-roundtrip-bijective-design.md) — Phase 6 coupled bidirectional lens, live C++20/C# 13 `JS-MIR` decompilers, `BJR1` `compact.rt` codec, and 8-stage `Door::exchange` Rattle/AnTT pipeline
- [`07-hub-ir-zero-sidecar-lens.md`](07-hub-ir-zero-sidecar-lens.md) — **Design proposal, not implemented in `sources/`:** Phase 7 `BJS` hub form and zero-sidecar `JS <=> BJS <=> C# 13` byte-identity lens (no footer payload), object model (records, `type` aliases, classes with interfaces, static members, accessors, `readonly` fields, private names and abstract classes, marked optionals, explicit dynamic tier), `using` disposal, lifetime contract, and gates `ZSG-1`–`ZSG-8`; design-stage checked examples and a Lean 4 model of the `JS <=> BJS` leg in [`phase7-ir-lens/`](phase7-ir-lens/README.md)

### Core Lean 4 Formal Proofs, AnTT Cubical Proof & Dual-Agent `fable` A/B Suites (`0 sorry`s Across All 22 Lean Files)
- [`demo/ConstFold.lean`](demo/ConstFold.lean) — Parametric (`Int` & `Float`) bottom-up constant folding soundness proof
- [`demo/BugDemo.lean`](demo/BugDemo.lean) — Machine-checkable refutation proofs (`∃ e, ... ≠ ...`) for reversed subtraction, trap-erasing `e * 0 -> 0`, and naive left-nested `Seq` DCE
- [`demo/TestSuite.lean`](demo/TestSuite.lean) — Concrete reduction and operation-count suite
- [`phase0-implementation/Complete.lean`](phase0-implementation/Complete.lean) — Phase 0 Core IR expressions, statements, return-value semantics, and verified constant folding
- [`phase0-implementation/DCE-Complete.lean`](phase0-implementation/DCE-Complete.lean) — Complete backward-liveness Dead Code Elimination proof (`EnvAgree`, `dceStmt_sim`, `dceProg_correct`)
- [`phase5-verification/JsMirRefinement.lean`](phase5-verification/JsMirRefinement.lean) — Phases 1–5 universal metatheory: closure conversion, monotonic `BlockId` heap, `ToInt32` `bv_decide` proofs, Choice-Tree laws, and Rattle `IsCompiledFrom` + `NonVacuousProgress` + validated fallback
- [`phase6-roundtrip/RoundtripBijection.lean`](phase6-roundtrip/RoundtripBijection.lean) & [`antt-roundtrip/RoundtripProof.antt`](antt-roundtrip/RoundtripProof.antt) — Phase 6 `compact.rt` prefix-noninterfering bijection, lossless CST byte conservation, pool-coupled `JS ↔ C++20/C# 13` round-trip, cross-target diamond, and live-body tamper refusal
- [`phase7-ir-lens/lean/JsBjsLens.lean`](phase7-ir-lens/lean/JsBjsLens.lean) — Phase 7 design proposal, leg E (`JS <=> BJS`): lexer, type-blind reader, `erase` behind its checks, byte-identical round trips for every untrusted elaborator, conservation of comments, line terminators and literals, fault and hazard theorems (see section 23.5 of [`07-hub-ir-zero-sidecar-lens.md`](07-hub-ir-zero-sidecar-lens.md))
- `ab-duel/Phase{0..6}Team{A,B}.lean` ([`Phase0TeamA.lean`](ab-duel/Phase0TeamA.lean), [`Phase0TeamB.lean`](ab-duel/Phase0TeamB.lean), [`Phase1TeamA.lean`](ab-duel/Phase1TeamA.lean), [`Phase1TeamB.lean`](ab-duel/Phase1TeamB.lean), [`Phase2TeamA.lean`](ab-duel/Phase2TeamA.lean), [`Phase2TeamB.lean`](ab-duel/Phase2TeamB.lean), [`Phase3TeamA.lean`](ab-duel/Phase3TeamA.lean), [`Phase3TeamB.lean`](ab-duel/Phase3TeamB.lean), [`Phase4TeamA.lean`](ab-duel/Phase4TeamA.lean), [`Phase4TeamB.lean`](ab-duel/Phase4TeamB.lean), [`Phase5TeamA.lean`](ab-duel/Phase5TeamA.lean), [`Phase5TeamB.lean`](ab-duel/Phase5TeamB.lean), [`Phase6TeamA.lean`](ab-duel/Phase6TeamA.lean), [`Phase6TeamB.lean`](ab-duel/Phase6TeamB.lean)) — 14 independent `fable`-authored Lean `4.16.0` True-Positive/Non-Vacuity (`Team A`) and False-Negative/Refutation (`Team B`) proof suites across Phases 0–6

### Verification Reports
- [`phase0-implementation/VERIFICATION-REPORT.md`](phase0-implementation/VERIFICATION-REPORT.md) — Ground-truth audit & verification report across Phases 0–5

---

## Based On

18 formal-verification research documents in [`docs/raw/formal-verification/`](../raw/formal-verification/) and 50 cross-linked synthesis pages in [`docs/wiki/`](../wiki/index.md), including CompCert 3.18, CakeML v3757, CertiRocq (Dec 2026), CertiGC (2026), SafeJIT (2026), R2C2 (2026), Trivet (2026), Alive2, Anthropic's Rattle/AnTT/`x86-model` (Dec 2026), and the sibling `babel` repository's hybrid Lean 4 + Z3 + Rattle verification engine.
