# Verified JavaScript-to-C++/C# Compiler: Redesigned Executive Summary

**Date:** 2026-12-20  
**Based on:** 18 formal-verification research documents (`docs/raw/formal-verification/`), Anthropic's Rattle/AnTT/`x86-model`, and the sibling `babel` hybrid verification engine

---

## 1. Mission

Build a **formally verified, multi-target compiler** (`babel-js`) from a **statically typed JavaScript subset** to **idiomatic C++20**, **C# 13 (.NET 9)**, and **native executables**, where every optimization pass and lowering invariant is backed by machine-checked proofs (**Core Lean 4** universal metatheory + **live Z3 `5.5.0` SMT translation validation**) and **4-way behavioral refinement** (`Node.js` ↔ `JS-MIR` ↔ `Clang++` ↔ `.NET 9`).

---

## 2. Redesigned Architecture (Grounded in Reality)

```text
Typed JS Subset (.js)
     │  [Frontend — Trusted: Lexer + Recursive-Descent Parser + Strict Type/Subset Checker]
     ▼
Structured Core IR (`JS-MIR`)
     │  • Explicit types (`f64`, `i32`, `bool`, `string`, `unit`, `Array<T>`, `Record`, `Closure`)
     │  • Structured control flow (Rattle MIR style: `If`, `While`, `Break`, `Continue`, `Seq`, `Ret`)
     │  • Closure-converted top-level functions + monotonic `BlockId` heap + mark-compact GC
     │
     ├──► [Untrusted Optimizer "Advice" + Z3 SMT Gate + Baseline Fallback]
     │      • Constant folding (`const_fold`), backward-liveness pure DCE (`dce`),
     │        algebraic simplification (`algebraic_simplify`), small-function inlining (`inline_small`)
     │      • Validated per function in Z3 `QF_FPBV`/`QF_BV`; falls back to baseline on refusal
     │
     ├──► [Backend A: Freestanding C++20 Emitter (`emit_cpp`)]
     │      └──► `clang++ -std=c++20 -O2` ──► Native ARM64 / x86-64 Executable
     │
     └──► [Backend B: Self-Contained C# 13 Emitter (`emit_csharp`)]
            └──► `dotnet build -c Release` ──► `.NET 9` Managed Executable
```

### Why Structured `JS-MIR` Replaces the Earlier "LLVM IR → C++/C#" Proposal

1. **LLVM has no C++ or C# code generator:** Clang lowers C++ *to* LLVM IR; LLVM removed its legacy `-march=cpp` C++ API emitter in LLVM 3.9 (2016) and never supported C#. Any compiler that must output both C++ and C# source (plus native/managed binaries) must emit them from a **structured intermediate representation** before CFG destruction.
2. **Rattle MIR & `babel` precedent:** Anthropic's Rattle compiler (`rattle/logic/semantics/language/src/Syntax.antt`) proves that a structured MIR with **no basic blocks and no terminators** (`cond`, `loop`, `block`, `exit`, `return`) scales to full O3 verification while keeping control flow directly readable; similarly, the sibling `babel` project lowers a single canonical structured IR cleanly to multiple target languages.
3. **Vellvm language boundary:** `Vellvm 3.0` (2026-07-07) is mechanized in **Rocq**, not Lean 4. Defining `JS-MIR` directly in Core Lean 4 (`Init` + `Std.Tactic.BVDecide`) and encoding per-function IEEE-754/`BitVec` lowering directly into **Z3 `5.5.0`** eliminates cross-prover serialization bridges.

---

## 3. What Is Verified, Validated, and Trusted (Explicit TCB Ledger)

| Layer / Component | Assurance Grade | How It Is Checked |
|---|---|---|
| **`JS-MIR` metatheory (`const_fold`, backward-liveness `dce`, closure conversion, `ToInt32` masks, Rattle `IsCompiledFrom` + `NonVacuousProgress`)** | **Verified** (`0 sorry`s) | Core Lean 4 (`docs/verification-plan/**/*.lean`, checked in GitHub Actions CI) + live Z3 `5.5.0` (`Z3_T01`–`Z3_T12` `UNSAT`) |
| **Per-compilation `JS-MIR` optimizations & C++20/C# 13 arithmetic lowering** | **Validated** (per function) | Live Z3 `5.5.0` `QF_FPBV` / `QF_BV` / Floyd-Hoare loop VCs + automatic Rattle-style baseline fallback |
| **Vacuity & soundness-hole defense** | **Adversarially Red-Teamed** | `12 / 12` injected compiler/optimizer/FFI/cache mutants (`M01`–`M12`) caught with concrete `SAT` witnesses + `proptest` property suite |
| **End-to-end multi-target behavioral parity** | **4-Way Differential Refinement** | Live execution across `Node.js v22.23.0`, `JS-MIR` (`SplitMix64` x4 seeds), `Clang++ 23.1.7`, and `.NET 9.0.300` with `NonVacuousProgress` (`status != Overflowed`) |
| **Surface JS lexer, parser, and static type/subset checker** | **Trusted** (heavily tested + static rejection suite) | Refuses `eval`, `Function`, `Proxy`, `with`, `var`, loose `==`, `async`; validated by differential execution against Node.js |
| **Host toolchains & solvers** | **Trusted** | Lean 4 kernel (in CI), Z3 `5.5.0` (mitigated by dual-oracle `recheck` + 4-way execution), `rustc 1.100.1`, `clang++`, Roslyn/`dotnet` |

---

## 4. Solutions to the Nine Hard JavaScript Conversion Problems

| # | Challenge | Redesigned `babel-js` Solution | Verification Evidence |
|---|---|---|---|
| 1 | Language contract | Statically typed strict subset (`number`, `i32`, `boolean`, `string`, `void`, `Array<T>`, structural records, closures) | Static checker + refusal tests |
| 2 | IEEE-754 `number` & `ToInt32` | Exact `f64` (`-0.0`, `NaN`, `std::fmod`) + explicit 32-bit `ToInt32` (`b & 31` shift mask, signed `>>` vs unsigned `>>>`) | Lean `bv_decide` (`JsMirRefinement.lean`) + Z3 `QF_FPBV`/`QF_BV` (`Z3_T01`–`Z3_T03`) |
| 3 | Heap & garbage collection | Monotonic never-reused `BlockId` arena + mark-compact collector checked by runtime reachable-graph isomorphism | Lean `heap_alloc_preserves_existing` + runtime isomorphism check |
| 4 | Traps & bounds safety | Total 6-state `ExecStatus`: OOB array access or `/ 0` i32 division deterministically panics (`Panicked`) in IR, C++20, and C# 13 (zero C++ UB!) | Lean `array_checked_index_safe` + Z3 `Z3_T06` + trap corpus |
| 5 | Closures & mutable upvalues | Closure conversion to closed top-level functions + heap capture records / mutable cells (`makeCounter`) | Lean `closureConvert_body_sim` + Z3 `Z3_T05` + 4-way corpus |
| 6 | Loops & termination | Structured `while`/`for` + `break`/`continue` + explicit step/recursion fuel (`Overflowed` vs `NonVacuousProgress`) | Floyd-Hoare Z3 loop VCs (`Z3_T07`) + Lean `rattleRefines_nonVacuous_exact` |
| 7 | `eval` / `Proxy` / `async` | Refused at compile time with clear diagnostics | Negative conformance tests |
| 8 | Host FFI & symbol mangling | `.verdict.axioms` allowlist (`NeedsNoMore`) + `PathIdOriginTable` FNV-1a/Murmur3 collision guard | `Z3_T10`, `Z3_T11`, `M10`, `M11` |
| 9 | Reproducible verdicts | Sealed SHA-256 `VerdictCacheKey` + standalone `recheck` (`build/reports/phase5-verification-receipt.json`) | `Z3_T12`, `M12`, `deploy/verify-release.sh` |

---

## Detailed Plan Documents

- [`01-language-subset.md`](01-language-subset.md) — Typed JavaScript subset contract
- [`02-core-ir-design.md`](02-core-ir-design.md) — Structured `JS-MIR` syntax, semantics, and C++20/C# 13 lowering
- [`03-verification-strategy.md`](03-verification-strategy.md) — Three-layer Lean 4 + Z3 + Rattle verification architecture
- [`04-syntax-semantic-conversion.md`](04-syntax-semantic-conversion.md) — Lexing, parsing, structured pretty-printing, and validation
- [`05-execution-plan.md`](05-execution-plan.md) — Phased implementation & verification gates (`Phase 0`–`Phase 5`)
- [`phase0-implementation/VERIFICATION-REPORT.md`](phase0-implementation/VERIFICATION-REPORT.md) — Ground-truth verification report
