# Rattle Investigation: Key Learnings for `babel-js`

*Date: 2026-12-20. Synthesized from ground-truth inspection of `/Users/matthew/Documents/GitHub/rattle` and the live verification architecture in `/Users/matthew/Documents/GitHub/babel`.*

---

## Executive Summary

Auditing Anthropic's `rattle` repository (`40,533` `.antt` files / `9.56M` LOC, `7,643` `.rt` files / `1.31M` LOC, `2,037` `.rs` files / `1.27M` LOC, `643` `.lean` files / `100.1K` LOC) alongside the sibling `babel` repository (`babel subset-formal-verify` and `babel rattle-formal-verify`) yields ten concrete architectural lessons that directly reshape `babel-js` (`Typed JavaScript → Structured JS-MIR → C++20 / C# 13 / Native Executable`).

---

## Ten Ground-Truth Findings & Architectural Corrections

### 1. Structured IR (`JS-MIR`) Beats Both Unstructured CFGs and the "LLVM-to-C++/C#" Myth
- **Ground truth in Rattle:** Rattle's MIR (`rattle/logic/semantics/language/src/Syntax.antt`) has **no basic blocks and no terminators** — it uses structured statements (`cond`, `switch`, `block`, `loop`, `exit depth`, `return`, `with_storage`).
- **Ground truth in LLVM & `babel`:** Contrary to earlier `babel-js` draft plans, **Clang/LLVM does not generate C++ or C# from LLVM IR** (LLVM removed its legacy `-march=cpp` API emitter in LLVM 3.9 in 2016 and has never had a C# backend). As demonstrated in `babel` (`Canonical Babel AST` lowering directly to C++20 and Safe Rust), `babel-js` must use a **single typed, structured intermediate representation (`JS-MIR`)** as its semantic hub, emitting **idiomatic C++20** (compiled to native code by `clang++`) and **idiomatic C# 13** (compiled by `dotnet`) directly.

### 2. Separate Trusted Surface Parsing/Typing from the Verified IR Core
- **Ground truth in Rattle:** While `compiler/syntax`'s parser is proved against `specs/Grammar.antt`, surface Rattle has no formal semantics; lowering `.rt` to MIR is trusted, and all functional/backend proofs start at MIR.
- **Application to `babel-js`:** Enforce strict static typing and subset restrictions (`no eval`, `no Function`, `no Proxy`, `no var`, `no ==`, `no async`) in a clean recursive-descent frontend, and concentrate formal verification on **`JS-MIR` operational semantics, optimization passes, and C++20/C# 13 lowering**.

### 3. Untrusted "Advice" Optimizers + Verified Validators + Same-ABI Baseline Fallback
- **Ground truth in Rattle:** Rattle repeatedly pairs untrusted heuristic algorithms with compact verified validators and baseline fallback:
  - Polonius `borrowck` (`untrusted`) $\to$ `RattleChecker` computational certificate (`checker_is_sound`);
  - 12-round graph register allocator (`alloc`, `untrusted`) $\to$ Rideau–Leroy `check_alloc` dataflow validator;
  - O3 `simplify` reshaping $\to$ `check_rename`/`check_reshape` with rollback, plus per-function fallback from `codegen/optimizing` to `codegen/baseline` (`backend/fallback/`).
- **Application to `babel-js`:** Gate every `JS-MIR` optimization pass (`const_fold`, backward-liveness `dce`, `algebraic_simplify`, `inline_small`) behind a Z3 SMT translation-validation check (`UNSAT`), falling back automatically to unoptimized `JS-MIR` if any transformation is not proved equivalent.

### 4. Close the Resource-Exhaustion & Precondition Vacuity Loophole (`NonVacuousProgress` + Mutants)
- **Ground truth in Rattle & `babel`:** Rattle's `THREAT_MODEL_DETAILS.md` candidly notes that `IsCompiledFrom` permits `stack_overflow`/`table_overflow`, so a binary that immediately traps on entry trivially refines any contract unless progress is witnessed; similarly, `antt/docs/soundness-ledger.md` records 591 historical "wrong yeses" (31 false statements checked). Both Google `Anneal` and `babel` (`M01`–`M20`, `RM_01`–`RM_13`) pair `UNSAT` proofs with:
  1. **`NonVacuousProgress` (`status != Overflowed`)** witnessed by real execution within budget; and
  2. **Adversarial Compiler Mutants** proving that injected codegen/optimizer bugs produce concrete `SAT` counterexamples rather than vacuous `UNSAT`.
- **Application to `babel-js`:** Require both `IsCompiledFrom` 4-way behavioral refinement (`Node.js` $\leftrightarrow$ `JS-MIR` $\leftrightarrow$ `Clang++ C++20` $\leftrightarrow$ `.NET 9 C#`) with `NonVacuousProgress` AND a mandatory adversarial mutant gate (`M01`–`M12`, `100% SAT`/refused).

### 5. Pair Universal Lean 4 Metatheory with Live Z3 `QF_FPBV`/`QF_BV` Verification
- **Ground truth on tools:** Building a custom proof assistant like AnTT required `1.22M` raw lines of Rust (`501,743` code lines) plus `147,966` lines of core AnTT libraries (`lib` + `port`). Meanwhile, as documented in `babel/docs/research/concepts/formal-verification-lean-and-models.md`, **Lean 4** (`Init` + `Std.Tactic.BVDecide`) excels at universal $\forall$-AST structural inductions (`0 sorry`s, checked in CI), while **Z3 5.5.0 (`QF_FPBV` + `QF_BV` + Floyd-Hoare VCs)** runs live on macOS/Linux in milliseconds and natively decides IEEE-754 `Float64` (`-0.0`, `NaN`, subnormals) and 32-bit `ToInt32` bitwise semantics where Lean 4's `Float` is opaque FFI.
- **Application to `babel-js`:** Use Lean 4 (`Init` + `Std.Tactic.BVDecide`, zero `sorry`) for universal inductive metatheorems and live Z3 5.5.0 for IEEE-754, `ToInt32`, Hoare loop VCs, and per-compilation translation validation — stating honestly whenever `lean` is checked in CI vs. locally.

### 6. Explicit Arithmetic Modes & Canonical `maybe_nan` Handling
- **Ground truth in Rattle:** `Syntax.antt` and `Floats.antt` separate integer modes (`strict`, `wrapping`, `saturating`) and represent floating-point NaNs as canonical bitless `maybe_nan` in pure expressions, choosing payload bits (`choose ω`) only at raw-byte boundaries.
- **Application to `babel-js`:** Model ECMAScript `number` (`IEEE-754 binary64`) and `ToInt32` (`i32` modulo $2^{32}$ wrapping with `(b & 31)` shift masks, signed `>>` vs. unsigned `>>>`) explicitly in `JS-MIR` so C++20 (`int32_t`/`uint32_t`, `std::fmod`) and C# 13 (`int`/`uint`, `%`) agree bit-for-bit with Node.js/V8, including `-0.0` and `NaN` (`x + 0.0` does **not** fold to `x` because `-0.0 + 0.0 = +0.0`!).

### 7. Monotonic Heap `BlockId`s Without Rust Ownership Complexity
- **Ground truth in Rattle:** Rattle needs `386K` LOC of Nola separation logic and `.old`/`.new` ghost names because it verifies manual deallocation, `&mut` reborrows, and lock-free x86-TSO concurrency. Even so, its MIR heap (`memory/src/Memory.antt`) uses a simple, powerful invariant: **allocation `BlockId`s are monotonic and never reused**.
- **Application to `babel-js`:** Because Typed JavaScript is sequential and garbage-collected, `babel-js` needs **no** borrow checker, step-indexing, or weak-memory logic — only a monotonic-`BlockId` heap for arrays, records, and closure environments, bounds-checked indexing (`Panicked` on OOB), and a mark-compact collector verified by a reachable-graph isomorphism checker.

### 8. DCE Requires Backward Liveness *and* an Explicit Purity/Totality Guard
- **Ground truth exposed by auditing `babel-js` Phase 0:** Naive `dce` over `Seq(s1, s2)` fails in three ways if (a) `s1` is itself a left-nested `Seq` whose assigned variable is used in `s2`, (b) `exec` compares full environments rather than observable return values/traces, or (c) `dce` drops an assignment whose RHS traps or mutates heap state.
- **Application to `babel-js`:** Thread live-variable sets backward from `Return`/heap writes across arbitrary nested `Seq`/`If`/`While` statements and eliminate dead bindings **only** when `is_pure_and_total(rhs)` holds.

### 9. Do Not Self-Host (`bootstrap.sh` Costs 6 Stages & 4–6 Hours)
- **Ground truth in Rattle:** Self-hosting required writing a second unverified compiler frontend in AnTT (`rattle/reference/`, `17,865` LOC), a fourth verified AnTT backend (`rattle/bootstrap/`, `45,779` LOC), a 6-stage `4–6 hour` bootstrap, and a separate `bootstrap/recheck` pipeline because `build/rattle` links unverified Rust `antt` + `musl`.
- **Application to `babel-js`:** Keep the compiler in `#![forbid(unsafe_code)]` Rust, avoiding self-hosting entirely.

### 10. Adopt Rattle's Audit Artifacts: `.verdict.axioms`, `ids.rt`, and Sealed `recheck`
- **Ground truth in Rattle & `babel`:** Rattle emits explicit `NAME.verdict.axioms` ledgers for foreign calls, checks symbol-hash collisions in `ids.rt`, and rechecks verdicts from clean artifacts in `bootstrap/recheck`.
- **Application to `babel-js`:** Emit JSON verification receipts with sealed SHA-256 cache keys (`source + tier + axioms`), `PathIdOriginTable` collision checks on mangled C++/C# identifiers, `.verdict.axioms` FFI allowlists, and standalone dual-oracle verdict rechecking.

---

## Summary Decision Matrix for `babel-js`

| Architectural Choice | Old Draft Plan (Flawed) | Redesigned Ground-Truth Plan |
|---|---|---|
| **IR Architecture** | Unspecified ANF -> LLVM IR | **Structured `JS-MIR`** (types, `ToInt32`, `maybe_nan`, monotonic `BlockId` heap, closures) |
| **C++ / C# Codegen** | Hallucinated "LLVM generates C++/C#" | **Direct `emit_cpp` (C++20 -> `clang++`) & `emit_csharp` (C# 13 -> `dotnet`)** |
| **Universal Proofs** | Unchecked `.lean` files with `Float` errors & `sorry` | **Valid Core Lean 4 (`Init` + `BVDecide`, `0 sorry`s)** checked in CI |
| **Live Machine Proofs** | None on host | **Live Z3 5.5.0 (`QF_FPBV`/`QF_BV`/Hoare TV) + 12/12 Adversarial Mutants** |
| **Behavioral Oracle** | Hardcoded Rust toy ASTs | **Live 4-Way Refinement (`Node.js` $\leftrightarrow$ `JS-MIR` $\leftrightarrow$ `Clang++` $\leftrightarrow$ `.NET 9`) + `proptest`** |

---

## Sources

- `/Users/matthew/Documents/GitHub/rattle/{README.md,antt/docs/soundness-ledger.md,rattle/docs/THREAT_MODEL_DETAILS.md}`
- `/Users/matthew/Documents/GitHub/rattle/rattle/{logic/semantics/language/src/Syntax.antt,compiler/backend/**,bootstrap/**}`
- `/Users/matthew/Documents/GitHub/babel/docs/research/concepts/{rattle-verification-methodology-and-babel.md,formal-verification-lean-and-models.md}`
