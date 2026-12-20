# Rattle, `babel`, and `babel-js`: Common Research and Direct Applications

*Analysis Date: 2026-12-20. Grounded in direct source inspection of `/Users/matthew/Documents/GitHub/rattle`, `/Users/matthew/Documents/GitHub/babel`, and `/Users/matthew/Documents/GitHub/babel-js`.*

---

## 1. Three-Project Architectural Alignment

All three local repositories address verified compilation with complementary targets:

| Dimension | `rattle` (`~/Documents/GitHub/rattle`) | `babel` (`~/Documents/GitHub/babel`) | `babel-js` (`~/Documents/GitHub/babel-js`) |
|---|---|---|---|
| **Source Language** | Rattle (`.rt`, Rust-like + dependent contracts) | C++23 / `Babel-R` (`.bab`) | Typed JavaScript / TypeScript strict subset (`.js`) |
| **Canonical IR** | Structured **MIR** (`17` `Statement`s, `14` `Ty`s, no basic blocks) | Canonical **Babel AST / Subset IR** (`#cfg`, marks, `checked`) | Structured **`JS-MIR`** (typed, closure-converted, structured `If`/`While`/`Seq`/`Ret`) |
| **Target Outputs** | x86-64 Linux 6.18 ELF executable bytes | C++20 modules/headers + `#![forbid(unsafe_code)]` Safe Rust | **C++20 source + Native ARM64/x86_64 binary (`clang++`)** and **C# 13 / .NET 9 binary (`dotnet`)** |
| **Universal Metatheory** | AnTT (`20,566` `.antt` files in `rattle/`) + Lean 4 (`x86-model`, `antt-proved`) | Lean 4 (`BabelRustSim.lean`, 19 sections, `0 sorry`s) | Lean 4 (`docs/verification-plan/**/*.lean`, `Init` + `BVDecide`, `0 sorry`s) |
| **Live Automated Verifier** | `RattleChecker` + `grind`/`omega` + Rideau–Leroy `check_alloc` | Z3 `5.5.0` (`QF_FPBV`/Hoare/LLVM-IR TV) + `babel rattle-formal-verify` | Z3 `5.5.0` (`QF_FPBV`/`QF_BV`/Hoare/IR TV) + 4-way `IsCompiledFrom` runner |
| **Execution Oracles** | `compiler/interpreter` (`SplitMix64`) + `x86-run` | `subset interpret` $\leftrightarrow$ `rustc 1.100.1` $\leftrightarrow$ `clang++ 23.1.7` | `Node.js v22.23.0` $\leftrightarrow$ `JS-MIR` (`SplitMix64`) $\leftrightarrow$ `clang++ 23.1.7` $\leftrightarrow$ `dotnet 9.0.300` |

---

## 2. Exact Rattle Mechanisms Adopted in `babel-js`

### 2.1 Structured MIR (`rattle/logic/semantics/language/src/Syntax.antt`)
Rattle avoids unstructured CFG `goto` graphs in MIR: control flow is expressed through structured statements (`cond`, `switch`, `block`, `loop`, `exit depth`, `return`), while pure `Local`s hold mathematical values and only explicit `with_storage` allocates monotonic `BlockId` memory.
- **Direct application in `babel-js`:** `JS-MIR` keeps structured `If`, `While`, `Break`, `Continue`, `Seq`, `Let`, `Assign`, and `Return` statements alongside explicit monotonic `BlockId` heap operations (`AllocArray`, `ArrayGet`, `ArraySet`, `AllocRecord`, `RecordGet`, `RecordSet`, `AllocClosure`, `CallClosure`). Because structured control flow is preserved in `JS-MIR`, both `emit_cpp` and `emit_csharp` emit readable, structured `if` / `while` / `break` / `continue` code with zero irreducible-CFG reconstruction.

### 2.2 6-State Process `Behavior` + `NonVacuousProgress` (`refinement/behavior/src/Behavior.antt`)
Rattle defines observable process outcomes over six states (`Running`, `Deadlocked`, `Panicked`, `Overflowed`, `Exited(code)`, `Crashed`) and proves `IsCompiledFrom`: if the MIR specification does not `Crash` (UB), the compiled target either `Overflows` (resource exhaustion with a valid prefix trace) or matches `spec`'s exact trace and exit status.
- **Direct application in `babel-js`:** `JS-MIR` evaluates every program to `ExecSnapshot { status, return_value, stdout_trace }` and checks:
  1. `rattle_refines(spec, target)` across `JS-MIR`, `Node.js`, `C++20`, and `C# 13`; and
  2. `NonVacuousProgress` (`target.status != Overflowed`) on all standard corpus programs so trivial immediate-abort implementations are rejected.

### 2.3 Canonical `maybe_nan` & Explicit Arithmetic Modes (`Syntax.antt`, `Floats.antt`)
JavaScript `number` arithmetic (`IEEE-754 binary64`) and bitwise `ToInt32` semantics contain subtle traps that naive compiler passes get wrong:
- `-0.0 + 0.0 = +0.0` (so `x + 0.0 -> x` is **unsound** when `x = -0.0`, whereas `x + (-0.0) -> x` is sound!);
- `NaN * 0.0 = NaN` and `-1.0 * 0.0 = -0.0` (so `x * 0.0 -> 0.0` is **unsound**!);
- `NaN === NaN` is `false`, whereas `-0.0 === +0.0` is `true`;
- `a >> b` shifts signed `int32_t` by `(b & 31)`, while `a >>> b` shifts unsigned `uint32_t` by `(b & 31)` and widens back to `f64` (`-1 >>> 0 === 4294967295`).
- **Direct application in `babel-js`:** `JS-MIR` separates `f64` IEEE-754 ops from `i32`/`u32` `ToInt32` bitwise ops, encodes them bit-precisely in Z3 `QF_FPBV` and `QF_BV`, and emits matching C++20 and C# 13 helper intrinsics.

### 2.4 Untrusted Optimizer "Advice" + Verified Validator + Baseline Fallback (`codegen/`, `fallback/`)
Following Rattle's `check_alloc` / `check_reshape` / `backend/fallback/` design and `babel`'s `RT_Z13`:
- Every `JS-MIR` optimization pass (`const_fold`, backward-liveness effect-safe `dce`, `algebraic_simplify`, `inline_small`) is treated as untrusted **advice**.
- Before accepting the optimized function, `babel-js` runs its Z3 SMT translation validator (`validate_ir_opt_z3`) on `(before_ir, after_ir)`.
- If Z3 returns `UNSAT`, the optimized `JS-MIR` is accepted with a formal proof receipt; if Z3 returns `SAT` or `UNKNOWN`, `babel-js` deterministically logs the fallback and emits code from the unoptimized baseline `JS-MIR`.

### 2.5 Identifier Collision Table (`ids.rt`), `.verdict.axioms` (`abi/ffi/`), and `recheck` (`bootstrap/recheck/`)
- **`PathIdOriginTable` (`ids.rt`):** Tracks every lowered JS/IR symbol and mangled C++/C# identifier `(hash_id -> canonical_origin)` using 64-bit FNV-1a and 32-bit Murmur3, rejecting collisions, reserved keywords/root IDs, and cyclic scope chains.
- **`.verdict.axioms` FFI Ledger:** Records every host intrinsic (`console.log`, math intrinsics) used by a program and enforces `NeedsNoMore` (optimizations never introduce host calls absent from source) plus explicit allowlist verification.
- **Standalone Dual-Oracle Verdict Rechecker (`recheck`):** Seals verdicts with SHA-256 over `(source, axioms, target_tier, max_depth)` and independently re-verifies emitted artifacts via Z3 TV + multi-seed `SplitMix64` interpretation, rejecting tampered IR or stale cache keys.

### 2.6 Adversarial Mutant Suite (`M01`–`M12`) to Falsify Vacuity
Following Rattle's soundness-ledger red-teaming, Google `Anneal` Principle #3, and `babel` `RV-7`:
- `babel-js` continuously injects 12 concrete compiler/optimizer/threat-model defects (reversed subtraction fold, unsound `x + 0.0 -> x`, unsound `x * 0.0 -> 0.0`, left-nested `Seq` DCE bug, impure dead-assignment DCE bug, unmasked shift count, signed `>>>` bug, off-by-one `<= len` array bounds check, closure value-copy vs. mutable cell bug, unlisted FFI axiom, forced 6-bit hash collision, and stale cache digest) and verifies that Z3 / `recheck` catches **12 / 12** with concrete witnesses.

---

## 3. Techniques Deliberately Not Imported from Rattle

| Rattle Component | Size in `rattle` | Why `babel-js` Does Not Need It |
|---|---|---|
| Custom proof assistant (`antt/`) | `1.23M` LOC Rust + `148K` LOC stdlib | Lean 4 (`Init` + `BVDecide`) + Z3 `5.5.0` already exist and require zero custom prover maintenance |
| Concurrent separation logic & `.old`/`.new` loans (`rattle/logic/`) | `394K` LOC `.antt` | Typed JS subset is sequential and garbage-collected (no manual `free`, raw `*mut T`, or `&mut` reborrowing) |
| Direct x86-64 ISA & Linux 6.18 ELF proof (`x86-model/` + `backend/x86`) | `227K` LOC `.lean`/`.antt` | `babel-js` targets portable C++20 (`clang++`) and C# 13 (`dotnet`), validated end-to-end by 4-way execution + Z3 TV |
| Self-hosting 6-stage bootstrap (`bootstrap/`, `reference/`) | `63.6K` LOC `.antt` + 4–6h build | `#![forbid(unsafe_code)]` Rust compiler builds in seconds via Cargo |

---

## Sources

- `/Users/matthew/Documents/GitHub/rattle/rattle/{logic/semantics/**,compiler/backend/**,compiler/cli/rattle/src/ids.rt,bootstrap/recheck/**,docs/THREAT_MODEL_DETAILS.md}`
- `/Users/matthew/Documents/GitHub/babel/{docs/research/concepts/rattle-verification-methodology-and-babel.md,sources/babel-subset/src/formal_rattle.rs,harness/subset/formal/BabelRustSim.lean}`
- `/Users/matthew/Documents/GitHub/babel-js/{sources/**,docs/verification-plan/**}`
