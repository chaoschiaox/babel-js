# Three-Layer Hybrid Verification Strategy (`babel-js`)

**Date:** 2026-12-20  
**Based on:** CompCert, CakeML, Alive2, R2C2, Anthropic Rattle (`IsCompiledFrom`, `RattleChecker`, `check_alloc`), and `babel` (`babel subset-formal-verify` & `babel rattle-formal-verify`)

---

## 1. Closing Both Verification Quantifiers

As established in the sibling `babel` verification architecture, proving a practical multi-target compiler correct requires closing **two complementary quantifiers** plus **adversarial vacuity falsification**:

1. **Universal Metatheory ($\forall P \in \text{Lang}, \forall \sigma \in \text{State}$ — Layer 1: Core Lean 4):**
   Proves by unbounded structural induction over AST depth, variable counts, and trace lengths that the *mathematical algorithms* (`constFold`, backward-liveness `dce`, closure capture-record projection, monotonic `BlockId` allocation, `ToInt32` shift masking, and `IsCompiledFrom` + `NonVacuousProgress` composition) are sound for **all** programs of arbitrary size.
   - Checked in GitHub Actions CI (`lean` on all 6 `.lean` files, **0 `sorry`s**).
2. **Per-Compilation Bit-Precise Validation ($\forall \vec{x} \in \{0,1\}^{64}$ on Actual Compiled Units — Layer 2: Live Z3 `5.5.0`):**
   Eliminates gaps between the Lean specification and the real Rust compiler (`sources/src/`), IEEE-754 `Float64` hardware edge cases (`-0.0`, `NaN`, subnormals), loop invariants, and target lowering by encoding actual `JS-MIR` functions before and after optimization into **Z3 `5.5.0` (`QF_FPBV`, `QF_BV`, `QF_AUFBV`)** in milliseconds.
   - Following Rattle's `backend/fallback/` design, any optimization pass whose Z3 check does not return `UNSAT` is automatically rolled back to unoptimized baseline `JS-MIR`.
3. **End-to-End Multi-Target Refinement & Vacuity Defense (Layer 3: Live 4-Way Oracles + `12/12` Mutants + `proptest`):**
   - Compiles and executes every sample and fuzzed program across **four real runtimes** (`Node.js v22.23.0`, `JS-MIR` x4 `SplitMix64` seeds, `Clang++ 23.1.7 -O2` native binary, and `.NET 9.0.300` C# binary), enforcing Rattle's 6-state `rattle_refines` relation and `NonVacuousProgress` (`status != Overflowed`).
   - Runs **12 adversarial compiler mutants (`M01`–`M12`)** proving that every injected arithmetic, IEEE-754, DCE, bitwise, bounds-check, closure, FFI-axiom, hash-collision, and cache-staleness bug is caught with a concrete `SAT` or refusal witness.

---

## 2. Layer 2 Detail: The 12 Live Z3 `5.5.0` SMT Theorems (`Z3_T01`–`Z3_T12`)

Executed live on every `make verify` / `cargo run --release --bin phase5`:

| ID | SMT Logic | Property Proved `UNSAT` Across All $2^{32}$/$2^{64}$ Inputs |
|---|---|---|
| `Z3_T01` | `QF_FPBV` | IEEE-754 `Float64` (`(_ FloatingPoint 11 53)` `RNE`) constant folding soundness (`+`, `-`, `*`, `/`, `===` with `fp.eq` handling `-0.0 == +0.0` and `NaN != NaN`) |
| `Z3_T02` | `QF_FPBV` | IEEE-754 algebraic identity exactness: `fp.add RNE x (-0.0) == x` holds for all finite/infinite `x` (preserving `-0.0`), whereas naive `x + +0.0 == x` and `x * +0.0 == +0.0` are refuted in `M02`/`M03` |
| `Z3_T03` | `QF_BV` | ECMAScript `ToInt32` / `ToUint32` bitwise lowering (`&`, `\|`, `^`, `~`, `<<`, `>>`, `>>>` with `b & 31` shift mask) bit-exact equivalence between JS spec, C++20 `int32_t`/`uint32_t`, and C# 13 `int`/`uint` |
| `Z3_T04` | `QF_BV` | Backward-liveness pure DCE equivalence across left-nested sequences `(x = e1; y = e2); z = x + a; return z` and variable shadowing |
| `Z3_T05` | `QF_AUFBV` | Closure-conversion environment-record / mutable-cell simulation (`env[slot]` load/store == lexical free-variable mutation) |
| `Z3_T06` | `QF_BV` | Bounds-checked array access (`0 <= idx && idx < len` in-bounds vs deterministic `Panicked` exit `101` on negative/OOB index — zero C++ UB) |
| `Z3_T07` | `QF_BV` (Hoare) | Inductive Floyd-Hoare loop verification (`Initiation ∧ Consecution ∧ RankingDecreases ∧ Postcondition`) for `while` summation `0..n` (`2 * acc == i * (i - 1)`) |
| `Z3_T08` | `QF_BV` | Rattle 6-state `ExecStatus` `rattle_refines` transitivity (`spec != Crashed ∧ refines(s0, s1) ∧ refines(s1, s2) => refines(s0, s2) ∧ s2 != Crashed`) |
| `Z3_T09` | `QF_BV` | `NonVacuousProgress` (`spec != Crashed ∧ tgt != Overflowed ∧ refines(spec, tgt) => tgt == spec`) + Choice-Tree `Fault` absorption |
| `Z3_T10` | `QF_BV` | `.verdict.axioms` `NeedsNoMore` monotonicity: verified optimizer passes never introduce host FFI axioms absent from the source function |
| `Z3_T11` | `QF_BV` | `ids.rt` `PathIdOriginTable` injectivity: distinct canonical symbol origins mapped to the same hash bucket are deterministically rejected |
| `Z3_T12` | `QF_BV` | Untrusted optimizer "advice" + sound Z3 validator + same-ABI baseline fallback preserves exact program semantics unconditionally |

---

## 3. Layer 3 Detail: The 12 Adversarial Compiler Mutants (`M01`–`M12`)

To guarantee our Z3 encodings and recheck gates are **non-vacuous**, `sources/src/verify/mod.rs` injects 12 real compiler defects and requires **100% detection (`12 / 12` caught)**:

1. **`M01` (`sub_reversed_fold`):** Constant-folds `a - b` as `b - a` $\to$ Z3 `QF_FPBV` synthesizes counterexample (`SAT`).
2. **`M02` (`ieee_add_pos_zero`):** Rewrites `x + 0.0 -> x` $\to$ Z3 `QF_FPBV` synthesizes `x = -0.0` (`-0.0 + +0.0 = +0.0`, bit-pattern mismatch `0x8000... != 0x0000...`, `SAT`).
3. **`M03` (`ieee_mul_zero_nan`):** Rewrites `x * 0.0 -> 0.0` $\to$ Z3 `QF_FPBV` synthesizes `x = NaN` (`NaN * 0.0 = NaN != 0.0`, `SAT`).
4. **`M04` (`naive_left_seq_dce`):** Uses local-sibling liveness on `Seq(Seq(x=42, y=7), ret x)` (the exact bug in the initial Phase 0 draft!) $\to$ Z3 `QF_BV` + execution refutes (`SAT`).
5. **`M05` (`impure_trap_dce`):** Eliminates dead assignment `let unused = arr[oob_idx]` whose RHS traps $\to$ Z3 refutes trap-erasure (`SAT`).
6. **`M06` (`unmasked_shift_ub`):** Emits C++ `a << b` without `b & 31` $\to$ Z3 `QF_BV` synthesizes `b = 32` (`SAT`).
7. **`M07` (`signed_ushr_bug`):** Lowers JS `a >>> 0` as signed `int32_t` instead of unsigned `uint32_t` $\to$ Z3 `QF_BV` synthesizes `a = -1` (`-1` vs `4294967295`, `SAT`).
8. **`M08` (`off_by_one_array_bounds`):** Uses `idx <= len` instead of `idx < len` $\to$ Z3 `QF_BV` synthesizes `idx = len` OOB read (`SAT`).
9. **`M09` (`closure_stale_value_copy`):** Copies mutated captured counter by value instead of shared heap cell $\to$ Z3 `QF_AUFBV` synthesizes 2nd-call divergence (`1` vs `2`, `SAT`).
10. **`M10` (`unlisted_ffi_axiom`):** Smuggles an undeclared host FFI call past `--axiom` allowlist $\to$ `.verdict.axioms` auditor refuses.
11. **`M11` (`forced_6bit_hash_collision`):** Forces 6-bit pigeonhole symbol-ID collision across 72 identifiers $\to$ `PathIdOriginTable` (`ids.rt`) refuses.
12. **`M12` (`stale_verdict_cache_tamper`):** Mutates optimization tier / tampered IR under an old cache key $\to$ `bootstrap/recheck` dual-oracle rechecker refuses.

---

## 4. Dual-Agent A/B Adversarial Verification Protocol (`sources/src/verify/ab_duel.rs`)

A formal verifier is itself code and specifications: an under-constrained SMT encoding can suffer **false negatives** (accepting a buggy optimization), while inconsistent preconditions (`false => anything`) cause **vacuous true positives** (`UNSAT` for the wrong reason).

Every formal verification phase (`Phase 0` through `Phase 5`) is therefore audited and gated by **two opposing verification teams (`Team A` vs. `Team B`)**:

| Role | Objective | Formal Obligations Enforced Per Phase |
|---|---|---|
| **Team A — True-Positive & Non-Vacuity Prover** | Prove that valid transformations are accepted and every theorem is **non-vacuous** | 1. **Precondition `SAT` Witness:** Every Z3 theorem's assumptions alone must check `sat` (ruling out contradictory axioms).<br>2. **Conclusion `UNSAT` Proof:** Negating the refinement/preservation claim under those assumptions must check `unsat`.<br>3. **Zero False Rejections:** Clean `JS-MIR` optimizations pass `validate_function_opt_z3` (`fell_back_to_baseline == false`) and 4-way execution (`Node.js` == `JS-MIR` == `Clang++` == `.NET 9`) with `NonVacuousProgress`. |
| **Team B — False-Negative Red-Team Adversary** | Attack the formal verifier itself to expose any **false negative** (an unsound pass or broken invariant accepted as valid) | Crafts phase-specific semantic-breaking mutations — reversed `Sub` folds, dead trapping `1 / 0`, swapped-argument inlining, stale value-copy closures, corrupted post-GC reachable graphs, wrong Floyd-Hoare loop invariants, dropped live assignments inside `While` loops, unsound `x + +0.0 -> x` at `-0.0`, injected `Print` side effects, immediate-`Overflowed` vacuity binaries, smuggled FFI axioms, symbol hash collisions, and stale cache seals — requiring **100% rejection (`0` false negatives)**. |

Run the programmatic A/B duel across all 6 phases at any time via:
```bash
./build/artifacts/babel-js ab-duel
```

---

## Related Documents

- [`02-core-ir-design.md`](02-core-ir-design.md) — `JS-MIR` syntax and semantics
- [`05-execution-plan.md`](05-execution-plan.md) — Phased implementation in `sources/`
- [`phase0-implementation/VERIFICATION-REPORT.md`](phase0-implementation/VERIFICATION-REPORT.md) — Measured verification results
