# Ground-Truth Formal Verification Report (`Phase 0` – `Phase 6` + Dual-Agent `fable` A/B Duels)

**Date:** 2026-12-21  
**Status:** Ground-truth audit completed; all **21 Lean 4.16.0 proof modules** (`7` core + `14` independent `fable` Team A / Team B adversarial suites) kernel-verified live (`-DwarningAsError=true`, `0 sorry`s, `0` custom axioms); **AnTT Cubical Kernel** (`RoundtripProof.antt`, `0` holes) verified; multi-round Dual-Agent `fable` A/B red-teaming completed and hardened; live Z3 `5.5.0` + 4-way `Node.js` / `JS-MIR` / `Clang++` / `.NET 9` + Phase 6 byte-identical `JS ↔ C++20 / C# 13` round-trip verification executed from Phase 0 through Phase 6

---

## 1. Ground-Truth Host Toolchain Inventory

Every tool listed below is installed and executed **live** on this Darwin (`arm64-apple-darwin27.2.0`) host as well as in `.github/workflows/ci.yml`:

| Toolchain | Live Host Version & Path | Role in `babel-js` |
|---|---|---|
| **Lean 4** | `Lean (version 4.16.0, arm64-apple-darwin23.6.0, commit 128a1e6b0a82, Release)` (`/opt/homebrew/bin/lean`) | Kernel-checks all **21** self-contained `.lean` modules (`Init` + `Std.Tactic.BVDecide`, `0 sorry`s) |
| **AnTT** | `antt` cubical type-theory kernel (`build/antt-target/release/antt`) | Kernel-checks [`antt-roundtrip/RoundtripProof.antt`](../antt-roundtrip/RoundtripProof.antt) (`3,611` declarations admitted, `0` rejected, `0` holes) |
| **Z3** | `Z3 version 5.5.0 - 64 bit` (`/opt/homebrew/bin/z3`) | Proves `Z3_T01`–`Z3_T12` (`12/12 UNSAT`), `RT_Z01`–`RT_Z12` (`12/12` 4-gate meta-theorems), per-function symbolic `JS-MIR` TV, `12/12` mutants, and `54` programmatic A/B checks |
| **Rust** | `rustc 1.100.1 (20ddd0171 2026-11-25)` + `cargo` | Builds `#![forbid(unsafe_code)]` compiler (`babel-js`, `phase0`..`phase6`) + isolated `babel_js_roundtrip_verify` crate, `proptest` suites, and `-D warnings` Clippy gate |
| **C++20** | `Homebrew clang version 23.1.7` (`-std=c++20 -O2 -Wall -Wextra -Werror`) | Compiles freestanding emitted C++20 into native ARM64 Mach-O executables |
| **.NET / C# 13** | `.NET SDK 9.0.300` (`/usr/local/share/dotnet/dotnet build -c Release`) | Compiles self-contained emitted C# 13 into `.NET 9` assemblies |
| **Node.js** | `Node.js v22.23.0` | Executes ECMAScript reference oracle on all sample & negative/trap programs |

---

## 2. Mechanized Lean 4.16.0 Proof Inventory (`21 / 21` Kernel-Verified, `0 sorry`s)

### 2.1 Seven Core Metatheory Modules
| Module (`docs/verification-plan/...`) | Imports | Proof Holes | Key Kernel-Verified Theorems |
|---|---|---:|---|
| [`demo/ConstFold.lean`](../demo/ConstFold.lean) | `Init` | **0** | `eval_fold_add_step`, `constFold_correct` (parametric over `Int` and `Float`) |
| [`demo/BugDemo.lean`](../demo/BugDemo.lean) | `Init` | **0** | `constFoldSubBuggy_unsound`, `constFoldSubFixed_sound`, `strengthReduceBuggy_unsound`, `naiveDce_breaks_left_nested_seq` |
| [`demo/TestSuite.lean`](../demo/TestSuite.lean) | `Init` | **0** | `constFold_sound`, `test1`–`test5` (arbitrary depth $k$) |
| [`phase0-implementation/Complete.lean`](Complete.lean) | `Init` | **0** | `constFoldExpr_correct`, `constFoldStmt_correct`, `constFoldProgram_correct`, `demoProgram_runs_to_14` |
| [`phase0-implementation/DCE-Complete.lean`](DCE-Complete.lean) | `Init` | **0** | `eval_agree_used`, `agree_after_kept_assign`, `agree_after_dropped_assign`, `dceStmt_sim`, `dceProg_correct` |
| [`phase5-verification/JsMirRefinement.lean`](../phase5-verification/JsMirRefinement.lean) | `Init` + `BVDecide` | **0** | `lookup_buildCaptureRecord_none`, `closureConvert_body_sim`, `heap_alloc_preserves_existing`, `array_checked_index_safe`, `js_shift_mask_always_in_bounds`, `js_bitor_zero_idempotent`, `js_murmur3_rotl17_equiv`, `ctree_fault_absorbs`, `ctree_bind_assoc`, `rattleRefines_trans`, `rattleRefines_nonVacuous_exact`, `validated_advice_fallback_sound` |
| [`phase6-roundtrip/RoundtripBijection.lean`](../phase6-roundtrip/RoundtripBijection.lean) | `Init` + `BVDecide` | **0** | `decode_encodeCompactNat_prefix`, `decodeCompactNat_rejects_overlong`, `compact_bv32_roundtrip`, `decodePieces_encodePieces`, `roundtrip_byte_identical`, `cross_target_diamond_commutes`, `reverseChecked_rejects_tampered_live_body`, `nonvacuous_pool_coupled_roundtrip` |

### 2.2 Fourteen `fable` Dual-Agent A/B Formal Verification Modules (`docs/verification-plan/ab-duel/`)
Each formal verification phase (`Phase 0`–`Phase 6`) was audited by **2 independent `fable` model major agents** (`Team A`: True-Positive & `∃` Non-Vacuity Prover vs. `Team B`: False-Negative Red-Team Adversary):

| Phase | Team A (`fable` True-Positive & Non-Vacuity Module) | Team B (`fable` False-Negative Refutation Module) |
|---|---|---|
| **Phase 0** | [`ab-duel/Phase0TeamA.lean`](../ab-duel/Phase0TeamA.lean) — Parametric `NumOps` `constFoldStmt_sound`, `assigned_after` `dceOpt_sound`, canonical left-spine `cleanSkips_sound` + `dceHardened_sound` + 7 axiom-free `∃` witnesses | [`ab-duel/Phase0TeamB.lean`](../ab-duel/Phase0TeamB.lean) — 18 existential refutations (`+0.0` fold, `* 0.0` sign/trap erasure, orphan-`Assign` DCE, `fp.rem` vs `%`, `constFold` block-scope flattening, `SymSort::Val` narrowing) |
| **Phase 1** | [`ab-duel/Phase1TeamA.lean`](../ab-duel/Phase1TeamA.lean) — Polymorphic `Cell_<T>` `closureConvert_stmt_sim`, hybrid `captured ∩ assigned` boxing, `nested_closure_mutated_param_sim`, `fnwrap_zero_capture_closure_sim`, `seqFromVec_evalStmtWith_sound` + 10 `∃` witnesses | [`ab-duel/Phase1TeamB.lean`](../ab-duel/Phase1TeamB.lean) — 16 axiom-free refutations (impure/trapping-arg inlining, unboxed capture, UTF-8 byte-slice boundary, structural/nominal alias mismatch, symbol collisions) |
| **Phase 2** | [`ab-duel/Phase2TeamA.lean`](../ab-duel/Phase2TeamA.lean) — `tryAllocWithStride_checked_monotone`, `bv64_checked_alloc_strict_lt`, constructive `execReach_iff_reach`, `collectGarbage_isomorphic_and_complete`, `verifyGcIsomorphism_implies_bijection_and_guards` + 6 `∃` witnesses | [`ab-duel/Phase2TeamB.lean`](../ab-duel/Phase2TeamB.lean) — 22 refutations (`u64` saturation/exhaustion, `$`/`_` UF collision, `RecordLit` effect ordering, `SymSort::Val` erasure, arena bounds & root order) |
| **Phase 3** | [`ab-duel/Phase3TeamA.lean`](../ab-duel/Phase3TeamA.lean) — 10 `BVDecide` bitwise/Murmur3 theorems, Floyd-Hoare total correctness, `while_continue_executes_step_before_recond`, `strip_types_for_node_mir_simulation` + 4 `∃` suites | [`ab-duel/Phase3TeamB.lean`](../ab-duel/Phase3TeamB.lean) — 14 refutations (`-0.0 == +0.0` bypass, shadowed-`Let` sort clobber, nested `step` `Break`/`Continue` escape, `f64` `2^53` precision threshold) |
| **Phase 4** | [`ab-duel/Phase4TeamA.lean`](../ab-duel/Phase4TeamA.lean) — `mixed_program_fallback_sound`, `'Z'`-escaped `sanitizeIdent_injective` & `"__"`-freedom, NUL-safe `evalEmitCppStrLit_exact`, `\uXXXX` `unescapeCsStrBytes_left_inverse`, `recomputeFinalAxioms_needsNoMore_baseline` + witnesses | [`ab-duel/Phase4TeamB.lean`](../ab-duel/Phase4TeamB.lean) — 24 zero-axiom refutations (mutual-recursion unfolding circularity, `$`/`_` UF collision, C# `U+2028`/`CS1010` line separators, `void` ternary, post-return type check) |
| **Phase 5** | [`ab-duel/Phase5TeamA.lean`](../ab-duel/Phase5TeamA.lean) — `multiSeed_fourWay_exact_collapse`, `encodeKey_injective`, 9-gate `recheck_full_gate_sound`, `registerAtomicFull_*`, 7-phase `phase5WholeSuiteGate_sound`, `sealReceipt_injective` + 10 `∃` witnesses | [`ab-duel/Phase5TeamB.lean`](../ab-duel/Phase5TeamB.lean) — 18 pure-`Init` refutations (immediate-`Overflowed` vacuity, `$`/`_` dual-oracle bypass, wiped `required_axioms`, unsealed corpus/trace substitution) |
| **Phase 6** | [`ab-duel/Phase6TeamA.lean`](../ab-duel/Phase6TeamA.lean) — 42 theorems & 7 `∃` witnesses: byte-exact `compact.rt` LE `BitVec 32` uniqueness, lossless `lexJsLosslessBytes`, 3-pool `BJR1` wire round-trip, cross-target diamond, `VerifierDoor` acceptance | [`ab-duel/Phase6TeamB.lean`](../ab-duel/Phase6TeamB.lean) — 21 refutations (`VF_01..VF_12` threat classes + `<` arg splitting, higher-order `std::function`, footer-in-string, `U+2028`/bare-`\r` Trojan comments, `"The Net"` comment spoofing, canonical `BJR1` lock) |

---

## 3. Defects Exposed by Dual-Agent A/B Red-Teaming & Hardened in `sources/`

1. **Orphan `Assign` After `Let` Deletion (`opt/mod.rs` & `verify/z3_smt.rs`):** `dce_stmt` now tracks `assigned_after` + `(break_live, continue_live)` + post-exit pruning so `Let` declarations targeted by surviving `Assign`s are never orphaned and loop exits preserve live writes; `verify_mir_local_decls` rejects undeclared `Assign`s, duplicate/shadowed `Let`s, `If`-scope leaks, and unenclosed `Break`/`Continue`.
2. **World-Threaded & Label-Exact Z3 Symbolic Validator (`verify/z3_smt.rs`):** `SymEncoder` threads `world` through `ArrayGet` (recording OOB guards via `uf_arrget_guard`), `ArrayLen`, `RecordGet`, `AllocRecord`/`AllocArray`/`MakeClosure` (`uf_alloc_step` freshness), `Call`/`CallClosure`, and short-circuit `&&`/`||`/`?:`; encodes length-prefixed field/capture/record labels and sorts; checks `Let`/`Assign`/`Print` sorts; forbids cyclic/self `Call` unfolding while allowing nested effect-free pure call unfolding; implements exact ECMA-262 truncated `%` (`z3_js_fmod`) and `QF_FPBV` `js_to_bv32` with `(define-fun ssa_N ...)` hash-consed DAG sharing.
3. **IEEE-754 Observational `Eq` on `MirExpr` (`ir/mod.rs`):** Replaced derived `f64` `PartialEq` (where `-0.0 == +0.0` was `true` and `NaN == NaN` was `false`) with bit-exact observational `PartialEq`/`Eq` across `MirExpr`, `MirStmt`, `MirFunction`, and `MirProgram`.
4. **Shadow GC Root Stack, Arena Bounds & Checked `BlockId` (`ir/interp.rs`, `ir/heap.rs`):** Added `Vm::shadow_roots` pinning all intermediate `RuntimeVal::Ptr` values across nested expressions (`gc_stress_interval = 1` verified), `try_alloc_with_stride` (`checked_add`), and `verify_gc_isomorphism` checks for `after.next_id >= before.next_id`, `a_id < after.next_id`, and `after.live_count() == rev.len()`.
5. **Closure Capture `captured ∩ assigned` + Nested Closure Parameter Boxing (`ir/lower.rs`, `frontend/typecheck.rs`, `frontend/parser.rs`):** Boxes both outer-mutated captured bindings and mutated closure parameters into `Cell_<T>`, mangles full `MirType`s into `AnonRec_*`/`Cell_*`, and rejects duplicate `type` aliases, duplicate parameters/fields, same-scope redeclarations, `void` value bindings, and missing non-`void` returns.
6. **C++20 / C# 13 UB-Free Lowering, Telescoping Z3 TV, `'Z'`-Escaped `smt_ident_seg` & Sealed `recheck` (`backend/`, `opt/`, `verify/`):** Pre-cast array bounds checks (`idx >= static_cast<double>(arr->size())` / `idx >= (double)arr.Count`), bijective `'Z'`-escaped `sanitize_ident` and `smt_ident_seg` (eliminating `'$'`-vs-`'_'` UF collisions), telescoping `accepted_prog` validation in `optimize_with_z3_gate` (blocking mutual-recursion cycles), NUL-safe C++20 `std::string(lit, len)` & `U+0085`/`U+2028`/`U+2029`-safe C# 13 `\uXXXX` escaping, UTF-8 byte-safe JS lexing, nominal `RecordLit` hint resolution, and source+trace-bound `receipt_sha256`.
7. **Phase 6 Round-Trip Decompiler & `Door::exchange` Hardening (`backend/roundtrip.rs`, `roundtrip-verify/`, `verify/rattle_roundtrip.rs`):** Separated expression-level argument splitting from generic `<...>` type parameter splitting (`[1 < 5, true]`), angle-depth-0 `std::function<...>` higher-order type parsing, line-anchored comment-role footer detection, exact function-boundary synthetic trailer stripping, `U+2028`/`U+2029`/bare-`\r` Trojan line-terminator rejection, `LiveCode`-masked `"The Net"` outline checking, exact `crlf_mode` parity, strict sorted/unique `BJR1` axiom & payload re-encoding locks, exact unsat-core atom matching + LIFO pushdown `RT_Z10`, and live `clang++ -Werror` / `dotnet` execution of round-trip `.cpp`/`.cs` files with footers intact.

---

## 4. Live Verification Summary (`make verify`)

- **Lean `4.16.0` Kernel & Rattle Meta-Verification Gate:** `21 / 21` standalone modules (`-DwarningAsError=true`, `0` proof holes, `0` custom axioms) + `babel-js-lean` (`28` pinned theorems, `trustLevel = 0` `Lean.Environment.replay`, `248 / 248` adversarial poison meta-tests caught, `[propext, Quot.sound]` only, `634` live Rust ↔ Lean differential vectors)
- **AnTT Cubical Kernel Gate (`RoundtripProof.antt`):** `3,611` declarations admitted, `0` rejected, `0` holes
- **Z3 `5.5.0` Theorem Gate (`Z3_T01`–`Z3_T12` + 4-Gate `RT_Z01`–`RT_Z12`):** `12 / 12 UNSAT` + `12 / 12` 4-gate (`Q1`+`Q2`+`Q3`+`Q4`) + `20` corpus MIR functions TV-validated
- **4-Way Corpus Refinement (`Node.js` ↔ `JS-MIR` x4 seeds ↔ `Clang++ C++20` ↔ `.NET 9 C# 13`):** `8 / 8` passed (`NonVacuousProgress = true`)
- **Phase 6 Symmetric Byte-Identical Source Gates (`JS <=> C++20` & `JS <=> C# 13` + Cross-Target Diamonds):** `8 / 8` `JS -> C++20 -> JS` (`[u8] == [u8]`) + `8 / 8` `C++20 -> JS -> C++20` (`[u8] == [u8]`, both `BJR1` & native/BOM/CRLF/comment `.cpp`) + `8 / 8` `JS -> C# 13 -> JS` (`[u8] == [u8]`) + `8 / 8` `C# 13 -> JS -> C# 13` (`[u8] == [u8]`, both `BJR1` & native/BOM/CRLF/comment `.cs`) + `173 / 173` hostile converters caught × `12 / 12` verifier faults witnessed (`statement-faults` `GREEN`)
- **Rattle Threat-Model Guards:** `ids.rt = true`, `.verdict.axioms = true`, `recheck = true`, `neg/trap = 6/6`, `fuzz = 16/16`, `mutants = 12/12` caught, `ab_duels = 7/7` passed (`54/54` programmatic obligations)
- **Machine-Readable Receipts:** `build/reports/phase5-verification-receipt.json` & `build/reports/phase6-roundtrip-receipt.json`
