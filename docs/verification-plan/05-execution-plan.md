# Step-by-Step Phased Implementation & Verification Plan (`Phase 0` – `Phase 6`)

**Date:** 2026-12-21  
**Status:** **ALL 7 PHASES (`Phase 0` through `Phase 6`) IMPLEMENTED AND GATED BY FORMAL VERIFICATION IN `sources/`**

---

## Overview of the Seven Executed Phases

Each phase builds strictly on the verified foundation of the previous phase, pairing `#![forbid(unsafe_code)]` Rust code in `sources/src/`, Core Lean 4 metatheory (`22` modules = `8` core + `14` `fable` A/B duels, `0 sorry`s) in `docs/verification-plan/`, live Z3 `5.5.0` SMT verification, and executable binary demonstrations (`phase0`..`phase6` and `babel-js`).

| Phase | Binary Target | Core Capability Delivered | Formal Verification Gate | Status |
|---|---|---|---|---|
| **Phase 0** | `phase0` | Core expressions (`Num`, `Bool`, `Add`, `Sub`, `Mul`, `Eq`, `Ite`), total return-value `Stmt`s, bottom-up `const_fold`, repaired backward-liveness pure `dce` | Lean `Complete.lean` & `DCE-Complete.lean` (`0 sorry`s) + `proptest` + Z3 `Z3_T01`/`Z3_T04` | **Complete & Verified** |
| **Phase 1** | `phase1` | Typed JS lexer/parser/typechecker, top-level functions, recursion, nested closures + mutable upvalues, ANF + closure conversion, small-function inlining | Lean `closureConvert_body_sim` (`0 sorry`s) + Z3 `Z3_T05` + `M09` mutant check | **Complete & Verified** |
| **Phase 2** | `phase2` | Monotonic `BlockId` heap, bounds-checked `Array<T>`, structural `Record`s, strings, mark-compact GC + reachable-graph isomorphism verifier | Lean `heap_alloc_preserves_existing` & `array_checked_index_safe` + Z3 `Z3_T06` + GC isomorphism check | **Complete & Verified** |
| **Phase 3** | `phase3` | Structured control flow (`if`/`else`, `while`, `for` with `continue` step, `break`), step/recursion fuel (`Overflowed` vs `NonVacuousProgress`), Floyd-Hoare Z3 loop verifier | Z3 Hoare loop VCs (`Z3_T07`) + `ToInt32` bitwise laws (`Z3_T03`, Lean `bv_decide`) | **Complete & Verified** |
| **Phase 4** | `phase4` | Direct C++20 emitter (`emit_cpp` → `clang++ -O2` native binary), C# 13 emitter (`emit_csharp` → `dotnet` `.NET 9` binary), per-function Z3 TV + Rattle baseline fallback | Lean `validated_advice_fallback_sound` + Z3 per-function TV (`Z3_T12`) + `clang++`/`dotnet` compilation | **Complete & Verified** |
| **Phase 5** | `phase5` / `babel-js` | End-to-end 8-program `.js` corpus, 4-way `IsCompiledFrom` + `NonVacuousProgress` (`Node.js` ↔ `JS-MIR` x4 seeds ↔ `Clang++` ↔ `.NET 9`), `ids.rt` collision table, `.verdict.axioms`, `recheck`, seeded fuzzer, `12/12` mutants (`M01`–`M12`), JSON receipt | `12/12` Z3 `UNSAT`, `12/12` mutants `SAT`/refused, `8/8` 4-way corpus + negative rejection suite, `build/reports/phase5-verification-receipt.json` | **Complete & Verified** |
| **Phase 6** | `phase6` / `babel-js` | Byte-identical `JS ↔ C++20 / C# 13` bidirectional round-trip (`--roundtrip` & `reverse`), live C++20 & C# 13 `JS-MIR` decompilers, pool-coupled `BJR1` `compact.rt` CST codec, zero-shared-code `babel_js_roundtrip_verify` `Door::exchange` firewall, `12×12` `statement-faults` matrix | Lean `RoundtripBijection.lean` + `Phase6Team{A,B}.lean` + AnTT `RoundtripProof.antt` + `12/12` 4-gate Z3 `RT_Z01..RT_Z12` + `build/reports/phase6-roundtrip-receipt.json` | **Complete & Verified** |

---

## Detailed Phase Specifications

### Phase 0: Foundation — Sound Constant Folding & Backward-Liveness DCE
- **Rust implementation:** `sources/src/phase0/core_ir.rs` & `sources/src/phase0/main.rs`
- **Key repairs over initial draft:**
  1. `Stmt::Ret(e)` evaluates `e` and returns `Outcome::Ok(Some(v))` (never ignoring return expressions).
  2. `dce` threads `HashSet<String>` live variables **backward** across `Stmt::Seq(s1, s2)` (`s2` analyzed first, feeding `live_mid` into `s1`) and `Stmt::If`, and drops unused assignments **only** when `is_pure_and_infallible(env_types, &e)` holds.
  3. Randomized `proptest` suites verify `run_program(orig) == run_program(dce(const_fold(orig)))` across hundreds of generated nested programs.

### Phase 1: Typed JS Frontend, Functions, Closures & Inlining
- **Rust implementation:** `sources/src/frontend/` (`lexer.rs`, `parser.rs`, `typecheck.rs`), `sources/src/ir/` (`closure.rs`), `sources/src/opt/` (`inline_small`)
- **Capabilities:** Parses TypeScript-annotated `.js` files, enforces strict types and subset refusals (`eval`, `Function`, `Proxy`, `var`, `==`, `async`), lifts nested closures (`makeCounter`, higher-order combinators) into closed functions + shared capture cells, and proves equivalence against lexical evaluation.

### Phase 2: Monotonic `BlockId` Heap, Arrays, Records, Strings & Verified GC
- **Rust implementation:** `sources/src/ir/heap.rs` & `sources/src/ir/interp.rs`
- **Capabilities:** Monotonic `BlockId` allocation, bounds-checked `Array<T>` (`arr[i]`, `arr[i] = v`, `arr.length`, `arr.push(v)`), structural `Record` field reads/writes, string concatenation/length, and mark-compact `collect_garbage` paired with `verify_gc_isomorphism` checking bijective preservation of the root-reachable object graph.

### Phase 3: Structured Loops, `ToInt32` Bitwise Ops & Floyd-Hoare Loop Proofs
- **Rust implementation:** `sources/src/ir/interp.rs` & `sources/src/verify/z3_smt.rs`
- **Capabilities:** `if`/`else`, `while`, `for` (with `step` preserved on `continue`), `break`/`continue`, recursion/step budgets producing `ExecStatus::Overflowed`, ECMA-262 `ToInt32`/`ToUint32` bitwise operators (`&`, `|`, `^`, `~`, `<<`, `>>`, `>>>`), and Z3 Floyd-Hoare inductive loop invariant + ranking-function verification.

### Phase 4: Verified C++20 Native & C# 13 (.NET 9) Code Generation + Z3 Fallback Gate
- **Rust implementation:** `sources/src/backend/cpp_emitter.rs`, `sources/src/backend/csharp_emitter.rs`, `sources/src/opt/mod.rs`
- **Capabilities:**
  - Gates every optimizer pass as untrusted Rattle-style "advice" behind Z3 SMT equivalence validation, automatically falling back to baseline `JS-MIR` if any query fails to prove `UNSAT`.
  - Emits warning-clean freestanding C++20 compiled with `clang++ -std=c++20 -O2 -Wall -Wextra -Werror` to native executables in `build/artifacts/`, and C# 13 compiled with `dotnet build -c Release`.

### Phase 5: End-to-End 4-Way Refinement, Rattle 7-Stage Suite & Release Receipt
- **Rust implementation:** `sources/src/verify/mod.rs`, `sources/src/bin/phase5.rs`, `sources/src/main.rs` (`babel-js` CLI)
- **Capabilities:**
  1. Compiles all `sources/samples/*.js` programs end-to-end to C++20, native executables, and C# 13/.NET 9 assemblies;
  2. Executes all 4 engines (`Node.js v22.23.0`, `JS-MIR` x4 `SplitMix64` seeds, `Clang++` native binary, `.NET 9` C# binary) and verifies `IsCompiledFrom` + `NonVacuousProgress`;
  3. Checks all `12 / 12` Z3 SMT theorems (`Z3_T01`–`Z3_T12` `UNSAT`);
  4. Runs `PathIdOriginTable` (`ids.rt`) collision stress, `.verdict.axioms` FFI audit, `bootstrap/recheck` standalone verdict recheck, seeded differential fuzzing, and `12 / 12` adversarial compiler mutants (`M01`–`M12` `SAT`/refused);
  5. Writes machine-readable verification receipt to `build/reports/phase5-verification-receipt.json`.

### Phase 6: Byte-Identical `JS ↔ C++20 / C# 13` Round-Trip Conversion & 8-Stage `Door::exchange` Gate
- **Rust implementation:** `sources/src/backend/roundtrip.rs`, `sources/roundtrip-verify/` (`babel_js_roundtrip_verify`), `sources/src/verify/rattle_roundtrip.rs`, `sources/src/bin/phase6.rs`
- **Capabilities:**
  1. Partitions Typed JS bytes losslessly into `(BOM, CRLF/LF, CST Trivia + Tokens)` and couples identifiers, IEEE-754 literals, and strings directly to the `MirProgram` symbol/literal pools via Rattle's canonical 1/5-byte `compact.rt` (`BJR1`) binary codec;
  2. Decompiles live C++20 and C# 13 code directly back into `MirProgram` (`parse_emitted_cpp_to_mir`, `parse_emitted_csharp_to_mir`) without reading any footer comment, and locks `reverse_cpp_to_js` / `reverse_csharp_to_js` via mandatory forward re-emission (`re_mir == recovered_mir`, `re_live == live_body`, `re_payload == payload_bytes`, and `RoundtripSealInputs` SHA-256);
  3. Audits every round-trip unit across an isolated zero-dependency `VerifierDoor` crate (`RV-RT-1`..`RV-RT-8`), `12/12` 4-gate non-vacuous Z3 meta-theorems (`RT_Z01`–`RT_Z12`), a `12×12` `statement-faults` (`VF_01..VF_12` × `HC_01..HC_12`) matrix, and AnTT cubical kernel checking (`RoundtripProof.antt`), writing `build/reports/phase6-roundtrip-receipt.json`.

---

## Commands to Run Every Phase

```bash
make build          # Build release binaries (`babel-js`, `phase0`..`phase6`) into `build/artifacts/`
make test           # Run unit, integration, and `proptest` property-based tests
make verify         # Check all 22 Lean 4 proofs + live Z3 + 4-way + Phase 6 round-trip + A/B duel gate
./build/artifacts/babel-js ab-duel  # Run Dual-Agent A/B Team Prover vs. Adversary duels (Phase 0..6)
make run-phase0     # Execute Phase 0 demo
make run-phase1     # Execute Phase 1 (functions & closures) demo
make run-phase2     # Execute Phase 2 (heap, arrays, records & GC isomorphism) demo
make run-phase3     # Execute Phase 3 (loops, bitwise & Floyd-Hoare Z3 VCs) demo
make run-phase4     # Execute Phase 4 (C++20 native & C# 13/.NET 9 codegen + Z3 TV) demo
make run-phase5     # Execute Phase 5 (full end-to-end 4-way + Rattle 7-stage + A/B verification)
make run-phase6     # Execute Phase 6 (byte-identical JS <-> C++20/C#13 round-trip + Rattle 8-stage gate)
make deploy-check   # Package & independently verify release distribution in `deploy/` / `build/dist/`
```
