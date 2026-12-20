---
title: "Rattle compiler, AnTT proof assistant, and x86-model verification"
type: source
summary: Anthropic's research-preview Rattle compiler, 20-crate AnTT Cartesian cubical proof assistant, and dual Lean/AnTT x86-model prove structured MIR compilation down to x86-64 Linux 6.18 ELF bytes across a 7-link proof spine, informing babel-js's hybrid verification architecture.
tags: [cpp, aot, transpiler, converters, conformance]
sources: [raw/formal-verification/rattle-deep-investigation.md, raw/formal-verification/rattle-technical-deep-dive.md, raw/formal-verification/rattle-key-learnings.md, raw/formal-verification/rattle-babel-js-common-research.md]
updated: 2026-12-20
---

# Rattle compiler, AnTT proof assistant, and x86-model verification

Synthesises the four audited local repository investigations (`~/Documents/GitHub/rattle` at commit `3237c1496` and the sibling `~/Documents/GitHub/babel` formal-verification harness). Labels follow [Formal assurance levels](../concepts/formal-assurance-levels.md): **verified** (machine-checked in AnTT or Lean 4), **validated** (per-run checker, stating whether the checker itself is verified), and **tested** (silicon fuzzing, differential runs, or workload tests).

## Repository components and measured scale

| Component | Physical source & proof scale (excluding `158M` `.git`) | Assurance grade |
|---|---|---|
| **`antt/`** (`500M`) | `1,590` first-party `.rs` files (`1,219,587` raw LOC; `501,743` code lines per `counts.py`) + `7,641` first-party `.antt` (`267,325` LOC) + `11,747` `third_party` `.antt` (`5,995,148` LOC, incl. `11,156` Mathlib files / `5,900,581` LOC) | Fast `antt-judge` kernel trusted in dev; slow `antt-proved` core rules translated via Charon+Aeneas to Lean 4 (`bytes_to_verdict` model-existence theorem, unpublished) |
| **`rattle/`** (`282M`) | `7,234` first-party `.rt` (`1,213,100` LOC; `7,643` total / `1,306,571` LOC) + `20,365` first-party `.antt` (`3,123,140` LOC across `4,396` `specs/`, `8,629` `proofs/`, `4,417` `lemmas/`, `logic/`, `reference/`, `bootstrap/`) | **Verified** from structured MIR to x86-64 Linux ELF bytes (`IsCompiledFrom`); surface-to-MIR lowering trusted (`compiler/syntax` parser proved against `specs/Grammar.antt`) |
| **`x86-model/`** (`13M`) | `595` `.lean` (`90,194` LOC, Lean `v4.33.1`) + `579` `.antt` (`137,272` LOC) + `6` `.c` (`1,980` LOC) | **Verified** internal theorems (`12` hardware theorems incl. `Ex86IsTso`, `EncodePortablyDecodes`; `x86-demo` compiler); **tested** against Intel/AMD silicon and Linux 7.0 / Ubuntu 26.04 workloads |

## Key technical mechanisms

1. **Structured MIR & Choice-Tree Semantics (`rattle/logic/semantics/`, `145` `.antt` files / `19,889` LOC, `5,778` LOC trusted `src/`):** Rattle MIR has **no basic blocks and no terminators**; control flow uses structured statements (`cond`, `switch`, `block`, `loop`, `exit depth`, `return`, `with_storage`) over `17` `Statement` and `14` `Ty` constructors (`maybe_nan` canonical bitless NaN, non-monomorphized `generic TermIndex`, monotonic never-reused `BlockId`s). Denotation uses coinductive Choice Trees (`Node E A = ret | fault | choose | op` via M-types).
2. **Step-Index-Free Nola Separation Logic & Acyclic Ghost Names (`rattle/logic/`):** Stores first-order `Formula` values in an append-only `Registry` (eliminating Iris's `▷` later modality) and splits `&mut T` ghost IDs (`γ : ℕ`) into two acyclic shares exposing `.old` and `.new` values without prophecy variables.
3. **Untrusted Analyses Behind Kernel-Checked Validators:** Polonius `borrowck` and `proving/proof-terms` are untrusted and emit `RattleChecker` certificates checked computationally in AnTT (`checker_is_sound`). In the `-O3` backend (`codegen/optimizing`), the 12-round graph register allocator (`alloc`) is untrusted and validated per function by a Rideau–Leroy (CC 2010) dataflow equation checker (`check_alloc`), with per-function ABI-compatible fallback across `optimizing`, `quick` (7 proved stages), and `baseline` (`backend/fallback/`).
4. **Sequential-to-x86-TSO Lifting:** Follows Cho et al. (PLDI 2022): each backend proves single-thread `Implements` (`refinement/function`), and `refinement/threads` (`ThreadsAreCorrect`) lifts single-thread simulation once for all three backends to x86-TSO store buffers via `Foresight`.
5. **6-Stage Bootstrap (`Stage 0`–`Stage 5`, 4–6 hours) & `bootstrap/recheck`:** Stage 1 compiles a bootstrap compiler using an unverified AnTT reference frontend (`rattle/reference/`) and a 4th verified AnTT mini-backend (`rattle/bootstrap/`, `Words.Command`). Because `build/rattle` (Stages 4–5) is built with `--unproved` and statically links Rust `antt` + `musl`, `bootstrap/recheck/recheck.sh` re-verifies `compiler/cli/verified` from `cut.mir` via standalone `antt-core --kernel both`.

## Trust boundaries and candid disclosures

- **Soundness ledger (`antt/docs/soundness-ledger.md`):** Discloses `591` historical "wrong yeses" on trunk since August 31, 2026 (`31` false statements checked, including `21` via stale caches/interfaces; `8` open at snapshot time).
- **Resource-exhaustion vacuity (`THREAT_MODEL_DETAILS.md`):** `IsCompiledFrom` permits `stack_overflow`, `table_overflow`, and `type_overflow`, so an immediate-trap binary trivially satisfies `IsCompiledFrom` unless paired with a non-overflow execution witness (`NonVacuousProgress` in the sibling `babel` harness).
- **Foreign code & contracts:** Each FFI boundary adds an axiom in `NAME.verdict.axioms`; foreign C `bool` returns require low-bit masking (`raw & 1`); uppercase pattern typos (`Some LIMIT`) can silently bind variables.
- **Lean ↔ AnTT `x86-model` gap:** Hardware fuzzing (`42` documented departures from textbook TSO) and the 8 workload runners (Linux 7.0 boot, KVM, Doom, GCC, OpenJDK, CPython+NumPy, nginx TLS 1.3, Lean) exercise only the Lean model; equivalence with the AnTT transcription is assumed, and no theorem connects ring-0 `x86` to `x86-user`.

## Direct application to `babel-js`

Combined with the sibling `babel` repository's 7-stage `babel rattle-formal-verify` engine, Rattle directly shapes `babel-js`'s redesigned plan (`docs/verification-plan/`):
- **Structured `JS-MIR` hub** lowering directly to freestanding **C++20 (`clang++`)** and **C# 13 (`dotnet`)** (avoiding unstructured CFGs and the false premise that LLVM emits C++ or C#);
- **Untrusted optimizer "advice"** (`const_fold`, backward-liveness pure `dce`, `algebraic_simplify`, `inline`) gated by live **Z3 5.5.0** translation validation with automatic baseline fallback;
- **6-state `Status` + `NonVacuousProgress` 4-way differential refinement** (`Node.js` ↔ `JS-MIR` ↔ `Clang++` ↔ `.NET 9`) paired with **adversarial compiler mutants** (`SAT` witnesses) and `PathIdOriginTable` / `.verdict.axioms` / `recheck` guards.

## Related pages

- [Verified compilers beyond CompCert](verified-compilers.md) · [Verified compilation and mechanised semantics, 2025–2026](latest-verified-compilers-2026.md) · [Verified source-to-source translation, 2024–2026](verified-source-to-source-latest.md)
- [The trusted computing base of a verified compiler](../concepts/compiler-trust-base.md) · [Mechanised semantics](../concepts/mechanised-semantics.md) · [Verified program transformations](../concepts/verified-transformations.md) · [Formal assurance levels](../concepts/formal-assurance-levels.md)
- [Formal verification for a JavaScript-to-C++/C# converter](../analyses/formal-verification-for-js-converters.md)

## Sources

- [raw/formal-verification/rattle-deep-investigation.md §1–§6](../../raw/formal-verification/rattle-deep-investigation.md) — repository scale, 7-link proof spine, AnTT dual kernels, Mathlib/GRH demos, `x86-model` workloads, and threat model.
- [raw/formal-verification/rattle-technical-deep-dive.md §Part 1–§Part 6](../../raw/formal-verification/rattle-technical-deep-dive.md) — compiler crate pipeline, `19,889`-LOC structured MIR & Choice Trees, Nola separation logic & ghost names, 3 codegens, 6-stage bootstrap, and `encoding`/`engine`/`ids.rt`.
- [raw/formal-verification/rattle-key-learnings.md](../../raw/formal-verification/rattle-key-learnings.md) — ten architectural findings and corrections for `babel-js`.
- [raw/formal-verification/rattle-babel-js-common-research.md §1–§3](../../raw/formal-verification/rattle-babel-js-common-research.md) — alignment across `rattle`, `babel`, and `babel-js`.

## Unverified

- **Not built or executed inside `~/Documents/GitHub/rattle` during this audit:** Rattle's 4–6 hour Linux `bootstrap.sh`, `antt` Mathlib/GRH runs (~6 min and ~10 min project claims), `zlib` (~1.5× `libdeflate` preliminary project benchmark), and `ray_tracer` benchmarks were read from repository sources and docs rather than re-run on this macOS host (`antt-proved` and `x86-run` target Linux).
- **Unpublished metatheory:** `antt-proved`'s Lean model-existence theorem is unpublished, and `antt/docs/soundness-ledger.md` notes open metatheoretic questions around combining classical `lem` + `ac` with Cartesian cubical univalence and $\eta$ at empty types.
- **GRH formalisation scope:** Translates Alpöge's un-peer-reviewed Lean proof (`lsernau/grh-lean` `72fead10`); the ~1.4 GB AnTT proof terms are generated locally rather than stored in git.
