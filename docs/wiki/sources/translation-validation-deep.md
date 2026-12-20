---
title: "Translation validation, 2024–2026: Alive2, back ends, fuzzing and verified decompilation"
type: source
summary: 28 table entries — Alive2 is still the unverified workhorse (101 LLVM and 24 Z3 bugs listed); arm-tv, TurboTV, Optimuzz, mlir-tv and Faultless extend SMT validation to AArch64, V8's TurboFan and MLIR; Trivet, R2C2, DeCompCert and Zero-Trust Formal Methods move the final check into Lean, Rocq or Isabelle in 2026; no validator exists for a JavaScript→C++/C# converter.
tags: [cpp, aot, transpiler, converters, engine, javascript]
sources: [raw/formal-verification/translation-validation-deep.md]
updated: 2026-12-20
---

# Translation validation, 2024–2026: Alive2, back ends, fuzzing and verified decompilation

A follow-up to [Translation validation and certifying compilation](translation-validation.md): what happened in 2024–2026 to Alive2, LLVM back-end validation, compiler fuzzing, ML compilers, GraalVM, binary lifting and verified decompilation. It re-checks several items the earlier document flagged as unverified and corrects some leads. The raw document has two landscape tables (28 rows: §2.1 validators and checkers, 18; §2.2 fuzzers, LLM-assisted validation, certifying and adjacent work, 10) and ten narrative sections (§3.1–3.10). Labels as elsewhere: **verified**, **validated**, **certifying**, **tested**.

## Headline findings

- **Alive2 is still the workhorse, still unverified and still maintained.** Last release v21.0 (2025-08-12, LLVM 21 compatibility); commits to 2026-12-15. `BugList.md` (fetched 2026-12-20) lists **101 LLVM bugs and 24 Z3 bugs**. Its daily main-branch tracking page's latest listed run is 29 Jan 2026 with 137 failing tests. It appears in LLVM's InstCombine contributor guide; arm-tv reports "more than 900 issues" in LLVM's tracker link to alive2.llvm.org — but no fetched source shows it as a blocking CI gate.
- **LLVM back-end translation validation is real and has found real bugs.** **arm-tv** (Berger et al., OOPSLA2 2025, DOI 10.1145/3763147) lifts AArch64 assembly to LLVM IR (hand-written ~1,400-instruction lifter, 8.1 kloc C++, or an ASLp-derived ~2 kloc C++ + ~1 kloc OCaml), optimises the lifted IR, and checks refinement with an extended Alive2 (assembly memory model, physical pointers, ABI checks). Reports **45 miscompilation bugs** (39 fixed), 232,981 LLVM unit-test functions and 87,738 SPEC CPU 2017 functions evaluated, timeouts 7.0%→3.1% and 43%→40%. The 2022 ARM-TV talk reported 17 bugs; **RISCV-TV** (2025 student talk) is "early in development" with 2 miscompiles, RV64I+B+M.
- **Fuzzing + validation is the current bug-finding mode.** **Optimuzz** (Kwon, Jang, Lee, Heo; PLDI 2025, DOI 10.1145/3729275) pairs optimization-directed fuzzing with Alive2 (LLVM) and TurboTV (TurboFan): 23/24 known LLVM bugs, 4/6 known TurboFan bugs, and **55 new LLVM miscompilation bugs** (13 patched at publication). Its predecessor Alive-mutate (2022 talk; a CGO 2024 paper by Fan and Regehr is cited by Optimuzz) reproduced only one of the 24 targets in Optimuzz's comparison.
- **TurboTV (ICSE 2024, DOI 10.1145/3597503.3639189) is the first SMT-based translation validator for a JavaScript JIT.** For V8's TurboFan it encodes 306 of 914 operators (V8 11.7.2) in 12 kloc OCaml with Z3, with a two-stage **UB checker + equivalence checker** (ECMAScript has no UB); loop-free, intraprocedural, deoptimisation out of scope. All 9 known TurboFan bugs detected, 0 false positives, <2% false positives on a 196,000-program corpus; cross-language LLVM IR → Wasm → TurboFan validation with Alive2 found a miscompilation in LLVM's Wasm backend.
- **ML compilers.** **mlir-tv** (CAV 2022) is an SMT validator for MLIR with an over-approximate abstract encoding of floating-point arithmetic; **TensorRight** (POPL 2025) proves 115 of 175 XLA algebraic-simplifier rules in full generality. No 2025–2026 per-run validator for TVM, XLA or PyTorch pipelines was found.
- **"Translation validation for GraalVM" (2026) is a bachelor's thesis**, not a paper or tool: Dominik Lano, Brno University of Technology, a validator for register allocation in Graal; whether its checker is verified is not stated.
- **GCC: no production translation validator and no 2024–2026 GCC validation paper found.** The GCC instances remain Necula (PLDI 2000) and Thomas Sewell's seL4 work; **"Formal Replay of Translation Validation for Highly Optimised C" is VPT 2014** (not 2018) and was work in progress.
- **Peggy is confirmed** as the equality-saturation validator of Stepp, Tate and Lerner (CAV 2011); no 2025–2026 equality-saturation validator was found.
- **DeCompCert (arXiv:2611.18055, 13 Nov 2026) is a verified Rocq decompiler for CompCert-generated AArch64**: nine reverse passes combining directly verified reconstruction with translation validation; untrusted OCaml and Datalog proposers, Rocq-proved validators. Reported: ~2.16 million lines of C; 3,173/3,173 contexts reconstructed with exact signatures; without signatures, inference alone 1,874/3,164 (59.2%), rising to 2,606/3,164 (82.4%) with the cumulative portfolio (platform proposals, Ghidra, IDA). **verified** (Rocq).
- **Faultless (arXiv:2609.34089, 28 Sep 2026)** is a static symbolic-execution equivalence checker for validating and evaluating neural decompilers (>11,500 lines Python, tree_sitter + Z3; 90.1% of checks <1 s). **validated** (not machine-verified per the fetched text).
- **"Validated Binary Decompilation Without Tears" (FMCAD 2026)** is confirmed bibliographically (Michael, Coughlin, Lam, Winter; DOI 10.34727/2026/isbn.978-3-85448-093-8_47); the abstract could not be fetched.
- **Binary lifting validation**: PLDI 2020 (29 McSema bugs; 2,254/2,348 functions proven translationally correct) and PLDI 2022 (certifying; ~400K Xen instructions; Isabelle/HOL proof obligations).
- **The 2025–2026 wave moves the final check into proof assistants**: Trivet (Lean), R2C2 (Rocq), DeCompCert (Rocq), plus φlin (Lean), μSkia (OOPSLA2 2026, Lean), SEIO* (ICFP 2026, F*), HELIX (Coq), Interaction Tree Semantics for RISC-V (Rocq), EquiVM (Lean, EVM) and **Zero-Trust Formal Methods** (arXiv:2611.28704) — verified certificate checkers that report soundness defects in three proof checkers (including drat-trim) and five solvers (including clasp and Z3).
- **Trust in the solver is now the sharpest question.** Alive2's list records 24 Z3 bugs; Zero-Trust FM (2026) reports new solver defects. The December 2026 **LLM-VeriOpt** case study (arXiv:2612.19294) shows the bounded-checking caveat: **46 of 65 Alive2-approved loop rewrites (71%) fail a deeper check and 32 produce wrong results** under Alive2's default loop bound; deeper checking cuts approvals from 65/99 to 16/99.
- **Cost**: Rinard (arXiv:2605.08927, May 2026) reports verification took roughly an order of magnitude more development effort than credible compilation/translation validation for a coding-agent-built compiler, with certificate checking time dominating.

## The landscape, condensed

| Name (venue) | Domain | Checker verified? | Reported outcome |
|---|---|---|---|
| Alive2 (PLDI 2021; v21.0 2025) | LLVM IR, intra-procedural | No (C++ + Z3 + parser) | 101 LLVM bugs, 24 Z3 bugs listed; daily main-branch runs |
| Alive2 memory model (CAV 2021) | LLVM IR memory | No | 21 new LLVM memory-optimisation bugs (10 fixed) |
| arm-tv (OOPSLA2 2025) | LLVM IR → AArch64 | No (built on Alive2) | 45 bugs (39 fixed); 232,981 + 87,738 functions |
| ARM-TV (2022), RISCV-TV (2025) | AArch64, RV64I+B+M | No | 17 bugs; 2 miscompiles, early |
| TurboTV (ICSE 2024) | V8 TurboFan IR | No (OCaml + Z3) | 9/9 known TurboFan bugs; 306/914 operators; <2% FP |
| mlir-tv (CAV 2022) | MLIR | No | 3 DL models + hundreds of unit tests; MLIR spec mismatches |
| TensorRight (POPL 2025) | XLA tensor-graph rules | No (SMT) | 115/175 rules proven in full generality |
| Trivet (arXiv:2609.19583) | LLVM IR transformations | Yes (Lean kernel) | 147/148 decided; scaffolding −75.9% proof time, −88% cost |
| R2C2 (arXiv:2611.18036) | C → Rust at LLVM IR | Yes (Rocq kernel) | 486/519 proved; 3 incorrect caught |
| DeCompCert (arXiv:2611.18055) | CompCert AArch64 → C | Yes (Rocq) | 3,173/3,173 with signatures; 2,606/3,164 (82.4%) without |
| Faultless (arXiv:2609.34089) | decompiler output equivalence | No (Z3) | 90.1% of checks <1 s; 11,500+ LoC |
| Peggy (CAV 2011) | LLVM IR | No | Equality saturation over PEGs; SPEC 2006 |
| GraalVM register-allocation validator (2026 thesis) | Graal (GraalVM) | Not stated | Abstract only |
| PLDI 2020 lifter validation; PLDI 2022 verified lifting | x86-64 → IR | Not stated; certifying (Isabelle/HOL) | 29 McSema bugs; ~400K Xen instructions |
| Validated Binary Decompilation Without Tears (FMCAD 2026) | binary decompilation | Unknown | Abstract not read |

The raw document's §2.2 adds the fuzzing and adjacent rows: Alive-mutate, Optimuzz, LLM-Vectorizer, the LLM-VeriOpt case study, Zero-Trust Formal Methods, "Certified Compilation based on Gödel Numbers" (certifying), WaveCert (CGRA dataflow, 8 compiler bugs), dynamic local-memory TV (arXiv:2403.05302), Rinard's comparison and MatchFixAgent/MockingBird (LLM-based, not formal).

## What the guarantees rest on

- **Validated with an unverified SMT checker**: Alive2, arm-tv, TurboTV, mlir-tv, TensorRight, Peggy, Faultless, the Graal thesis (unstated).
- **Verified checker or kernel**: DeCompCert (Rocq), Trivet (Lean kernel, per verdict), R2C2 (Rocq, per translation), Zero-Trust Formal Methods (Isabelle/HOL + Verus checkers).
- **Proof-obligation based / certifying**: formally verified lifting (PLDI 2022, Isabelle/HOL); Certified Compilation based on Gödel Numbers.
- **Intended verified replay**: Sewell's VPT 2014 (unfinished in 2014).
- **Boundedness**: Alive2's loop unrolling and unsupported features; TurboTV's loop-free scope and excluded deopt; arm-tv's single-thread restriction; Trivet's restricted loop form.

## Corrections and confirmations relative to the brief (§4.1)

Sewell's replay paper is VPT 2014; the GraalVM validator is a bachelor's thesis; "Validated Binary Decompilation Without Tears" is FMCAD 2026; Peggy is Stepp–Tate–Lerner CAV 2011; Alive2's counts are now 101 + 24; arm-tv's count differs between paper (45) and talk (44); mlir-tv is the CAV 2022 ML compiler paper; PLDI 2020 and PLDI 2022 lifting papers are confirmed; Alive-mutate's journal follow-up is CGO 2024.

## Gaps (§4.4)

No validator for a JavaScript-to-C++/C# converter or for C#; no LLVM x86-64 back-end validator found; no production GCC validator; no verified (proof-assistant) Alive2-equivalent covering all of LLVM IR; no quantified false-negative rate for the unverified validators; concurrency out of scope everywhere fetched; no 2025–2026 ML-compiler per-run validator; the 2026 FMCAD decompilation-validation paper could not be read.

## What it means for a JavaScript → C++/C# converter `[inference]`

The raw document's §4.3, all `[inference]` there:

1. **Four transferable patterns**: TurboTV (ECMAScript's UB-free spec turned into a two-stage UB + equivalence check), R2C2 (refinement at a shared low-level IR in Rocq with untrusted AI proof search), DeCompCert (untrusted proposers + verified validators at source-to-source scale), Trivet (LLM obligations checked by a kernel).
2. **Refinement direction**: the target has UB and the source does not, so any C++ undefined behaviour is a new behaviour and must be ruled out first; TurboTV's split is the right shape with the roles reversed.
3. **An observation relation at the host boundary**, not a memory-state relation: exceptions, object identity, string contents, `-0`/NaN, property enumeration order, GC timing.
4. **The target language has no verified semantics**: model the emitted C++ fragment, validate at a shared lower-level IR (as R2C2 does at LLVM IR), or restrict to a C-like subset; C# would need its own semantics.
5. **Scope realism**: TurboTV covers 306/914 operators and excludes loops, deopt and interprocedural optimisation; `eval`, `Proxy`, prototype mutation defeat bounded SMT validation.
6. **Granularity**: per-function pair, per-rule, per-pass validator, per-translation proof — a template-based converter fits the rule-level approach.
7. **Trust choice**: SMT-based checking puts Z3 and the semantics model in the trust base; kernel-checked routes (Trivet, R2C2, DeCompCert) are now realistic for a limited transformation set; proof-producing SMT is the middle option.
8. **Practical ladder**: differential testing → TurboTV-style validator for the typed subset → verified validator per rule → verified compiler for a small core; step three needs an existing verified semantics ladder, which C++/C# lack.
9. **Cost**: expect Rinard's profile; the verified-validator pattern shifts effort to untrusted proposal generators (DeCompCert: 59.2% → 82.4%).

## Related pages

- [Translation validation and certifying compilation](translation-validation.md) · [Verified compilation and mechanised semantics, 2025–2026](latest-verified-compilers-2026.md) · [LLM-assisted translation, validation and proof writing](llm-assisted-translation-and-verification.md)
- [Formal methods in JavaScript engines and JIT compilers](javascript-engines-and-jit-verification.md) · [Verified source-to-source translation, 2024–2026](verified-source-to-source-latest.md) · [The CompCert family and derivatives](compcert-family-deep-dive.md) · [CompCert](compcert.md)
- [WebAssembly and machine code in formal verification](wasm-and-machine-code.md) · [Formal assurance levels](../concepts/formal-assurance-levels.md) · [The trusted computing base of a verified compiler](../concepts/compiler-trust-base.md) · [Verified transformations](../concepts/verified-transformations.md)
- [Formal verification for a JavaScript-to-C++/C# converter](../analyses/formal-verification-for-js-converters.md)

## Sources

- [raw/formal-verification/translation-validation-deep.md](../../raw/formal-verification/translation-validation-deep.md) — §1 summary, §2 landscape tables, §3.1–3.10 per-topic detail, §4 gaps and observations, §5 sources, §6 unverified.

## Unverified

- **Alive2 as a blocking CI gate** is not confirmed; the daily tracking page's most recent listed run is 29 Jan 2026 and its status afterwards is unknown.
- **"Validated Binary Decompilation Without Tears" (FMCAD 2026)** — bibliographic record only; whether it is verified, certifying or validated is unknown.
- **GraalVM thesis details** — only title, author, institution, year, type and the Czech abstract are confirmed; whether the checker is verified is not stated.
- **Fan and Regehr, CGO 2024** is known only from Optimuzz's reference list.
- **arm-tv's bug count** differs between paper (45) and talk (44); not reconciled.
- **mlir-tv evaluation details and Faultless's evaluation sections** were not read; several 2026 items (R2C2, TensorRight, qlin, EquiVM, HELIX, μSkia, SEIO*, Zero-Trust FM and others) were read as abstracts only.
- **Alive2 PLDI 2021 figures** are quoted from the sibling raw document, not re-fetched.
- **Negative findings** (no TVM/XLA/PyTorch per-run validator in 2025–2026; no GCC translation-validation work 2024–2026; no x86-64 back-end validator) are absence of evidence from the channels searched; `google_serp` was repeatedly rate-limited.
