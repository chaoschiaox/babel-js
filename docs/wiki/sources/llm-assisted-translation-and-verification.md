---
title: LLM-assisted translation, validation and proof writing, 2024–2026
type: source
summary: 29 table entries — almost every "validated" LLM code translator is tested-grade; Trivet (Lean) and R2C2 (Rocq) are the two formally checked LLM-in-the-loop validators; LLM agents wrote proofs in CertiRocq, CertiGC and CakeML; no LLM work was found on JavaScript→C++ or TypeScript→C#.
tags: [converters, transpiler, cpp, csharp, javascript]
sources: [raw/formal-verification/llm-assisted-translation-and-verification.md]
updated: 2026-12-20
---

# LLM-assisted translation, validation and proof writing, 2024–2026

What exists in 2024–2026 under "LLM-assisted code translation", "LLM-assisted translation validation", "LLM-written compilers" and "LLM-assisted proof writing", graded by what is actually machine-checked rather than tested. The raw document has 29 table entries in two landscape tables (§2.1, 21 rows on LLM translation and validation; §2.2, 8 rows on LLM-assisted proof writing) and eight narrative sections. It supplements [Translation validation and certifying compilation](translation-validation.md) and [Verified source-to-source translation, 2024–2026](verified-source-to-source-latest.md), and does not repeat them.

Labels as elsewhere: **verified** (machine-checked in a proof assistant, including proofs written by an LLM and checked by its kernel), **validated** (a checker runs per result; say whether the checker is verified), **certifying** (a machine-checkable witness is emitted), **tested** (test suites, fuzzing, bounded or symbolic testing only).

## Headline findings

- **Almost every "validated" LLM code-translation paper is tested-grade.** "Validated for I/O equivalence" in this literature means the source project's test suite, differential fuzzing, symbolic testing or bounded model checking: Oxidizer (PLDI 2025, arXiv:2412.08035), AlphaTrans (FSE 2025), C2SaferRust, SmartC2Rust (ICSE 2026), RustAssure (ASE 2025), ACToR, Rustine, ORBIT, TRAIL. None has a formal checker.
- **Two 2026 audits attack the self-reported check.** "Re-Testing LLM-Based C-to-Rust Translations Against Their Original C" (arXiv:2611.23839) surveys 34 LLM C-to-Rust translators, re-tests the 11 that release runnable code, and reports defects in all 11: 160 defects (93 outright errors), 86 defective translations accepted by their own checks, and in 81 of those the released check never compared the programs on an input exposing the defect. "C-to-Rust Fallacy" (arXiv:2609.25682) evaluates 464 generated Rust programs: 342 fail to compile, 177 inherit memory-safety bugs, 77 new Rust bugs. Both are preprints and audit studies, not verification.
- **Two 2026 works put an LLM inside a formally checked translation-validation loop, and both check the verdict in a proof assistant.**
  - **Trivet** (arXiv:2609.19583; Waterloo) pairs an LLM with Lean for LLVM IR translation validation: deterministic scaffolds discharge routine obligations, the LLM fills proof holes or proposes counterexamples, "Lean remains the trusted checker of the final verdict". 147 of 148 transformations verified or refuted (74 valid validated, 73 invalid refuted, one unresolved); scaffolds cut mean proof time 75.9% and cost 88%; excludes `undef`. **validated with a verified checker** (Lean kernel).
  - **R2C2** (arXiv:2611.18036; KAIST/UNIST) validates LLM-translated C-to-Rust at the LLVM IR level by proving in Rocq that the compiled Rust refines the compiled C, via a Vellvm variant, CRIS refinement relations and "common abstractions"; AI agents build the program-specific proof and "need not be trusted". 486 of 519 programs proved correct without bounding, 3 incorrect translations caught; average 23.3 min and $2.91 per translation (`gpt-6.1-sol`). **validated with a verified checker** (Rocq kernel).
- **Earlier LLM-plus-checker work uses unverified checkers**: LLMLift (SMT solvers cvc5/Z3), VERT (bounded model checking), LLM-Vectorizer and the Wang–Xie framework (Alive2), MatchFixAgent (an LLM verdict, correct in 60.7% of disagreements).
- **LLM-assisted proof writing reached verified compiler proofs in 2026, with human specification design**: CertiRocq's blog (2026-12-04) reports an LLM-written 6,000-line ANF-conversion proof (elsewhere ~7,800 lines), eight λANF passes of which the proving agent found counterexamples showing three "were wrong as written" (all fixed; ~16,700 proof lines), and a C code generator (~900 lines) with a ~8,700-line proof (end-to-end theorem merged 2026-12-01). Also Codex-assisted CertiGC proof completion (arXiv:2606.21167), CakeML commits with `Assisted-by:` trailers (2026-12-17), and Anthropic/Theorem's Rocq-checked RISC-V safety proofs for 123 libraries (project claim, 2026-10-22).
- **LLM-written compilers are tested, not verified**: Anthropic's 16-agent, 100,000-line Rust C compiler (2026-02-05; ~2,000 sessions, ~$20,000) is checked by a test harness with GCC as oracle.
- **JavaScript → C++ and TypeScript → C# with LLMs: nothing found.** The nearest JavaScript-related work is JavaScript→TypeScript (Verifiers in the Loop, NeurIPS 2026: pass rate 33.3% → 46.0% on Qwen3-4B; SpecTra), tested grade.

## The landscape, condensed

### LLM-assisted translation and validation (§2.1)

| Work | Pair | What the check is | Grade |
|---|---|---|---|
| LLMLift (2024) | source → DSLs | SMT solvers cvc5, Z3 check functional equivalence | validated (unverified checker) |
| VERT (2024) | source → Rust | bounded model checking against a Wasm-compiled oracle + PBT | validated (bounded, unverified) |
| LLM-Vectorizer (2024) | scalar C → SIMD | Alive2 on LLVM IR; 38.2% verified on TSVC | validated (Alive2) |
| Wang–Xie framework (2024/25) | LLVM transformations | Alive2 first; fine-tuned LLM predicts the undecided; fuzzing | validated (Alive2) + heuristic |
| Oxidizer (PLDI 2025) | Go → Rust | source test suite; 7 projects, avg 73% of functions validated | tested |
| AlphaTrans (FSE 2025) | repo-level | translated tests; 17,874 fragments; 25.14% functional correctness | tested |
| C2SaferRust, SmartC2Rust, RustAssure, ACToR, Rustine, ORBIT, TRAIL (2025–26) | C → Rust | tests, differential fuzzing or symbolic testing | tested |
| MatchFixAgent (ICML 2026) | any | LLM multi-agent equivalence verdict | LLM verdict |
| Verifiers in the Loop (NeurIPS 2026) | C→Rust, JS→TS | compilers, type checkers, behavioural checks as decoding feedback | tested |
| **Trivet** (2026) | LLVM IR transformations | Lean kernel checks every verdict | **validated, verified checker** |
| **R2C2** (2026) | C → Rust (at LLVM IR) | Rocq kernel checks the refinement proof | **validated, verified checker** |
| Re-Testing audit; C-to-Rust Fallacy audit (2026) | audits | generated-input re-testing | audit |
| C++→Rust empirical study (LMPL '25) | C++ → Rust | none claimed | none |
| DARPA TRACTOR | C → Rust programme | programme description only | n/a |

### LLM-assisted proof writing (§2.2)

| Project | What the LLM did | Checked by |
|---|---|---|
| CertiRocq ANF conversion | 6,000-line proof (~7,800 per the ICFP 2026 experience report, arXiv:2602.20082) | Rocq kernel |
| CertiRocq λANF optimisations | 8 passes written in one day; prover proved 5, found counterexamples for 3 "wrong as written"; all fixed (~16,700 lines) | Rocq kernel |
| CertiRocq C code generator | ~900 lines generator, ~8,700-line proof, no admitted lemmas | Rocq kernel |
| CertiGC | Codex-assisted completion of Rocq/VST proof (arXiv:2606.21167) | Rocq kernel |
| CertiGC collector paper | verified generational GC with mutable references (arXiv:2609.13186) | Rocq + VST |
| CakeML commits | three 2026-12-17 commits with `Assisted-by:` trailers (two `claude-opus-5-5[1m]`, one `Claude Code (Opus 5.5)`) | HOL4 (build) |
| Anthropic / Theorem | Rocq-checked RISC-V assembly safety proofs, 123 libraries (project claim) | Rocq kernel |
| Anthropic agent-team C compiler | 100,000-line Rust C compiler, builds Linux 6.9 | no proof; tests + GCC oracle |

## Three levels of trust in LLM-generated translations

From the raw document's §3.8, marked `[inference]` there:

1. **LLM translates; tests check; feedback loops repair** — the overwhelming majority. The check's coverage bounds the claim.
2. **LLM as untrusted proposer; an unverified formal tool checks** — LLMLift, VERT, LLM-Vectorizer, Wang–Xie. The guarantee is as good as the tool's trust base; the LLM cannot fake acceptance.
3. **LLM as untrusted proposer; a proof assistant's kernel checks** — Trivet (Lean), R2C2 (Rocq), and for proofs CertiRocq, CertiGC, CakeML, Anthropic/Theorem. The only pattern giving a machine-checked guarantee on the artifact; all instances date from 2026.

## Gaps and what it means for a JavaScript → C++/C# converter

Gaps listed in the raw document (§4.2): no shared benchmark or definition of "LLM-assisted translation validation"; no formal work on a dynamically typed source language or a C++/C# target (every formally checked item is LLVM IR, a DSL lifting problem, or a proof inside a verified compiler); preprint status of the 2026 results; unresolved trust boundaries (CertiRocq's GC and pointer-test proofs "not connected yet", quoting/printing unverified; R2C2 relative to its Vellvm variant, CRIS definition and the assumption that Clang/rustc produce the IR it analyses; Trivet excludes `undef`); inconsistent numbers across versions (Oxidizer 6,600 LOC / 369 functions in arXiv v1 vs 9,700 / 780 in the PLDI abstract; CertiRocq ANF 6,000 vs ~7,800 lines).

The raw document's §4.3 is `[inference]` reasoning about a JavaScript-to-C++/C# converter, none of which the sources address:

- No LLM-specific prior art exists for either pair; the transferable ideas are the 2026 validator pattern (Trivet, R2C2) and translator-plus-check loops.
- The validated-with-verified-checker pattern needs a shared formal semantics before it needs an LLM (R2C2 works because C and Rust share LLVM IR with a Vellvm-based Rocq semantics; for JavaScript there is no verified compiler to a shared IR).
- For C# there is no equivalent shared IR or semantics; a TypeScript→C# converter could at present only reach the tested grade with check-audited test suites (the Re-Testing criteria).
- Where LLMs plausibly help today: generating discriminating test inputs (ACToR, Verifiers in the Loop); constructing per-translation proofs once a formal core exists; proof writing inside trusted infrastructure.
- The Re-Testing audit applies a fortiori to the wiki's converter claims: a pass rate is only as good as its check.
- No certifying LLM translator was found; R2C2's per-translation Rocq proof is the closest approach.

## Related pages

- [Translation validation and certifying compilation](translation-validation.md) · [Verified source-to-source translation, 2024–2026](verified-source-to-source-latest.md) · [Verified compilation and mechanised semantics, 2025–2026](latest-verified-compilers-2026.md) · [CompCert](compcert.md)
- [Verified compilers beyond CompCert](verified-compilers.md) · [JavaScript formal semantics](javascript-formal-semantics.md) · [Verified runtimes and garbage collection](verified-runtimes-and-gc.md)
- [Formal methods in JavaScript engines and JIT compilers](javascript-engines-and-jit-verification.md) · [Mechanised semantics for C++, C#, Java and the JVM/CLR](cpp-csharp-java-formal-semantics.md)
- [Formal assurance levels](../concepts/formal-assurance-levels.md) · [The trusted computing base of a verified compiler](../concepts/compiler-trust-base.md) · [Verified transformations](../concepts/verified-transformations.md)
- [Formal verification for a JavaScript-to-C++/C# converter](../analyses/formal-verification-for-js-converters.md)

## Sources

- [raw/formal-verification/llm-assisted-translation-and-verification.md](../../raw/formal-verification/llm-assisted-translation-and-verification.md) — §1 summary, §2 landscape tables, §3.1–3.8 per-topic detail, §4 gaps and observations, §5 sources, §6 unverified.

## Unverified

- **Trivet, R2C2, Re-Testing, C-to-Rust Fallacy, the CertiGC experience report, LLMLift, LLM-Vectorizer and VERT** were read as arXiv records or HTML only; no peer-reviewed venue was confirmed for the preprints.
- **DARPA TRACTOR** was reachable only through a Wayback Machine snapshot (2025-12-24/25); no dates, budget, performers or results were obtainable.
- **Numbers not reconciled**: Oxidizer project size (arXiv v1 6,600 LOC / 369 functions vs PLDI 2025 abstract 9,700 LOC / 780 functions); CertiRocq ANF proof size (6,000 lines in the blog vs ~7,800 in the experience report).
- **CertiRocq "3 of 8 passes wrong as written"** is the author's blog account with footnotes; proof files and the Rocq build were not inspected.
- **CakeML agent attribution** comes from commit-message trailers in the atom feed; whether the proofs build cleanly in HOL4 was not checked.
- **Anthropic October 2026 formal-verification post** was read only in part ("over 100" vs 123 libraries); not independently verified.
- **The negative result for JavaScript→C++ and TypeScript→C# LLM work** is a search result on 2026-12-20 with several `search_web` calls rate-limited, not a proof of absence.
- **R2C2's cost figure** ($2.91, 23.3 min per translation) is the authors' report with a named model (`gpt-6.1-sol`).
- **VERT's bounded model-checking tool** is not named in the abstract; MatchFixAgent and Verifiers in the Loop figures are from abstracts.
