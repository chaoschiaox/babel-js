---
title: "Verified source-to-source translation, 2024–2026"
type: source
summary: 48 table entries — R2C2 validates C-to-Rust translations in Rocq, a verified Dafny-subset-to-CakeML compiler exists (CPP 2026), verified lexers and parsers arrived (Earley, Coqlex, ZipLex, VUPER), and refactoring proofs remain small-scale; no verified translator between full real languages, no verified JS parser or C++/C# pretty-printer was found.
tags: [transpiler, converters, cpp, csharp, javascript, wasm]
sources: [raw/formal-verification/verified-source-to-source-latest.md]
updated: 2026-12-20
---

# Verified source-to-source translation, 2024–2026

The 2024–2026 state of verified and validated source-to-source translation, refactoring, lexers, parsers, pretty-printers and language migration. It extends the round-1 [source-to-source verification](source-to-source-verification.md) baseline and cross-references [translation validation, a deep dive](translation-validation-deep.md) (DeCompCert) and [LLM-assisted translation](llm-assisted-translation-and-verification.md). The raw document has six landscape tables (48 rows: §2.1 source-to-source translation and adjacent verified transformation, 8; §2.2 lexers, parsers, pretty-printers and round-trip results, 14; §2.3 refactoring, 8; §2.4 language migration C/C++ → Rust and other pairs, 12; §2.5 WebAssembly-to-C tools, 3; §2.6 type-preserving translation and cross-language reasoning, 3) and eight narrative sections (§3.1–3.8), with gaps in §4.

## Headline findings

- **No verified or validated general-purpose source-to-source translator between two full real programming languages was found** — consistent with the round-1 baseline. The 2024–2026 additions are narrower and stronger: a verified compiler from an imperative Dafny subset to CakeML, a Rocq-checked refinement validator for C-to-Rust translations (R2C2), an automated formal equivalence checker for source-to-source HLS transformations (FPGA 2024), and the verified decompiler DeCompCert.
- **R2C2 (Kim, Ryu, Hong; arXiv:2611.18036, 2026-11-13) is the most directly relevant 2026 result.** It proves in Rocq that the LLVM IR compiled from a Rust translation *refines* the LLVM IR compiled from the C source — a proof per translation, not per translator. Proof construction is automated by AI agents, but "since Rocq checks the proofs, the agents need not be trusted". Reported: 486 of 519 LLM-produced C-to-Rust translations proved correct without bounding executions, three incorrect translations found with counterexamples, 23.3 minutes and US$2.91 per validation on average (`gpt-6.1-sol`). **validated** (Rocq kernel; trusted: a Vellvm-variant LLVM IR semantics, the CRIS refinement framework, common abstractions, library specs). The paper states no existing rule-based or LLM-based C-to-Rust translator has been formally verified.
- **A verified source-to-source compiler between two real languages now exists for a small subset.** Nezamabadi, Myreen and Tan (CPP 2026; arXiv:2512.05262, 2025-12-04): a functional big-step semantics for an imperative Dafny subset (mutually recursive method calls, while loops, arrays) and, in HOL4, a verified VCG and verified compiler to CakeML programs, after which the verified CakeML compiler produces machine code. **verified** (HOL4).
- **Verified parsers, lexers and round-trip properties are the most active 2024–2026 area**, overturning earlier "none found" statements: **A Verified Earley Parser** (Rau & Nipkow, ITP 2024; Isabelle/HOL; soundness and completeness of the recogniser, soundness of the parser); **Robust Verification of PEG Parser Interpreters** (IEEE S&P Workshops 2024; PVS); **Coqlex** (Ouedraogo, Scherer, Strassburger, *Programming* 8(1) 2024; Coq-verified generated lexers; Ada lexer in an industrial project); **VUPER** (Zhou et al., CCS 2026; Rocq; ASN.1 UPER parser/serializer combinators with round-trip properties; 20 inconsistency types in 11 parsers); **ZipLex** (Chassot & Kunčak, CAV 2026; Stainless for Scala; lexing and printing proved mutual inverses under longest-match semantics, linear time, "the first lexer that comes with invertibility proofs for printing token sequences"); **Lambek D** (PACMPL 2025; Agda prototype); a PKCS#1 signature parser verified with Frama-C (2025) and an LLM-assisted 2026 follow-up; an EverParse-based "Access Control as Verified Parse Constraints" (arXiv:2609.12488) deployed on seL4.
- **Rattle (Anthropic, repository released December 2026; full local source audit in [Rattle compiler verification](rattle-compiler-verification.md)) needs a careful reading.** Its `compiler/syntax` parser is "proved to agree with the grammar in `specs/Grammar.antt`" in the project's AnTT proof system (non-panicking, well-shaped trees, spans split no character), while the project's threat model states that surface-to-MIR front-end lowering is trusted and "best effort" ("it silently miscompiles some programs" and "the source language has no formal semantics yet"), with end-to-end verification (`IsCompiledFrom`) beginning at structured MIR; `ItemHandle` round-trip is only tested. Press headlines about "three bugs" were seen only as titles.
- **Verified pretty-printers and round-trip printers: better than "none found", still thin.** **A Pretty Expressive Printer** (OOPSLA 2023; Lean) proves validity and optimality, not round-tripping. **ZipLex** (2026) proves invertibility of lexing and printing (tokens ↔ text). **Biparsers** (PACMPL 2025) formalises a parser–printer pair as a lens with exact-printing, but claims no machine-checked proof. **JSIR** (Google, arXiv:2612.14022, 2026-12-08) is a reversible MLIR-based JavaScript IR whose round-trip is *tested* (99.99% of 37,314 files). **No verified pretty-printer for C++, C# or JavaScript, and no round-trip theorem for a full language's printer, was found.**
- **Verified/formal refactoring is small-scale and spread across several systems**: Refactoring-as-Propositions (Prebet & Platzer, LNCS 2026; KeYmaera X for hybrid systems); REM2.0 (Britton, Pak, Potanin, arXiv:2601.19207; opt-in Coq equivalence proofs via Charon/Aeneas for a Rust subset); Specification-Guarded Refactoring (Barwell, Brown, Sarkar, LNCS 2024; dependently typed); Fischer et al. (JOT 2025; Isabelle/HOL model-level refactoring); synthesis-backed Revamp and Cobbler (PACMPL 2024; CEGIS equivalence checks, not proof assistants); EquivcheckEr (Erlang 2024; random testing). No 2024–2026 continuation of Sultana & Thompson's Isabelle/HOL refactoring line and no verified refactoring for JavaScript/TypeScript was found.
- **Non-LLM C/C++-to-Rust translation in 2024–2026 is still unverified in the formal sense**: Scylla (Fromherz & Protzenko, OOPSLA 2026; type-directed translation of an applicative C subset to safe Rust), Cpp2Rust (Popescu et al., PLDI 2026; automatic C++ to safe Rust, WOFF2 2% penalty, Brunsli 6× slower), the Hong & Ryu static-analysis line (ASE 2024; OOPSLA 2024; ASE 2025 Forcrat), Oxidize (arXiv:2609.30062, macros preserved), a CACM November 2025 overview, an NDSS 2025 user study. All tested; R2C2 is the first per-translation formal validation found. C2Rust, Laertes and Crown remain the 2021–2023 baselines. DARPA TRACTOR is programme-level context (primary page unreachable).
- **Other migration pairs (Java→Kotlin, Python 2→3, JavaScript→TypeScript): no formal-verification work found**; only LLM-based items (J2KMigBench, arXiv:2612.00798; DepWareTrans, arXiv:2608.14128) validated by compilation and tests.
- **WebAssembly-to-C tools have no verification status**: w2c2 "assumes valid WebAssembly input and does not perform full validation" (tested with the spec suite; optional runtime checks); wabt's `wasm2c` makes no claim and relies on C-compiler behaviour for NaN and recursion conformance. Verified Wasm work found goes the other direction (e.g. CertiCoq-Wasm, 2025, title only).
- **Type-preserving translation 2024–2026**: "Type-Preserving Flat Closure Optimization" (PACMPL 2025) and "A Mostly CPS, Partly ANF Translation of Dependent Types" (IFL 2024); Hotpot (arXiv:2609.32877, Rocq) is a multi-language program logic for cross-language reasoning.

## The landscape, condensed

### Verified and validated translation (§2.1, condensed)

| Work (venue) | What it covers | Assurance |
|---|---|---|
| R2C2 (arXiv:2611.18036, 2026) | C → Rust, validated at LLVM IR level; refinement proof in Rocq per translation; AI agents propose proofs | validated — Rocq kernel; 486/519 proved; 3 incorrect; 23.3 min, US$2.91 each |
| Verified VCG and Verified Compiler for Dafny (CPP 2026; arXiv:2512.05262) | Imperative Dafny subset → CakeML, then CakeML's verified compiler | verified (HOL4) |
| Formal Verification of Source-to-Source Transformations for HLS (FPGA 2024) | C/C++ → HLS-ready C/C++ equivalence checking | validated — automated formal verification |
| DeCompCert (arXiv:2611.18055, 2026) | CompCert-generated AArch64 → CompCert C (decompiler) | verified (Rocq) validators/transformations; proposers untrusted |
| A Layered Certifying Compiler Architecture (FUNARCH 2025); SLE 2026 U2BCerT; MODELS 2024; Pancake-to-Viper (PLOS 2026) | Certifying architecture; UML state machines → Event-B; pluggable semantics; Pancake → Viper | architecture/B-method; transpiler not verified |

### Lexers, parsers, pretty-printers and round-trip (§2.2, condensed)

| Work (venue) | What it covers | Assurance |
|---|---|---|
| A Verified Earley Parser (ITP 2024) | General context-free parsing | verified (Isabelle/HOL): soundness and completeness |
| Robust Verification of PEG Parser Interpreters (IEEE S&P Workshops 2024) | PEG parsing, proof-of-parse extraction | verified (PVS) |
| Coqlex (Programming 8(1), 2024) | Generated lexers with Coq proofs; Ada lexer | verified (Coq) |
| VUPER (CCS 2026; arXiv:2608.09094) | ASN.1 UPER parser/serializer combinators; round-trip properties | verified (Rocq; extracted OCaml) |
| ZipLex (CAV 2026) | Linear-time lexing; lexing and printing proved mutual inverses | verified (Stainless/SMT for Scala) |
| Lambek D (PACMPL 2025); PKCS#1 Frama-C (2025, 2026); Access Control as Verified Parse Constraints (2026) | Intrinsic parser verification (Agda); deductive C parser; EverParse validator on seL4 | verified (Agda); verified (Frama-C); SMT-checked |
| Rattle parser (Anthropic, 2026-12-17) | Parser proved against `specs/Grammar.antt` in AnTT; front end trusted | verified component in AnTT; front end best effort |
| Biparsers (PACMPL 2025); A Pretty Expressive Printer (OOPSLA 2023); JSIR (arXiv:2612.14022) | Exact-printing lens; layout validity/optimality; reversible JS IR | no machine-checked proof claimed; verified (Lean, validity/optimality); tested (99.99% of 37,314 files) |
| CakeML PEG parser (POPL 2014); LR(1) parser validator (ESOP 2012) | Concrete syntax; CompCert's C99 parser | verified (HOL4); verified (Coq-validated LR(1) automaton) |

### Refactoring, migration, Wasm-to-C and type preservation (§2.3–§2.6, condensed)

| Work | What it covers | Assurance |
|---|---|---|
| Refactoring-as-Propositions (LNCS 2026); REM2.0 (2026); Specification-Guarded Refactoring (2024); Fischer et al. (JOT 2025) | Hybrid systems; Rust extract-function; dependently typed; model-driven architecture | verified (KeYmaera X); Coq via Charon/Aeneas; Idris-line; Isabelle/HOL |
| Revamp; Cobbler; EquivcheckEr (2024) | Java ADT refactoring; Elm/Python synthesis; Erlang projects | CEGIS equivalence check; canonicalisation; random testing |
| Scylla (OOPSLA 2026); Cpp2Rust (PLDI 2026); Hong & Ryu line (ASE 2024, OOPSLA 2024, ASE 2025); Oxidize (2026) | C/C++ → Rust (non-LLM) | tested only |
| "Translating C To Rust: Lessons from a User Study" (NDSS 2025); CACM 2025 overview; DARPA TRACTOR; C2Rust/Laertes/Crown | User study; overview; programme; baselines | tested / programme context |
| J2KMigBench (2026); DepWareTrans (2026) | Java→Kotlin etc. | LLM-based; compile/test validation only |
| w2c2; wasm2c; CertiCoq-Wasm | Wasm→C tools; Coq→Wasm (context) | no verification claim; no verification claim; verified per title |
| Type-Preserving Flat Closure Optimization (2025); Mostly CPS, Partly ANF (IFL 2024); Hotpot (2026) | Closure conversion; dependent-type-preserving CPS; multi-language program logic | type preservation claimed; by construction; verified (Rocq) |

## Gaps

- **No verified source-to-source translator between full real languages**; Dafny→CakeML is a subset, R2C2 validates per translation at the LLVM IR level (conditional on C/Rust-to-IR compilation and on the mechanised IR semantics).
- **No verified JavaScript parser, no verified C++/C# pretty-printer, no full-language parse–print round-trip theorem.** Round-trip properties reached tokens (ZipLex) and binary formats (VUPER), not source-language pretty-printers.
- **No formal assurance for Java→Kotlin, Python 2→3 or JavaScript→TypeScript** in 2024–2026.
- **No verified WebAssembly-to-C translator**; w2c2 and wasm2c are unverified.
- **C/C++-to-Rust translators remain formally unverified**; R2C2 is the first formal validation and was evaluated on LLM translations.
- **Refactoring verification remains small-scale**; none targets JavaScript or TypeScript.
- **Negative results are weakened by backend degradation** (Google SERP rate-limited; scholarly providers gated), so absences are "none found in this session".

## What it means for a JavaScript → C++/C# converter `[inference]`

The raw document's §3.8, all `[inference]`:

1. **The R2C2 pattern is the closest template for a source-to-source validator — but it needs a shared mechanised IR.** R2C2 compiles both sides to LLVM IR and proves refinement in Rocq over Vellvm; a JS→C++/C# converter has no shared mechanised IR. One would have to define a common core IR with a Rocq semantics and prove the converter's own translations are refinements — the same trust-boundary problem, now with a demonstrated proof-engineering method.
2. **Per-translation validation with a proof assistant is now demonstrably practical for a file-sized program** (23.3 minutes, ~US$3, 486/519 proved) — but R2C2's proofs are about compiled LLVM IR, and the JavaScript value model (doubles/`-0`/`NaN`, strings, property order, prototypes) has no counterpart in that IR.
3. **Lexing/parsing/printing components are now reusable at the component level** (Coqlex, ZipLex, Earley, PVS PEG, VUPER) — none instantiated for JavaScript, C++ or C#. The most directly transferable design is an invertible printer in the style of ZipLex/Biparsers for the emitted C++/C# text (print∘parse = id), a weaker but useful property than semantic preservation.
4. **Verified subset-to-subset compilation exists when an ecosystem already has a verified semantics and back end** — the Dafny-subset → CakeML shape. The analogous move: define a small typed JavaScript core, formalise it, and target CompCert C or a verified IR; C++ or C# targets still lack any verified back end or semantics.
5. **No change to the earlier conclusion**: the blockers remain (no mechanised ECMAScript/C++/C# semantics, no verified JavaScript parser, no verified C++/C# pretty-printer, no verified GC/event-loop/FFI model, and `eval`/`Proxy`/getters that defeat per-program proofs without a restricted contract). The ladder is unchanged: differential testing → validated local checks per translation rule → verified validator per rule → verified core subset.

## Related pages

- [Formal assurance levels](../concepts/formal-assurance-levels.md) · [Verified transformations](../concepts/verified-transformations.md) · [The trusted computing base of a verified compiler](../concepts/compiler-trust-base.md) · [Mechanised semantics](../concepts/mechanised-semantics.md)
- [Source-to-source verification](source-to-source-verification.md) · [Translation validation, 2024–2026: a deep dive](translation-validation-deep.md) · [LLM-assisted translation, validation and proof writing](llm-assisted-translation-and-verification.md)
- [Verified compilation and mechanised semantics, 2025–2026](latest-verified-compilers-2026.md) · [Mechanised semantics for C++, C#, Java and the JVM/CLR](cpp-csharp-java-formal-semantics.md) · [JavaScript engines and JIT compilers, 2024–2026](javascript-engines-and-jit-verification.md) · [Verified runtimes and garbage collection](verified-runtimes-and-gc.md)
- [Formal verification for a JavaScript-to-C++/C# converter](../analyses/formal-verification-for-js-converters.md)

## Sources

- [raw/formal-verification/verified-source-to-source-latest.md](../../raw/formal-verification/verified-source-to-source-latest.md) — §1 summary, §2 landscape tables, §3.1–3.8 per-topic detail, §4 gaps and observations, §5 sources, §6 unverified.

## Unverified

- **"Anthropic's Rattle has a verified parser — three bugs found"** was seen only in news headlines; what the bugs are, and whether they concern the grammar specification rather than the proof, is unverified. The `compiler/syntax` README and `THREAT_MODEL.md` were fetched.
- **"Verified Pointer Arithmetic Refactoring for Safer C-to-Rust Translation"** (2026) is an OpenAlex dataset record only; no paper found. **The 2025 PKCS#1 Frama-C paper's abstract** was null in OpenAlex.
- **Several items were read as abstracts or metadata only**: PEG parser interpreters; Lambek D; Flat Closure Optimisation; Mostly CPS/Partly ANF; Equivalence by Canonicalization; EquivcheckEr; Engineering Verified Model Transformations; Pancake-to-Viper; Access Control as Verified Parse Constraints; Hotpot; CertiCoq-Wasm; the OOPSLA 2024 output-parameters paper; the J2KMigBench and DepWareTrans records.
- **R2C2's full trust-base discussion**, **ZipLex's Stainless soundness assumptions**, **VUPER's proof sizes**, **Rattle's known-bugs list** and **the NTNU 2026 thesis on C-to-Lean translation** were not captured.
- **Sultana & Thompson continuation**, **Menhir/LR(1) validator updates 2024–2026**, **verified JavaScript parser**, **verified C++/C#/JS pretty-printer**, **formal assurance for Java→Kotlin, Python 2→3, JavaScript→TypeScript**, **2024–2026 typed assembly language translation** and **verified Wasm→C** are negative search results under a degraded search channel (Google SERP rate-limited; OpenAlex timeouts; DARPA TRACTOR page unreachable), not proofs of absence.
