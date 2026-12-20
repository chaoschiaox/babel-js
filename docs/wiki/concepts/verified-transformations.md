---
title: Verified program transformations
type: concept
summary: The transformations with machine-checked correctness proofs are passes inside verified compilers on intermediate languages with formal semantics — register allocation, instruction selection, SSA construction, scheduling, garbage collection — plus verified collectors, allocators, parsers and lexers, a few refactorings on small models, one verified Dafny-subset compiler and one decompiler; none translates JavaScript to C++ or C#.
tags: [transpiler, aot, cpp, converters, wasm]
sources: [raw/formal-verification/source-to-source-verification.md, raw/formal-verification/translation-validation.md, raw/formal-verification/compcert.md, raw/formal-verification/wasm-and-machine-code.md, raw/formal-verification/latest-verified-compilers-2026.md, raw/formal-verification/translation-validation-deep.md, raw/formal-verification/verified-source-to-source-latest.md, raw/formal-verification/verified-runtimes-and-gc.md, raw/formal-verification/compcert-family-deep-dive.md, raw/formal-verification/javascript-engines-and-jit-verification.md, raw/formal-verification/cpp-csharp-java-formal-semantics.md, raw/formal-verification/rattle-technical-deep-dive.md]
updated: 2026-12-20
---

# Verified program transformations

A verified transformation is a program-to-program translation with a machine-checked proof that it preserves behaviour, stated against formal semantics of its input and its output. The source-to-source document's finding is that these are never translations between two real programming languages: they are compiler passes over an intermediate language designed to be formalised, or proofs about individual refactorings on a small model of a language.

## Inside compilers

| Transformation | Where | System | Grade |
|---|---|---|---|
| Closure conversion | CakeML back end (ICFP 2016) | HOL4 | Verified |
| Pattern-match compilation | CakeML back end | HOL4 | Verified |
| Constant folding, dead-code elimination | CakeML back end; CompCert; Vellvm's SSA passes | HOL4; Rocq | Verified |
| SSA construction | Ullrich and Lohner (AFP 2016; CC 2016) | Isabelle/HOL | Verified; the extracted OCaml replaced CompCertSSA's unverified construction |
| SSA middle-end & destruction with coalescing | CompCertSSA middle-end (TOPLAS 2014); "Mechanizing conventional SSA for a verified destruction with coalescing" (CC 2016) | Rocq | Verified |
| O3 MIR & Mid/Low SSA optimisations + Rideau–Leroy regalloc validation | Rattle `backend/passes` & `codegen/optimizing` (inlining, SROA, GVN, LICM, loop vectorization, `check_alloc`) | AnTT | Verified / Validated by verified checker |
| Register allocation | CompCert: untrusted graph colouring, checker proved in Coq | Rocq | Validated by a verified checker |
| Register allocation | CakeML (iterated register coalescing); Blazy et al. (coalescing graph colouring) | HOL4; Rocq | Verified |
| Instruction selection | CakeML | HOL4 | Verified |
| Instruction selection | VeriISLE, for Cranelift's ISLE rules | SMT (cvc5, Z3) | Validated; hand-written specifications and solvers trusted; Wasmtime's CI runs it on every ISLE change |
| Instruction scheduling | Tristan and Leroy (POPL 2008): list and trace scheduling | Coq | Validated by verified validators (see "Unverified") |
| Lazy code motion | Tristan and Leroy (PLDI 2009) | Coq | Validated by a verified validator |
| Software pipelining | "A simple, verified validator for software pipelining" (POPL 2010) | Coq | Validated by a verified validator |
| Instruction scheduling | "Fully Verified Instruction Scheduling" (Yang, Shirako, Sarkar, PACMPL 2024, DOI 10.1145/3689739) | — | Verified |
| Loop-invariant code motion | "Formally Verified Loop-Invariant Code Motion and Assorted Optimizations" (2022) | — | Verified |
| Alias analysis | Robert et al. (2012) | Coq | Verified (soundness) |
| Garbage collection | CakeML's generational copying collector (ITP 2017); CertiGC (2026: multi-generation copying C collector with mutable references, Coq with VST over CompCert C; earlier v2.0 OOPSLA 2019); the OCaml 4.14.1 bytecode runtime's mark-and-sweep collector (JAR 2025, F*/Low* → C); SafeJIT's ~100-line mark-sweep GC (Lean 4) | HOL4; Rocq; F*; Lean 4 | Verified (CertiGC: `garbage_collect_isomorphism`, 30,211 Rocq lines for 272 lines of C) |
| Inlining and specialisation | PureCake (ESOP 2024) | HOL4 | Verified |
| Parsing | CompCert's LR(1) parser: a Menhir-generated automaton checked against the C99 grammar (ESOP 2012) | Coq | Validated by a verified validator (see "Unverified") |
| Parsing and type inference | CakeML's PEG parser (POPL 2014) and type inferencer (IFL 2015), both proved sound and complete | HOL4 | Verified |
| Wasm-to-Wasm optimisation | Whisk: each pass emits a certificate checked by an independent validator | Z3, CVC4 | Certifying; the validator is trusted, not verified |

## What the 2026 deep dives add

- **Per-translation validation of source-to-source translation.** R2C2 (Kim, Ryu, Hong; arXiv:2611.18036, 2026-11-13) proves in Rocq, per translation, that the LLVM IR of a C-to-Rust translation refines the LLVM IR of the C source, over a Vellvm variant; 486 of 519 LLM-produced translations proved correct without bounding executions, 3 incorrect found, 23.3 minutes and US$2.91 per validation; AI agents propose proofs, the Rocq kernel checks them. **Validated.** Trivet (arXiv:2609.19583, Lean) is a Lean-checked LLM-in-the-loop validator for LLVM IR (147/148).
- **A verified compiler between two real languages, for a subset.** The verified Dafny-subset → CakeML compiler and VCG (Nezamabadi, Myreen, Tan, CPP 2026; HOL4): a functional big-step semantics for an imperative Dafny subset (mutually recursive methods, while loops, arrays), a verified compiler to CakeML, then CakeML's verified compiler to machine code. **Verified.**
- **Verified collectors and allocators.** CertiGC (2026), CakeML's generational copying collector, the OCaml GC, SafeJIT's GC; Verified Sequential Malloc/Free (ISMM 2020) and StarMalloc (PACMPL 2024). See [Verified runtimes and garbage collection](../sources/verified-runtimes-and-gc.md).
- **Verified lexers and parsers (2024–2026).** A Verified Earley Parser (ITP 2024, Isabelle/HOL); Robust Verification of PEG Parser Interpreters (IEEE S&P Workshops 2024, PVS); Coqlex (Programming 8(1), 2024, Coq); VUPER (CCS 2026, Rocq, ASN.1 UPER parser/serializer round-trip); ZipLex (CAV 2026, Stainless, invertible lexing and printing); Lambek D (PACMPL 2025, Agda); a PKCS#1 parser verified with Frama-C (2025); Rattle's parser proved against its grammar spec in AnTT (2026). None is for JavaScript, C++ or C#.
- **Verified JITs and engine components.** SafeJIT (2026, Lean 4, safety of RISC-V/x86-64 binaries of a JavaScript-subset engine with a speculating JIT); CoreJIT/FM-JIT (Coq model JITs, POPL 2021, POPL 2023); VeRA (PLDI 2020, Firefox range analysis); Icarus (SOSP 2024, SpiderMonkey CacheIR stub generators); arm-tv (OOPSLA2 2025, LLVM AArch64/x86-64 translation validation); mlir-tv (CAV 2022); Optimuzz (PLDI 2025).
- **Verified separate compilation covers only CompCert-linked units.** CompCert 3.18 (2026-08-31) has `separate_transf_c_program_correct` (since 2.7, 2016) for units compiled by CompCert; CompCertM (POPL 2020; open simulations), CompCertO (PLDI 2021), CompCertOC (PACMPL 2025), CompCertELF (OOPSLA 2020), CompCertS (JAR 2019), CompCertTSO (JACM 2013) and CompCertSSA (ESOP 2012; TOPLAS 2014) live in forks; CompCert-KVX/Chamois combines an untrusted transformation with a verified checker. The 2026 Lean ports CompCert4Lean (4,908 obligations, six weeks; its audit caught 1,091 statements reduced to `True` before translation) and VessaCC (typed SSA IR; 1.58× geomean speedup over 3.17) are agent-driven. See [The CompCert family and derivatives](../sources/compcert-family-deep-dive.md).

## Why some passes are validated instead of proved

The translation-validation document lists the reasons CompCert's own components were built as "untrusted proposer plus verified checker" rather than proved directly:

- **Register allocation.** The graph-colouring heuristic "is difficult to prove correct directly", so it runs as untrusted Caml code and a checker proved in Coq decides three conditions on its result. Compilation aborts if the check fails.
- **Parsing.** "Only the validator needs to be formally verified, but not the parser generator itself, reducing the overall proof effort." ISO C99 is not an SLR grammar, so a verified SLR parser generator would not have been enough.
- **Scheduling and lazy code motion.** Implemented as verified validators, on the argument that verifying the validator "can be significantly less involved than formal verification of the compilation pass, yet provide the same level of assurance".
- **Decompilation.** DeCompCert (2026 preprint) lets untrusted OCaml and Datalog analyses propose candidate reconstructions, which verified validators accept or reject.

## Outside compilers

- **Refactoring.** Sultana and Thompson proved individual Haskell refactorings in Isabelle/HOL; Garrido and Meseguer specified and verified three Java refactorings against an executable Maude semantics (formal, not a proof assistant). 2024–2026: Refactoring-as-Propositions (Prebet & Platzer, LNCS 2026; KeYmaera X for hybrid systems), REM2.0 (Britton, Pak, Potanin, arXiv:2601.19207; Coq equivalence proofs via Charon/Aeneas for a Rust subset), Specification-Guarded Refactoring (Barwell, Brown, Sarkar, LNCS 2024; dependently typed), model-level refactoring in Isabelle/HOL (Fischer et al., JOT 2025), and synthesis-backed Revamp and Cobbler (PACMPL 2024; CEGIS equivalence checks, not proof assistants); EquivcheckEr (Erlang 2024) is random testing only. The proofs are for a model of the language, not for an implementation. No verified refactoring for JavaScript or TypeScript was found.
- **Language migration.** The C-to-Rust tools (C2Rust, Laertes, Crown; 2024–2026: Scylla OOPSLA 2026, Cpp2Rust PLDI 2026, the Hong & Ryu analyses, Oxidize) rely on testing and static ownership analysis. Where that literature says "verification", it means Rust's own type system checking the translated code, not a proof of the translation. R2C2 (2026) is the first per-translation formal validation found; it validates LLM-produced translations at the LLVM IR level. WebAssembly-to-C tools (w2c2, wasm2c) make no verification claim.
- **Verified parsers and lexers.** The verified parser line of 2024–2026 (Earley, PEG interpreters, Coqlex, VUPER, ZipLex, Lambek D) is listed above; CompCert's LR(1) parser validator (ESOP 2012) and CakeML's PEG parser (POPL 2014) remain the pre-2024 instances. No verified JavaScript parser was found.
- **Decompilation.** DeCompCert is a Rocq-verified decompiler for AArch64 assembly generated by CompCert. It reconstructs CompCert C through nine reverse passes and, without retained function signatures, validated 2,606 of 3,164 contexts (82.4%) in the authors' evaluation; its cumulative portfolio with other information reaches the same 82.4% (inference alone 1,874 = 59.2%; platform 2,218 = 70.1%; Ghidra 2,325 = 73.5%; IDA 2,407 = 76.1%). Faultless (2026 preprint) compares neural-decompiler output against a deterministic decompiler by symbolic execution; it is not stated to be verified.
- **Translation into a proof assistant.** CakeML's HOL4 translator is proof-producing: it generates an AST from HOL functions and proves the AST has the same behaviour. Aeneas, SMLtoCoq and Sail are trusted bridges whose output the target kernel checks. Hotpot (arXiv:2609.32877, Rocq) is a multi-language program logic for cross-language reasoning, not a translator.
- **Pretty-printing.** No verified pretty-printer with a round-trip theorem for a full language was found. ZipLex (CAV 2026) proves lexing and printing mutual inverses for token sequences; Biparsers (PACMPL 2025) formalises exact-printing parser–printer pairs as a lens without a machine-checked proof; A Pretty Expressive Printer (OOPSLA 2023, Lean) proves layout validity and optimality, not round-tripping; JSIR (arXiv:2612.14022) is tested (99.99% of 37,314 files round-trip). No verified pretty-printer for C++, C# or JavaScript was found.

## Effort

No person-year figure was confirmed from a fetched source. The scale visible in the sources: the Isabelle SSA construction is a single AFP entry by two authors; CertiGC names four contributors; CakeML's 2016 back-end paper has six authors and the project has run from POPL 2014 to active in 2026; Vellvm runs from 2013 to 2025. Each is at least a paper-scale effort, and an end-to-end verified compiler is a multi-year programme. The 2026 figures: SafeJIT is about 502,000 lines of Lean for 6,808 lines of C (about 74:1), built in about four weeks by one researcher with AI agents; CertiGC is 30,211 lines of Rocq for 272 lines of stripped C (a four-line loop body needing 452 lines of proof script); CompCert4Lean discharged 4,908 obligations in six weeks; R2C2 runs at about 23 minutes and US$2.91 per validation.

## What this means for a JavaScript converter

- **No verified transformation takes JavaScript as input or C++ or C# as output.** The closest work is TurboTV, which validates V8 TurboFan IR-to-IR reductions, and SafeJIT (2026), whose Lean 4 proof covers the JIT back end of a JavaScript-subset engine — safety, not ECMAScript conformance.
- **R2C2 is the closest template for a per-translation validator**, but it needs a shared mechanised IR: it compiles both sides to LLVM IR and proves refinement in Rocq. A JavaScript → C++/C# converter has no such IR.
- **Verified subset-to-subset compilation exists when an ecosystem already has a verified semantics and back end** — the Dafny-subset → CakeML shape (CPP 2026). C++ and C# targets still lack any verified back end or semantics.
- **A verified garbage collector could be reused** rather than re-proved (CertiGC, CakeML's collector, the OCaml GC, StarMalloc for allocation). There is no precedent for a collector with JavaScript semantics (`WeakRef`, `FinalizationRegistry`) or for C++ objects with destructors reachable from JavaScript.
- **The front and the back of a source-emitting converter are unproved.** A verified converter needs a parser proved or validated to produce exactly the AST its source semantics is defined on, and a printer proved to emit text that re-parses to the same AST. Verified lexers and parsers now exist (Coqlex, ZipLex, Earley, VUPER) and ZipLex proves token-level invertibility, but neither has a precedent for JavaScript input or for C++/C# output.

## Related pages

- [Formal assurance levels](formal-assurance-levels.md) · [Mechanised semantics](mechanised-semantics.md) · [The trusted computing base of a verified compiler](compiler-trust-base.md)
- [Verified source-to-source transformation](../sources/source-to-source-verification.md) · [Translation validation and certifying compilation](../sources/translation-validation.md) · [CompCert](../sources/compcert.md) · [WebAssembly and machine code in formal verification](../sources/wasm-and-machine-code.md)
- 2026 deep dives: [Verified source-to-source translation, 2024–2026](../sources/verified-source-to-source-latest.md) · [Translation validation, 2024–2026: a deep dive](../sources/translation-validation-deep.md) · [Verified runtimes and garbage collection](../sources/verified-runtimes-and-gc.md) · [The CompCert family and derivatives](../sources/compcert-family-deep-dive.md) · [JavaScript engines and JIT compilers, 2024–2026](../sources/javascript-engines-and-jit-verification.md) · [Verified compilation and mechanised semantics, 2025–2026](../sources/latest-verified-compilers-2026.md)
- [AOT compilers](aot-compilers.md) · [Why JavaScript-to-X is hard](why-js-to-x-is-hard.md)
- [Formal verification for a JavaScript-to-C++/C# converter](../analyses/formal-verification-for-js-converters.md)

## Sources

- [raw/formal-verification/source-to-source-verification.md §2.2, §3.2–3.7, §4.5–4.7](../../raw/formal-verification/source-to-source-verification.md) — the verified-transformation table, refactoring, migration, proof-assistant translation, parsers.
- [raw/formal-verification/translation-validation.md §3.3, §3.5, §3.7, §3.10](../../raw/formal-verification/translation-validation.md) — verified validators in CompCert, the parser and register-allocation validators, DeCompCert and Faultless, the cost comparison.
- [raw/formal-verification/compcert.md §2.2, §3.2, §3.9](../../raw/formal-verification/compcert.md) — the pass chain and which optimisations are absent.
- [raw/formal-verification/wasm-and-machine-code.md §3.6, §3.10, §4.5](../../raw/formal-verification/wasm-and-machine-code.md) — VeriISLE and Whisk.
- [raw/formal-verification/verified-source-to-source-latest.md §1, §2, §4](../../raw/formal-verification/verified-source-to-source-latest.md) — R2C2, the verified Dafny subset, verified parsers and lexers, refactoring, C/C++-to-Rust migration.
- [raw/formal-verification/translation-validation-deep.md §1–§4](../../raw/formal-verification/translation-validation-deep.md) — arm-tv, TurboTV, Optimuzz, mlir-tv, Trivet, DeCompCert, Faultless.
- [raw/formal-verification/verified-runtimes-and-gc.md §1–§4](../../raw/formal-verification/verified-runtimes-and-gc.md) — CertiGC, the CakeML and OCaml GCs, StarMalloc, Verified Sequential Malloc/Free.
- [raw/formal-verification/compcert-family-deep-dive.md §1–§4](../../raw/formal-verification/compcert-family-deep-dive.md) — CompCert 3.18, the derivatives, CompCert4Lean and VessaCC.
- [raw/formal-verification/javascript-engines-and-jit-verification.md §1, §3.1–3.6](../../raw/formal-verification/javascript-engines-and-jit-verification.md) — SafeJIT, CoreJIT, VeRA, Icarus, TurboTV, Optimuzz.
- [raw/formal-verification/latest-verified-compilers-2026.md §1–§4](../../raw/formal-verification/latest-verified-compilers-2026.md) — the 2025–2026 verified-compilation landscape.
- [raw/formal-verification/rattle-technical-deep-dive.md §Part 4](../../raw/formal-verification/rattle-technical-deep-dive.md) and [Rattle compiler verification](../sources/rattle-compiler-verification.md) — Rattle's 6 MIR-to-MIR pass suites and 3 x86-64 codegens.

## Unverified

- Nothing was built or run. Every evaluation figure is a source's own report.
- **CakeML's intermediate-language count:** the ICFP 2016 CakeML backend paper states 12 intermediate languages (and 5 target architectures at that time), whereas cakeml.org currently says "several intermediate languages" and 6 target architectures.
- **CompCert's parser status (resolved in 2026 deep dive):** CompCert's LR(1) parser is generated by `menhir --coq` from `cparser/Parser.vy` and validated by the Coq-proved vendored `MenhirLib` validator (shipped since CompCert 2.3 in 2014); only the lexical pre-parser and C elaboration remain unverified.
- **Instruction scheduling in CompCert releases is unclear.** The 2009 CACM article describes list and trace scheduling as implemented by the verified-validator approach. Monniaux and Boulmé (2022), as quoted in the CompCert document, say the scheduling validators "were not integrated into CompCert releases". The 21 passes of the 3.18 driver include no scheduling pass.
- **"Fully Verified Instruction Scheduling" (2024)** is recorded from the CompCert deep dive (Yang, Shirako, Sarkar, PACMPL 2024, DOI 10.1145/3689739); its abstract was not read in the round-1 pass.
- **Not confirmed**: migration with assurance for C to Ada, Java to Kotlin, Python 2 to 3 or JavaScript to TypeScript; verified parser combinators (superseded: verified parsers and lexers are now listed in the 2026 section); Crown, CRUST, Ducker; "Translation validation of a pattern-matching compiler" (title only).
- **DeCompCert's figures are the authors' own** and the paper is a preprint. **R2C2's and CompCert4Lean's cost figures** are the authors' own reports; **Rattle's parser proof** is relative to its grammar spec in AnTT with the rest of the front end trusted; **Trivet's 147/148** is from its abstract.
