---
title: Mechanised semantics
type: concept
summary: A formal definition of a language in a proof assistant is the prerequisite for every verified translator — it exists for CompCert C, an SML subset, LLVM IR, Wasm 2.0 and several instruction sets, for JavaScript only at ES5/ES5.1 and at clause level, for C++ only at fragment level (object model, concurrency) and for C# not at all.
tags: [javascript, cpp, csharp, wasm, conformance, transpiler]
sources: [raw/formal-verification/javascript-formal-semantics.md, raw/formal-verification/wasm-and-machine-code.md, raw/formal-verification/verified-compilers.md, raw/formal-verification/compcert.md, raw/formal-verification/source-to-source-verification.md, raw/formal-verification/translation-validation.md, raw/formal-verification/cpp-csharp-java-formal-semantics.md, raw/formal-verification/latest-verified-compilers-2026.md, raw/formal-verification/verified-runtimes-and-gc.md, raw/formal-verification/javascript-engines-and-jit-verification.md, raw/formal-verification/compcert-family-deep-dive.md, raw/formal-verification/rattle-technical-deep-dive.md]
updated: 2026-12-20
---

# Mechanised semantics

Every verified translator's theorem is stated relative to a formal semantics of its source and its target. CompCert's is a statement about `Csem.semantics p` and `Asm.semantics (transf p)`. The source-to-source document's first finding is that what blocks a verified JavaScript converter is the absence of such semantics, not the absence of proof technique. This page collects where mechanised semantics exist, what they cost, and what is missing for JavaScript, C++ and C#.

## Two kinds

| Kind | What it is | Examples | What it gives |
|---|---|---|---|
| Proof-assistant mechanisation | Definitions and theorems checked by a small kernel (Rocq/Coq, Isabelle/HOL, HOL4, F*) | CompCert C; CakeML's SML subset; Vellvm; WasmCert-Rocq; WasmCert-Isabelle; Sail-generated instruction-set models | A statement to prove translations against |
| Executable formal specification | Rules written so that they can run, in K, Skel or a tool's own intermediate representation | KJS; JSkel; ESMeta; KWasm; Cerberus (C) | An interpreter and an oracle for testing; no machine-checked theorem about the tooling is claimed |

Not every proof-assistant development is a semantics. Iris-Wasm is a verified program logic for reasoning about Wasm programs, not a mechanisation of the language. Lean4Lean verifies a kernel implementation.

## Where one exists

| Language | Mechanisation | System | Coverage | Label |
|---|---|---|---|---|
| CompCert C | `Csem`, `Cstrategy`, the memory model, "going wrong" | Rocq | ISO C99/C11 subset: no variable-length arrays; `setjmp`/`longjmp` not guaranteed; `long double` is `double` | Verified |
| CompCert's intermediate languages | Clight, Csharpminor, Cminor, CminorSel, RTL, LTL, Linear, Mach, with Asm as the target | Rocq | 300–600 lines each, Clight 1,100 (2009 figures) | Verified |
| An SML subset | CakeML | HOL4 | The CakeML source language | Verified |
| Gallina | Rocq's own language | Rocq | CertiRocq end-to-end proof covers Gallina → C (merged 2026-12-01); Wasm back end marked verified on project wiki (not covered in the 2026-12-04 blog) | Verified (C route; see Unverified for Wasm) |
| Rattle MIR & x86-64 / Linux 6.18 | `rattle/logic/semantics` (`19,889` LOC AnTT Choice Trees) + `x86-model` (`90,194` LOC Lean 4 + `137,272` LOC AnTT) | AnTT; Lean 4 | Structured MIR with weak memory; multiprocessor x86-64-v3 + Linux 6.18 process model | Verified (internal theorems; ISA tested against silicon) |
| LLVM IR | Vellvm | Rocq | Memory model, `undef`, underspecification; Vellvm 3.0 (2026-07-07) | Verified |
| WebAssembly | WasmCert-Rocq | Rocq | Wasm 2.0 plus subtyping and tail calls; SIMD is opaque; no GC instructions, threads or relaxed memory model; the binary parser is unverified | Verified |
| WebAssembly | WasmCert-Isabelle, WasmRef-Isabelle | Isabelle/HOL | Wasm 1.0; the verified interpreter is used as a fuzzing oracle for Wasmtime | Verified |
| WebAssembly | KWasm | K | Version not stated | Executable |
| Arm-A, RISC-V, Morello, CHERI, x86 (fragment) | Sail models | Generates Coq, Isabelle and HOL4 definitions, emulators and documentation | Arm-A models translated from Arm's ASL; the RISC-V model is "adopted by the RISC-V Foundation" | Specification; the generator is not confirmed verified |
| RISC-V | riscv-coq | Coq, generated from Haskell | RV32I/RV64I with A and M | Used by bedrock2 |
| JavaScript | JSCert / JSRef | Coq | ES5 | Verified interpreter against the specification |
| JavaScript | KJS | K | ES5.1 core, partial standard library | Executable; 2,782 of 2,782 core Test262 tests |
| JavaScript | S5, λJS, JSkel | — | ES5; ES3; not stated | Executable |
| JavaScript, current specification | ESMeta | Its own representation (Scala and an intermediate representation), extracted from `spec.html` | Current ECMA-262; `-extract:target=es2026`; the submodule is pinned to the living draft | Executable; tested against Test262; in ECMA-262 and Test262 CI; release v0.8.2, 2026-11-09 |
| JavaScript clause 29 | SharedArrayBuffer relaxed memory model (Watt et al.) | Coq, with Alloy | Clause 29 | Verified |
| JavaScript §22.2 | RegExp matching (De Santo et al.); a 2026 Rocq mechanisation (Barrière, Deng, Pit-Claudel, POPL 2026 distinguished paper, PACMPL) | Coq; Rocq | §22.2 | Verified (termination, safety) |
| Java, JVM | Jinja, JinjaThreads, JinjaDCI; Bali; K-Java | Isabelle/HOL; K | Java-like language, JVM, bytecode verifier, compiler; threads and JMM; Java SE 8 class initialisation; Java 1.4 (K-Java) | Verified (Isabelle/HOL); executable and tested (K-Java) |
| C++ (fragments only) | CoreC++; Ramananandro–Dos Reis–Leroy object model; C/C++11 concurrency memory model | Isabelle/HOL; Coq | Multiple inheritance and type safety; object layout, construction/destruction, RAII; axiomatic/operational memory model | Verified (fragments); no templates, name lookup, overload resolution or exceptions |
| C# and CIL/CLR | Gordon & Syme (POPL 2001); Fruja (ETH thesis 2007; papers 2004–2010) | Paper-level | CIL fragment type safety; C# type safety; CLR bytecode verification soundness; CLR exceptions and definite assignment | Paper proofs only; no proof-assistant mechanisation; a 2026 csharplang proposal asks for a Lean 4 core-C# semantics |

## What the 2026 deep dives add

- **C++: three mechanised fragments, no whole language.** CoreC++ (Wasserrab, Nipkow, Snelting, Tip, OOPSLA 2006; Isabelle AFP 2006) — an operational semantics and type-safety proof for multiple inheritance; Ramananandro, Dos Reis, Leroy (POPL 2011, POPL 2012; Coq) — object layout (Itanium-ABI-based), construction/destruction, virtual dispatch, RAII, and a 2012 thesis with a verified compiler from a C++ object-model subset to a 3-address low-level language; and the C/C++11 concurrency memory model (Batty et al. POPL 2011; Nienhuis, Memarian, Sewell OOPSLA 2016; Kang et al. POPL 2017; Isabelle/HOL and Coq). No mechanised semantics of templates, name lookup, overload resolution or exceptions; no K-C++ artefact; no WG21 formalisation. Crane (RocqPL 2026) is an explicitly unverified Rocq → C++26 extraction plugin.
- **C# and the CLR: paper-level only.** Gordon & Syme (POPL 2001) for a Microsoft IL fragment; Fruja's ETH thesis (2007) and papers (2004–2010) for C# type safety, CLR bytecode verification soundness and exceptions. No proof-assistant mechanisation. A 2026 dotnet/csharplang proposal (#10314) for a Lean 4 formal semantics of a core C# subset states that "C# does not currently have an equivalent maintained formal model of the language". Verified compilers target Java bytecode only (the Jinja family, Strecker, Stärk–Schmid); none targets C#, IL or C++.
- **Java and the JVM is the richest mechanised line** — Jinja (Isabelle/HOL, AFP 2005; TOPLAS 2006) with a JVM, bytecode verifier and compiler; JinjaThreads (threads, Java memory model) and JinjaDCI (Java SE 8 class initialisation); the Bali line; K-Java (POPL 2015; executable Java 1.4 semantics, 840 tests); Featherweight Java.
- **JavaScript: no new full-language mechanisation.** The only new Rocq mechanisation is the POPL 2026 distinguished paper on JavaScript regular expressions (Barrière, Deng, Pit-Claudel, PACMPL, DOI 10.1145/3776710). ESMeta v0.8.2 (2026-11-09) remains the current-ECMA-262 executable extraction. No mechanised ECMAScript promises, job queue, event loop, `WeakRef` or `FinalizationRegistry` was found.
- **WebAssembly: Wasm 3.0 (2025) includes garbage collection, but no mechanised semantics of Wasm GC instructions was found.** WasmCert-Rocq (v2.2.1/v2.2.2, 2026-12-17) formalises Wasm 2.0 plus subtyping from the GC proposals and tail calls, not the GC instructions; SpecTec is reported integrated into the WebAssembly specification. Threads and relaxed memory have a paper formal model and an SC-DRF proof ("Weakening WebAssembly", OOPSLA 2019) but no mechanisation; WasmFX (OOPSLA 2023) has paper Preservation and Progress theorems.
- **CompCert family: mainline CompCert 3.18 (2026-08-31) is the latest release; Vellvm 3.0 (2026-07-07) is the current LLVM IR mechanisation.**

## What it costs

- **KJS.** Development "took only four months by a first year PhD student, with no prior knowledge of JavaScript or of the K semantic framework".
- **JSCert.** It "involved 8 people, including domain experts of JavaScript and of Coq, for a year", on the KJS authors' account. Its inductive Coq specification is not executable, so an interpreter had to be written and proved correct, which the same authors call "a huge effort".
- **The RegExp mechanisation.** "The cost of updating the mechanization to account for changes in the original specification is reasonably low."
- **ESMeta.** No published effort figure was fetched. It continuously extracts the current specification and runs in TC39 CI.
- **CompCert.** Ten per cent of the 2009 Coq development (42,000 lines) specifies semantics; each intermediate language takes 300–600 lines, Clight 1,100.

## Keeping a mechanisation in step with its standard

- **SpecTec** (PLDI 2024), for WebAssembly: a domain-specific language and toolchain whose "ultimate goal" is a single normative source that generates specification documents, reference implementations and mechanisations. The fetched material does not say which are generated today; the SpecTec repositories show a Rocq backend pull request (#207, 2026-12-08) and a Mechanization backend pull request (#234, 2026-12-07).
- **ESMeta**, for ECMAScript: it parses `ecma262/spec.html` and tracks the specification through git tags and branches.
- **No work was found that generates a proof-assistant mechanisation directly from the ECMA-262 text.**

## What a mechanised semantics does not give

- **It is part of the trusted base.** A proof is relative to the semantics, so an error in the semantics is not caught by the proof assistant. CompCert 3.5 (2019) had two instruction-set modelling errors, where "the code generated by CompCert was correct, but was proved correct against the wrong specification". See [the trusted computing base](compiler-trust-base.md).
- **It is not a verified parser.** WasmCert-Rocq's binary parser is unverified; JSCert appeals to a "perfect parsing oracle"; no verified or validated JavaScript parser was found.
- **A clause-level proof is not a language.** The RegExp and memory-model proofs cover §22.2 and clause 29, not objects, closures, exceptions or async.

## What is missing for JavaScript, C++ and C#

- **JavaScript.** Full-language mechanised semantics stop at ES5 (2014) and ES5.1 (2015). Searches for mechanisations of ES2015+ features (classes, modules, generators, async, Proxy, private fields) in Coq, Isabelle, Lean, HOL4, Dafny and Sail found none. Of the recurring hard items in [Why JavaScript-to-X is hard](why-js-to-x-is-hard.md), two have Coq mechanisations (regular expressions and the memory model), most of the rest are covered only at ES5 level, and BigInt, Proxy/Reflect, the temporal dead zone, garbage collection, the event loop, modules, `Intl` and `Temporal` have none. The [JavaScript formal semantics](../sources/javascript-formal-semantics.md) page has the full table.
- **C++ and C#.** No mechanised semantics of either full language was found, and no verified compiler targeting either: the C++ work covers fragments (object model, concurrency), C# and CIL are paper-level, and CompCert has no C++ front end. [Mechanised semantics for C++, C#, Java and the JVM/CLR](../sources/cpp-csharp-java-formal-semantics.md) collects what exists.
- **The consequence.** A verified JavaScript-to-C++ or JavaScript-to-C# converter would have to be verified against a hand-written subset semantics on both sides. The CompCert document notes the parallel: CompCert subsets C for the proof, while the JavaScript converters subset JavaScript to make conversion feasible at all.

## Related pages

- [Formal assurance levels](formal-assurance-levels.md) · [Verified program transformations](verified-transformations.md) · [The trusted computing base of a verified compiler](compiler-trust-base.md)
- [JavaScript formal semantics](../sources/javascript-formal-semantics.md) · [WebAssembly and machine code in formal verification](../sources/wasm-and-machine-code.md) · [CompCert](../sources/compcert.md) · [Verified compilers beyond CompCert](../sources/verified-compilers.md) · [Verified source-to-source transformation](../sources/source-to-source-verification.md)
- 2026 deep dives: [Mechanised semantics for C++, C#, Java and the JVM/CLR](../sources/cpp-csharp-java-formal-semantics.md) · [Verified compilation and mechanised semantics, 2025–2026](../sources/latest-verified-compilers-2026.md) · [JavaScript engines and JIT compilers, 2024–2026](../sources/javascript-engines-and-jit-verification.md) · [Verified runtimes and garbage collection](../sources/verified-runtimes-and-gc.md) · [The CompCert family and derivatives](../sources/compcert-family-deep-dive.md)
- [Why JavaScript-to-X is hard](why-js-to-x-is-hard.md) · [How specifications are written](spec-writing-styles.md) · [Test262 and conformance claims](test262-and-conformance-claims.md)
- [Formal verification for a JavaScript-to-C++/C# converter](../analyses/formal-verification-for-js-converters.md)

## Sources

- [raw/formal-verification/javascript-formal-semantics.md §1, §2, §3.1–3.8, §4.1–4.3](../../raw/formal-verification/javascript-formal-semantics.md) — JSCert, KJS, S5, λJS, JSkel, ESMeta, the memory model, RegExp, and the hard-item table.
- [raw/formal-verification/wasm-and-machine-code.md §1, §2.1, §3.1–3.5, §3.11–3.12, §4.1–4.2](../../raw/formal-verification/wasm-and-machine-code.md) — WasmCert-Rocq, WasmCert-Isabelle, WasmRef-Isabelle, Iris-Wasm, SpecTec, KWasm, Sail, Isla, riscv-coq.
- [raw/formal-verification/verified-compilers.md §2, §3.1, §3.2, §3.8](../../raw/formal-verification/verified-compilers.md) — CakeML, CertiRocq, Vellvm and the target languages of the verified compilers.
- [raw/formal-verification/compcert.md §2.3, §3.1–3.3, §3.9, §4](../../raw/formal-verification/compcert.md) — CompCert C, the intermediate languages, the theorem, the absence of C++.
- [raw/formal-verification/source-to-source-verification.md §3.8, §4.1](../../raw/formal-verification/source-to-source-verification.md) — the gap is semantics, not proof technique.
- [raw/formal-verification/translation-validation.md §3.10](../../raw/formal-verification/translation-validation.md) — CompCert's 2009 accounting for semantics and intermediate languages.
- [raw/formal-verification/cpp-csharp-java-formal-semantics.md §1, §2, §4](../../raw/formal-verification/cpp-csharp-java-formal-semantics.md) — CoreC++, Ramananandro et al., the C/C++11 concurrency model, C#/CLR paper-level semantics, Jinja, K-Java.
- [raw/formal-verification/latest-verified-compilers-2026.md §1–§4](../../raw/formal-verification/latest-verified-compilers-2026.md) — Vellvm 3.0, Wasm 3.0, WasmCert-Rocq v2.2.2, SpecTec pull requests, the 2026 JS RegExp mechanisation.
- [raw/formal-verification/verified-runtimes-and-gc.md §3.9–§3.11](../../raw/formal-verification/verified-runtimes-and-gc.md) — Wasm GC, Wasm threads, stack switching.
- [raw/formal-verification/javascript-engines-and-jit-verification.md §3.13](../../raw/formal-verification/javascript-engines-and-jit-verification.md) — JavaScript engine formal semantics 2024–2026 (ESMeta, RegExp).
- [raw/formal-verification/compcert-family-deep-dive.md §1, §3.1](../../raw/formal-verification/compcert-family-deep-dive.md) — CompCert 3.18.
- [raw/formal-verification/rattle-technical-deep-dive.md §Part 2](../../raw/formal-verification/rattle-technical-deep-dive.md) and [Rattle compiler verification](../sources/rattle-compiler-verification.md) — Rattle MIR Choice-Tree semantics and dual Lean/AnTT `x86-model`.

## Unverified

- Nothing was built or run. Effort figures are the sources' own reports.
- **"None found" for full C++ and C# is a search result, not a proof of absence.** Several documents ran against a rate-limited or degraded search backend.
- **Not confirmed**: K's C semantics and KCC; an Isabelle/HOL WebAssembly formalisation by Stievenart and Fink; whether Sail's generator or its generated definitions are verified; the HOL4 x86-64 and ARM models; S5 and λJS beyond the KJS paper's account; JSkel's coverage; JSCert's repository activity after 2014; whether the Wasm core specification states deterministic execution.
- **ESMeta's "48 merged fixes to ECMA-262"** is the count on its wiki on the fetch date: 5 open, 48 merged, 2 superseded.
- **The C# Lean 4 semantics proposal (#10314)** is a discussion text; whether the C# team responded was not checked. **Fruja's proofs** name no proof assistant in the fetched abstract and are treated as paper-level. **K-C++** was not confirmed (no artefact found). **Crane's unverified status** is the authors' own statement.
