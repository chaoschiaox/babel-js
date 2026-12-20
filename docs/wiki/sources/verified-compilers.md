---
title: Verified compilers beyond CompCert
type: source
summary: 26 table entries — 15 verified compilers and semantics projects, 6 system-level chains and 5 names that could not be confirmed; none takes JavaScript as source or C++/C# as target.
tags: [cpp, converters, aot, transpiler]
sources: [raw/formal-verification/verified-compilers.md]
updated: 2026-12-20
---

# Verified compilers beyond CompCert

Covers every effort the research could confirm, from a fetched source, to compile a language with a machine-checked correctness proof, and the systems whose correctness depends on one. CompCert itself is in a sibling raw document and appears here only where another project composes with it. The raw document has six sections.

The document uses three labels throughout: **verified** (machine-checked proof in a proof assistant), **validated** (a checker runs on each result) and **tested** (fuzzing or test suites only).

## What was found

The raw document's main table has 15 entries (condensed into 13 rows below), its system-level table has 6 chains, and a third table lists 5 names from the brief that no fetched source confirmed in round 1 (VeRA was later identified as PLDI 2020 SpiderMonkey range analysis in [JavaScript engines and JIT compilers](javascript-engines-and-jit-verification.md), and Anthropic's Rattle is covered in [Rattle compiler verification](rattle-compiler-verification.md)).

| Project | Source → target | Proof assistant | What is proved | Status (2026-12-20) |
|---|---|---|---|---|
| CakeML | An SML subset → machine code for 6 architectures | HOL4 | Backend from untyped AST to machine code through 12 intermediate languages (ICFP 2016); parser and type inferencer; the compiler is bootstrapped | Active; release v3757 |
| Candle | HOL Light on CakeML | HOL4 | The project's end-to-end soundness theorem for the whole prover down to machine code | Active |
| CertiRocq (formerly CertiCoq) | Gallina → Clight → assembly via CompCert | Rocq | Passes from Rocq program to C under the stated hypotheses (excluding CPS pass, assuming GC/pointer-test specs and unverified printing); composes with CompCert to assembly | End-to-end theorem merged 2026-12-01 |
| Dafny (verified subset) | An imperative Dafny subset → CakeML → machine code | HOL4 | Verification-condition generator and compiler for the subset (CPP 2026) | Paper; mechanised in the CakeML repository |
| Dafny (production toolchain) | Dafny → C#, Java, JavaScript, Go, Python | None | Nothing: "neither the compiler nor the verifier is proved correct" | Active |
| Bedrock2 | A C-like language → RISC-V machine code | Coq | Compiler correctness; an end-to-end theorem with a verified pipelined processor | Work in progress; "not ready yet" |
| seL4 | Specification → C → binary | Isabelle/HOL | Functional correctness, binary correctness, security properties, in supported configurations | Active |
| F* / Low* / KaRaMeL / HACL* | Low* → C | F* | Source-level proofs in F*; the F*-to-C compilation is "formalized on paper" only | HACL* in maintenance mode |
| Vellvm | LLVM IR semantics | Rocq | An interpreter proved a refinement of the spec; verified SSA-based passes | Vellvm 3.0 (2026-07-07) |
| K framework / KWasm | WebAssembly semantics in K | K is not a proof assistant | Executable semantics only; no machine-checked proof of the tooling is claimed | Active |
| Lean 4 | Lean 4 → targets not confirmed | None | The compiler is not verified; Lean4Lean verifies a kernel implementation, not the compiler | Active |
| Cogent | Cogent → C | Isabelle/HOL | Refinement proofs for two file systems; the chain ends at C | Depends on Isabelle-2019 |
| Rupicola, Fiat-Crypto, Vale, Jasmin | Gallina → Bedrock2; Coq specs → C; assembly-level cryptography | Coq (Rupicola, Fiat-Crypto); F* (Vale); Jasmin prover not confirmed on fetched README | Relational compilation; correct-by-construction synthesis; assembly proofs (Vale, via HACL* README); Jasmin verification details not confirmed | Research tools |

## What the survey concludes

- **No verified compiler in the survey has JavaScript as its source language or C++ or C# as its target.** The verified source languages are small and precisely delimited: an SML subset, Gallina, a Dafny subset, Cogent, bedrock2, Low*, assembly.
- **Every verified chain stops at a named trust boundary.** CertiRocq assumes its garbage collector and pointer test; seL4 assumes assembly, boot code, hardware and DMA; HACL* relies on a paper-only compilation proof and an unverified C compiler; Bedrock2 assumes its processor model.
- **Reusing a verified backend is the economical pattern.** CakeML hosts PureCake, Pancake, Kalas and the Dafny-subset compiler; CompCert is the second half of CertiRocq's assembly theorem; Bedrock2 underpins Rupicola and a Fiat-Crypto output mode.
- **"Verified compiler" covers three different things** that the document keeps apart: a machine-checked compiler proof (CakeML, CertiRocq, Bedrock2); a paper formalisation with source-level proofs (KaRaMeL, HACL*); and kernel-only verification (Lean4Lean).
- **Proof effort is measured in years to a decade** unless a verified backend is reused. CertiRocq started in 2014 and completed its first end-to-end proof in December 2026.
- **LLM-assisted proof work is visible in primary sources.** The CertiRocq blog reports agent-written passes and proofs, including three of eight new optimisation passes that were wrong as written and were caught by the prover. CakeML's December 2026 commits carry agent attribution lines.

## Related pages

- [JavaScript to C and C++](js-to-c-cpp.md) · [JavaScript to C#](js-to-csharp.md) — the converters this survey was asked about.
- [AOT compilers](../concepts/aot-compilers.md) · [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md)
- [JavaScript to C++ and C#: the conversion path](../analyses/js-to-cpp-csharp-path.md) · [Converter landscape](../analyses/converter-landscape.md)

## Sources

- [raw/formal-verification/verified-compilers.md](../../raw/formal-verification/verified-compilers.md) — §1 summary, §2 landscape tables, §3.1–3.12 per-project detail, §4 gaps, §6 unverified.

## Unverified

- Nothing was built or run; every statement comes from the 34 pages listed in §5 of the raw document.
- **CertiRocq's C back end: two raw documents disagree.** The verified-compilers document reports, from the project blog of 2026-12-04, that the proof "covers every pass of the compiler, from the Rocq program to the C code" and that the end-to-end theorem was merged on 2026-12-01. The [WebAssembly and machine-code document](wasm-and-machine-code.md) reports, from the project's pipeline wiki, that C code generation is still marked "Proof underway". The wiki page's date was not captured. Both are recorded; neither is preferred.
- **Not confirmed in round 1**: Cobalt, K-LLVM, K-C, KJS, KCC, Ironclad Apps, VAMOS, and the CompCert-based mCertiKOS chain (VeRA was subsequently confirmed as PLDI 2020 Firefox JIT range-analysis verification rather than register allocation).
- **Project claims**: HACL*'s deployment list (Firefox NSS, Linux kernel, mbedTLS, Tezos, ElectionGuard, WireGuard); KWasm's "mature and production-ready"; seL4's "no functional correctness defects since 2009"; CertiRocq's performance table and its account of LLM-assisted proofs.
- **Not established**: CakeML's performance against OCaml or GHC and its person-year cost; seL4's person-year cost and the mechanism behind its binary-correctness proof; which parts of Jasmin's compiler are verified; the verification status of CertiRocq's WebAssembly backend; whether CakeML's proof covers its garbage collector in detail.
