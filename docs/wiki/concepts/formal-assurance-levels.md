---
title: Formal assurance levels
type: concept
summary: Verified, validated, certifying and tested are four different claims about a translator — what is established, when, and what stays trusted; the eighteen formal-verification documents use the words consistently, and every third-party JavaScript converter in the wiki reaches only tested.
tags: [converters, transpiler, aot, cpp, csharp, conformance]
sources: [raw/formal-verification/source-to-source-verification.md, raw/formal-verification/translation-validation.md, raw/formal-verification/verified-compilers.md, raw/formal-verification/javascript-formal-semantics.md, raw/formal-verification/latest-verified-compilers-2026.md, raw/formal-verification/translation-validation-deep.md, raw/formal-verification/llm-assisted-translation-and-verification.md, raw/formal-verification/javascript-engines-and-jit-verification.md, raw/formal-verification/verified-runtimes-and-gc.md, raw/formal-verification/verified-source-to-source-latest.md, raw/formal-verification/cpp-csharp-java-formal-semantics.md, raw/formal-verification/compcert-family-deep-dive.md, raw/formal-verification/rattle-deep-investigation.md]
updated: 2026-12-20
---

# Formal assurance levels

The formal-verification documents label every claim about a translator with one of four grades. The words are easy to blur, and the raw documents keep finding them blurred: "verified" applied to a checker that is not itself verified, "validation" used for tools that prove nothing. This page defines the grades as the documents use them, and says where the JavaScript world sits.

## The four grades

| Grade | What is established | When | What stays trusted | Canonical work | How it fails |
|---|---|---|---|---|---|
| Verified | A machine-checked proof, in a proof assistant, that the translator's output behaves as the source's formal semantics prescribes | Once, for all inputs | The proof-assistant kernel, the formal semantics of source and target, the extraction mechanism, the parts left unverified | CompCert; CakeML; CertiRocq | Covers only the language subset modelled; a translator that always reports an error is trivially correct |
| Validated | A checker runs on each (source, target) pair and accepts or rejects | On every translation | The checker, its models of both languages, and the solver. If the checker is itself proved, only its proof and the semantic encoding remain | Necula (2000); Alive2; TurboTV; CompCert's register allocation and parser | Equivalence is undecidable, so it rejects or answers "unknown"; an unverified checker can be wrong; a bounded checker misses bugs |
| Certifying | The translator emits a certificate with the output, and a consumer checks it | On every output | The certificate checker and the stated property | Proof-carrying code (Necula 1997); Necula and Lee (1998); typed assembly language | Certifies a safety property (type safety, memory safety), not equivalence with the source |
| Tested | Test suites, conformance corpora, fuzzing and differential testing | On chosen inputs | Nothing formal | Csmith; Equivalence Modulo Inputs; test262 | Finds bugs; proves nothing about untested inputs |

"Validated" has two strengths. A **verified validator** (Tristan and Leroy, POPL 2008) comes with a proof that acceptance implies correctness, which gives the same guarantee as a verified translator while leaving the translator an untrusted black box. An **unverified validator** (Necula's, LLVM-MD, Alive2) gives only what its own code and solver give. The translation-validation document states the rule plainly: validation is a per-run guarantee only if the checker is verified.

## Where the words get stretched

- **"Verified compiler" covers three things.** The verified-compilers document keeps them apart: a machine-checked compiler proof (CakeML, CertiRocq, Bedrock2, the Dafny-subset compiler); a paper formalisation with source-level proofs (KaRaMeL, and the HACL* claim built on it); and kernel-only verification (Lean4Lean verifies a kernel implementation, not the Lean 4 compiler).
- **"Verified" applied to a validator describes its purpose, not its implementation.** Alive2 verifies translations; Alive2 itself is about 23,000 lines of C++ that trust Z3 and LLVM's IR parser.
- **An executable semantics is not a proof.** KJS, JSkel, ESMeta and KWasm are executable formal specifications. The JavaScript semantics document labels them "formal executable specification (not a proof assistant)".
- **Certification is not equivalence.** The source-to-source document's conclusion is that the certifying line guarantees type safety and memory safety, not that the output computes the same function.
- **"Validated" in the LLM-translation literature usually means tested.** The 2026 survey found almost every "validated" LLM code translator is tested-grade; an audit that re-tested 11 of 34 surveyed LLM translators found all 11 defective (160 defects; 86 defective translations were accepted by the translators' own checks).
- **A verified proof can be a safety proof only.** SafeJIT is verified in Lean 4, yet its theorem is `NotStuck` — the binary never crashes — not that the engine implements ECMAScript.
- **A port can weaken its own theorem.** The CompCert4Lean port's audit caught 1,091 statements that had been reduced to `True` before translation; the artefact is a Lean port of CompCert's proofs, not a change to CompCert.

## What the 2026 deep dives add

The eight deep-dive documents (ingested 2026-12-20 alongside the original six) keep the same four grades and add worked examples of each:

- **Verified, and stronger than safety.** CertiRocq's end-to-end theorem `CertiRocq_C_correct` merged 2026-12-01; CertiGC's `garbage_collect_isomorphism` (Rocq/VST, 2026); CakeML's and OCaml's verified collectors; the verified Dafny-subset → CakeML compiler (CPP 2026); SafeJIT's `BinarySafe`/`NotStuck` for a JavaScript-subset engine with a speculating JIT (Lean 4, 2026).
- **Validated, mostly by unverified SMT checkers.** Alive2, TurboTV (V8 TurboFan), Optimuzz, arm-tv, mlir-tv, VeriISLE and Faultless are SMT-based validators whose solvers and encodings are trusted. The exceptions that move the final check into a proof assistant or deductive verifier are Trivet (Lean), R2C2 (Rocq), DeCompCert's validators (Rocq), Rattle's `check_alloc`/`RattleChecker` (AnTT), and the Zero-Trust Formal Methods line (Isabelle/HOL and Verus).
- **Certifying.** Proof-Carrying-BPF; Whisk; certificates checked by an unverified validator.
- **Tested.** The production JavaScript engines' optimising tiers, the LLM code translators labelled "validated", and the C/C++-to-Rust tools (Scylla, Cpp2Rust) remain tested.

## How the documents label the JavaScript world

| Subject | Grade | Evidence |
|---|---|---|
| Every JavaScript converter in the wiki's corpus | Tested | Test262 figures (project claims), own test suites, differential testing against Node, V8 or QuickJS, or fuzzing |
| TurboTV (V8's TurboFan JIT) | Validated; checker not verified | SMT-based; checks loop-free, intra-procedural optimisations; found a miscompilation in LLVM's Wasm backend |
| SafeJIT (2026) | Verified (Lean 4); safety only | `NotStuck` for RISC-V and x86-64 binaries of a JavaScript-subset engine with a speculating baseline JIT, on Sail models; not ECMAScript conformance; no closures, exceptions, `eval`, regexps, typed arrays or concurrency |
| VeRA (Firefox range analysis), Icarus (SpiderMonkey CacheIR stubs) | Validated; checkers not verified | SMT-based per-component checks (Z3; Boogie); VeRA 137/159 conditions, integrated into Firefox 72.0a1; Icarus reports linking generated C++ into Firefox's JIT (upstream merge not confirmed) |
| Other engine tiers and engines | No evidence found | No formal specification, mechanised IR semantics or validator was found for V8's Turboshaft, Maglev or Torque, SpiderMonkey's IonMonkey/Warp, JavaScriptCore's DFG/B3/FTL, Hermes / Static Hermes, QuickJS, Moddable XS, Porffor, Boa, Jint or GraalJS |
| CertiGC, CakeML's GC, the OCaml GC | Verified | Rocq/VST over CompCert C; HOL4; F*/Low* → C |
| R2C2 (C-to-Rust, 2026) | Validated — Rocq kernel | Per-translation refinement proof over a Vellvm variant; 486/519 proved, 3 incorrect found; AI-proposed proofs, untrusted |
| Trivet (LLVM IR, Lean) | Validated — Lean checker | LLM-in-the-loop; 147/148 |
| LLM translators described as "validated" | Tested in practice | Re-Testing audit: 11 of 11 re-tested translators defective |
| JSCert / JSRef | Verified (interpreter against the specification) | Coq proof for ES5; tested on Test262 |
| KJS, S5, λJS, JSkel, ESMeta | Tested; executable specification | KJS passed 2,782 of 2,782 core Test262 tests |
| RegExp (§22.2) and memory-model (clause 29) mechanisations | Verified | Clause-level Coq proofs; a 2026 Rocq mechanisation of JavaScript regular expressions (POPL 2026 distinguished paper, PACMPL) |

## The ladder a converter would climb

The translation-validation document proposes four rungs, as its own reasoning:

1. Differential testing of the generated code against a JavaScript engine, including mutation of the source where observable outputs agree.
2. A validated checker for simple, locally checkable conditions.
3. A verified validator per translation rule.
4. A verified compiler for a small core.

The JavaScript semantics document adds a realistic goal before any of them: a specification-derived executable model, as ESMeta is, to serve as the oracle for differential testing. That yields tested assurance, not a proof.

The 2026 deep dives add evidence for the upper rungs of this four-rung ladder: R2C2 (per-translation refinement proofs in Rocq over a shared IR, with AI-proposed proofs at 23.3 minutes and US$2.91 per translation) for rung 3, and the verified Dafny-subset → CakeML compiler (CPP 2026) as an existence proof of rung 4 for a small subset of a real language (numbered steps 4 and 5 in [Formal verification for a JavaScript-to-C++/C# converter](../analyses/formal-verification-for-js-converters.md), which inserts the ESMeta executable-oracle step as step 2). Neither handles a full language at source level.

Two cost anchors from the sources: Necula reports an unverified validator for GCC at "about the effort typically required to implement one compiler pass" and a fourfold compile-time slowdown; CompCert reports 42,000 lines of Coq and about three person-years in 2009 for a verified compiler. [Verified compilers beyond CompCert](../sources/verified-compilers.md) adds that end-to-end effort runs from years to a decade unless a verified back end is reused. The 2026 figures: SafeJIT is about 502,000 lines of Lean for 6,808 lines of C (about 74:1; 63:1 excluding generated code), built in about four weeks by AI agents guided by one researcher; CertiGC is 30,211 lines of Rocq for 272 lines of stripped C; CompCert4Lean discharged 4,908 obligations in six weeks; R2C2 runs at 23.3 minutes and US$2.91 per validation.

## Related pages

- [Mechanised semantics](mechanised-semantics.md) · [Verified program transformations](verified-transformations.md) · [The trusted computing base of a verified compiler](compiler-trust-base.md)
- [Translation validation and certifying compilation](../sources/translation-validation.md) · [Verified source-to-source transformation](../sources/source-to-source-verification.md) · [Verified compilers beyond CompCert](../sources/verified-compilers.md) · [JavaScript formal semantics](../sources/javascript-formal-semantics.md)
- 2026 deep dives: [Verified compilation and mechanised semantics, 2025–2026](../sources/latest-verified-compilers-2026.md) · [Translation validation, 2024–2026: a deep dive](../sources/translation-validation-deep.md) · [LLM-assisted translation, validation and proof writing](../sources/llm-assisted-translation-and-verification.md) · [JavaScript engines and JIT compilers, 2024–2026](../sources/javascript-engines-and-jit-verification.md) · [Verified runtimes and garbage collection](../sources/verified-runtimes-and-gc.md) · [Verified source-to-source translation, 2024–2026](../sources/verified-source-to-source-latest.md) · [Mechanised semantics for C++, C#, Java and the JVM/CLR](../sources/cpp-csharp-java-formal-semantics.md) · [The CompCert family and derivatives](../sources/compcert-family-deep-dive.md)
- [Test262 and conformance claims](test262-and-conformance-claims.md) · [Why JavaScript-to-X is hard](why-js-to-x-is-hard.md)
- [Formal verification for a JavaScript-to-C++/C# converter](../analyses/formal-verification-for-js-converters.md)

## Sources

- [raw/formal-verification/source-to-source-verification.md §2.1, §3.1, §4](../../raw/formal-verification/source-to-source-verification.md) — the four grades, their canonical references and trust bases.
- [raw/formal-verification/translation-validation.md §2.1, §3.1, §3.10, §4.2, §4.3](../../raw/formal-verification/translation-validation.md) — the techniques table, verified validators, cost figures and the ladder.
- [raw/formal-verification/verified-compilers.md §3.12, §4.3](../../raw/formal-verification/verified-compilers.md) — the three senses of "verified compiler" and proof-engineering economics.
- [raw/formal-verification/javascript-formal-semantics.md §1, §4.4, §4.5, §4.6](../../raw/formal-verification/javascript-formal-semantics.md) — labels for the JavaScript projects and the answer for converters.
- [raw/formal-verification/latest-verified-compilers-2026.md §1–§4](../../raw/formal-verification/latest-verified-compilers-2026.md) — CertiRocq, CakeML v3757, SafeJIT, Talos, CertiGC, CompCert4Lean, VessaCC and the 2025–2026 landscape.
- [raw/formal-verification/translation-validation-deep.md §1–§4](../../raw/formal-verification/translation-validation-deep.md) — Alive2, arm-tv, TurboTV, Optimuzz, mlir-tv, Faultless, Trivet, R2C2, DeCompCert, Zero-Trust Formal Methods.
- [raw/formal-verification/llm-assisted-translation-and-verification.md §1–§4](../../raw/formal-verification/llm-assisted-translation-and-verification.md) — the three levels of trust in LLM-generated translations, the Re-Testing audit and LLM-assisted proofs.
- [raw/formal-verification/javascript-engines-and-jit-verification.md §1, §4](../../raw/formal-verification/javascript-engines-and-jit-verification.md) — SafeJIT, VeRA, Icarus, TurboTV, CoreJIT.
- [raw/formal-verification/verified-runtimes-and-gc.md §1, §4](../../raw/formal-verification/verified-runtimes-and-gc.md) — CertiGC, CakeML GC, OCaml GC, StarMalloc.
- [raw/formal-verification/verified-source-to-source-latest.md §1, §3.8, §4](../../raw/formal-verification/verified-source-to-source-latest.md) — R2C2, the verified Dafny subset, verified parsers and lexers.
- [raw/formal-verification/cpp-csharp-java-formal-semantics.md §1, §4](../../raw/formal-verification/cpp-csharp-java-formal-semantics.md) — what is mechanised for C++, C#, Java and the JVM/CLR.
- [raw/formal-verification/compcert-family-deep-dive.md §1–§4](../../raw/formal-verification/compcert-family-deep-dive.md) — mainline CompCert 3.18, its derivatives and the 2026 Lean ports.
- [raw/formal-verification/rattle-deep-investigation.md §1, §5](../../raw/formal-verification/rattle-deep-investigation.md) — Rattle's verified MIR-to-x86 backend and `RattleChecker` / `check_alloc` validators.

## Unverified

- Nothing was built or run. Every bug count and cost figure is a source's own report.
- **"None found" is a search result, not a proof of absence.** The source-to-source and JavaScript-semantics documents ran against a rate-limited or degraded search backend, as did the 2026 deep dives.
- **The paper that coined "translation validation" was found by one document and not the other.** The source-to-source document could not find Pnueli, Siegel and Singerman (1998) in any fetched result. The translation-validation document read its Springer abstract, which states the idea directly.
- **Not confirmed**: whether JaVerT's soundness proofs or the Refined TypeScript type-safety proof are machine-checked; "JCert" (certifying compilation for JavaScript); whether Icarus's reported Firefox JIT integration was merged upstream. (TurboTV's authors and boundedness are confirmed in `javascript-engines-and-jit-verification.md`: Kwon et al., ICSE 2024, bounded loop-free reductions.)
- **Deep-dive labels are the raw documents' own**: SafeJIT's cost and agent-work figures and R2C2's cost figures are the authors' reports; several works (Icarus, Trivet's proof-time savings, the CAV 2024 eBPF proof) were read from abstracts only.
