---
title: Verified source-to-source transformation
type: source
summary: 51 table entries across the assurance spectrum — certifying, verified, validated and tested translation — plus the nine things a JavaScript-to-C++/C# converter would need; every JavaScript converter surveyed is tested only.
tags: [converters, transpiler, aot, cpp, csharp, conformance]
sources: [raw/formal-verification/source-to-source-verification.md]
updated: 2026-12-20
---

# Verified source-to-source transformation

Covers source-to-source translation and program transformation that is trustworthy in a formal sense: what the grades of assurance are, which transformations have machine-checked proofs, what language-migration tools actually offer, and what evidence the JavaScript converters give. The raw document has six sections.

The document uses four labels: **verified** (machine-checked proof in a proof assistant), **validated** (a checker runs on each result), **certifying** (the translator emits a machine-checkable witness) and **tested** (test suites, test262, fuzzing or differential testing only).

## The four grades

| Grade | Canonical work | What it establishes | What stays trusted |
|---|---|---|---|
| Certifying | Necula and Lee, "The design and implementation of a certifying compiler" (PLDI 1998); proof-carrying code; typed assembly language | Type safety and memory safety of the output | The certifier and the safety policy. It certifies a property, not equivalence |
| Validated | Necula, "Translation validation for an optimizing compiler" (PLDI 2000); Alive2 (PLDI 2021) | Semantic preservation of each translation | The validator, the semantic model and the solver. Alive2 is bounded, so it can miss bugs |
| Verified | CakeML, CompCert, CertiGC, the Isabelle/HOL SSA-construction proof | The transformation's correctness theorem | The proof assistant, the formal semantics and whatever the theorem leaves out |
| Tested | Csmith and differential testing; test262 | That the output passes the tests | Everything. It finds bugs and proves nothing |

## What was found

- **No verified or validated general-purpose source-to-source translator between two full real programming languages was found** (a verified compiler for an imperative Dafny subset to CakeML was found in the [2024–2026 deep dive](verified-source-to-source-latest.md)). Every other machine-checked "source-to-source" transformation is either a pass inside a verified compiler on an intermediate language with formal semantics, or a proof about individual refactorings on a small model of a language.
- **Verified transformations are best established inside compilers.** The raw document's table lists 14: CakeML's closure conversion, pattern-match compilation, instruction selection and garbage collector; SSA construction (Isabelle/HOL, now used in CompCertSSA); CompCert's validated register allocation; a verified alias analysis; verified loop-invariant code motion; CertiGC; and others.
- **Refactoring verification is small-scale.** Sultana and Thompson's Isabelle/HOL proofs cover individual Haskell refactorings; Garrido and Meseguer's Maude semantics covers three Java refactorings. None covers JavaScript or TypeScript.
- **Language migration is not formally assured.** The C-to-Rust tools (C2Rust, Laertes, Corrode, ownership-guided translation) use testing and static ownership analysis. The document found no formal validation of their output.
- **Proof-assistant translations are trusted bridges with a checked destination.** Aeneas (Rust to a proof assistant) and Sail (ISA specifications to Coq, Isabelle and HOL4) are not validated; the target kernel checks the result. CakeML's HOL4 translator is the exception: it produces a proof that its output behaves like the input.
- **At the syntax level, one validated parser and one verified parser were found.** CompCert's C parser is validated; CakeML's is verified. No verified or validated JavaScript parser was found.
- **Every JavaScript converter surveyed is tested only.** The evidence is test262 figures (project claims), own test suites, type checking, or a differential-testing policy. The searches found no formal-verification or translation-validation claim by any of the converters, or by Babel, SWC, TypeScript's emitter, Emscripten, Cheerp, c2rust or J2K.
- **The only JavaScript translation-validation work found is TurboTV** (2024), a validator for V8's JIT compiler. It does not apply to source conversion.

## What it would take to verify a JavaScript → C++/C# converter

This is §3.8 of the raw document and is the researcher's own reasoning, marked `[inference]` there, anchored in the fetched sources. It is the basis of the wiki's [decision guide](../analyses/choosing-a-js-converter.md) on assurance.

- **The gap is semantics, not proof technique.** Every verified transformation relies on a formal semantics of a language designed to be formalised. No mechanised semantics of full ECMAScript, C++ or C# was found.
- **By route.** Source-to-source to C/C++ could use a typed subset, verified core passes and validation of the emission step; a full-language AOT compiler that emits C accepted by CompCert would put everything after emission on CompCert's verified back end. Source-to-source to C# and AOT to .NET IL have no precedent, because no mechanised C# or IL semantics was found. Embedding an engine avoids the translation problem altogether.
- **By the nine items of the C/C++ document's §4.3.** A verified garbage collector (CertiGC, CakeML's) could be reused; `eval` is cheapest refused; the value model, exceptions across the boundary, the event loop, interop and source maps have no precedent.
- **Cost.** No person-year figure was confirmed from a fetched source. The document's own estimate is that a validated checker for one lowering stage over a formally defined fragment is a paper-scale project, and a verified end-to-end converter for a JavaScript subset comparable to CakeML's scope is a multi-person, multi-year programme. It gives no estimate for full ECMAScript, C++ or C#.

## Related pages

- [Verified compilers beyond CompCert](verified-compilers.md) — the whole-compiler view of the same question.
- [JavaScript to C and C++](js-to-c-cpp.md) · [JavaScript to C#](js-to-csharp.md) · [JavaScript to WebAssembly](js-to-wasm.md)
- [JavaScript to C++ and C#: the conversion path](../analyses/js-to-cpp-csharp-path.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)
- [AOT compilers](../concepts/aot-compilers.md) · [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md)

## Sources

- [raw/formal-verification/source-to-source-verification.md](../../raw/formal-verification/source-to-source-verification.md) — §1 summary, §2 landscape tables, §3.1–3.8 per-topic detail, §4 gaps, §6 unverified.

## Unverified

- Nothing was built or run. Seven pages were fetched directly; the rest of §5 is bibliographic records and abstract snippets returned by search, which were not fetched in full.
- **The negative results are weak.** The search backend was degraded during this research (Google rate-limited on many calls; several scholarly providers gated or timed out). "No formal claim found" for the converters and mainstream tools is a search result, not a proof of absence, and those repositories were not inspected.
- **Not confirmed in round 1**: the 1998 paper usually credited with coining "translation validation" (confirmed in [Translation validation](translation-validation.md)); Polakow and Yi; Lean 4's verified front end; coq-of-rust, Creusot, Ducker, Crown, CRUST; C-to-Ada, Java-to-Kotlin, Python 2-to-3 and JavaScript-to-TypeScript migration with assurance. (VeRA was confirmed in [JavaScript engines and JIT compilers](javascript-engines-and-jit-verification.md) as PLDI 2020 SpiderMonkey range analysis; verified lexers/parsers in 2024–2026 are covered in [Verified source-to-source translation, 2024–2026](verified-source-to-source-latest.md).)
- **Details resolved by later deep dives**: TurboTV's authors and boundedness (Kwon et al., ICSE 2024, bounded loop-free reductions) and CompCert's Coq-proved `MenhirLib` LR(1) parser validator are confirmed in the 2026 deep dives; whether Sail's generator is verified and person-year figures for several cited works remain unconfirmed.
