---
title: JavaScript formal semantics
type: source
summary: 14 entries — mechanised JavaScript semantics exist only for ES5/ES5.1 (JSCert, KJS); the current specification has an executable model (ESMeta) and two Coq proofs at clause level; no JavaScript converter claims any formal verification.
tags: [javascript, conformance, converters, engine, transpiler]
sources: [raw/formal-verification/javascript-formal-semantics.md]
updated: 2026-12-20
---

# JavaScript formal semantics

Covers mechanised semantics of ECMAScript, JavaScript verification tools, formal methods inside JavaScript engines, and whether any JavaScript converter claims formal verification. The raw document has six sections.

The document uses three labels: **verified** (machine-checked proof in a proof assistant), **validated** (a checker runs on each result) and **tested** (fuzzing or test suites only).

## What was found

The landscape table has 14 entries.

| Entry | What it is | Coverage | Label |
|---|---|---|---|
| JSCert / JSRef | Coq formalisation of ES5 with an OCaml interpreter extracted from Coq and proved correct against it (POPL 2014) | ES5 | Verified (interpreter vs specification); tested on Test262 |
| KJS | Executable K-framework semantics of ES5.1 (PLDI 2015) | ES5.1 core, partial standard library | Tested (2,782 of 2,782 core Test262 tests) |
| S5, λJS | Reduced core semantics with interpreters | ES5, ES3 | Tested |
| JSkel | Executable formalisation in Skel, close to the specification (2021) | Not stated | Executable formalisation |
| JSExplain | Bibliographic record only (WWW 2018) | — | — |
| ESMeta | Extracts an executable model from the ECMA-262 source text; generates an interpreter, debugger and test synthesiser | Current ECMA-262 (ES2026) | Tested; used in ECMA-262 and Test262 CI |
| Watt et al. memory model | Coq mechanisation of the SharedArrayBuffer relaxed memory model (PLDI 2020) | Clause 29 only | Verified |
| De Santo et al. RegExp | Coq mechanisation of the regular-expression matching algorithm (ICFP 2024) | §22.2 | Verified (termination, safety); tested |
| JaVerT, JaVerT 2.0, Gillian-JS | Separation-logic verification of annotated JavaScript programs | ES5 | Validated (semi-automatic) |
| Refined TypeScript | Refinement type system for TypeScript with a paper type-safety proof (PLDI 2016) | TypeScript subset | Paper proof |
| TurboTV | SMT-based translation validation for V8's TurboFan JIT (ICSE 2024) | TurboFan IR, loop-free functions | Validated (checker not verified) |
| ML5 → JavaScript | "Verified Compilation of ML5 to JavaScript": bibliographic record only | — | — |
| Nested Refinement Types for JavaScript | Metadata only (2013) | — | — |

## The gap to the current specification

- **Full-language mechanised semantics stop at ES5 (2014) and ES5.1 (2015).** Searches for mechanisations of ES2015+ features (classes, modules, generators, async, Proxy, private fields) in Coq, Isabelle, Lean, HOL4, Dafny and Sail found none.
- **The only specification-wide artefact for today's ECMA-262 is ESMeta**, which extracts an executable model from the specification's own source text. It is not a proof-assistant development. Its wiki lists 48 merged fixes to ECMA-262 and bugs found in engines and in the Babel, SWC and Terser transpilers.
- **Two pieces of the modern specification have Coq proofs**: the memory model (clause 29) and regular-expression matching (§22.2). Both are clause-level, not whole-language.
- **Test262 is the common oracle and never a proof.** The suite's README says "over 50,000 individual test files" as of May 2025 and that TC39 "does not consider coverage to be complete". KJS used its semantics to measure the suite and found 17 semantic rules the ES5.1 core tests did not cover.

## The answer for converters

**No JavaScript-to-C/C++/C# converter, and no JavaScript-to-other-language converter in the wiki's corpus, was found with any claim of formal verification, mechanised semantics, translation validation, SMT-based equivalence checking or proof-carrying output.** The converter documents record at most Test262 results, differential testing against Node, V8 or QuickJS, or fuzzing.

The raw document's mapping of the wiki's [hard-semantics list](../concepts/why-js-to-x-is-hard.md) against what is mechanised:

| Hard item | Mechanised treatment found |
|---|---|
| Numbers, strings, objects and prototypes, closures, exceptions | ES5/ES5.1 core semantics only (JSCert, KJS, S5) |
| Regular expressions | Coq mechanisation of §22.2 |
| SharedArrayBuffer memory model | Coq mechanisation of clause 29 |
| BigInt, Proxy/Reflect, `let`/`const` temporal dead zone, arrow functions | None |
| Garbage collection, async and the event loop, modules, `Intl` and `Temporal` | None |
| `eval` and dynamic code | ES5 only, with an assumed parser; no verified JavaScript parser found |

The closest formal-methods work on a JavaScript compiler pipeline is TurboTV, and it validates V8 TurboFan IR-to-IR reductions, not a source-to-source or source-to-target translation.

## Lessons for a JavaScript-to-C++/C# converter

This is §4.6 of the raw document and is the researcher's own reasoning, marked `[inference]` there.

- **A CompCert-style proof needs three things, none of which exists for modern JavaScript**: a formal semantics of the accepted source subset, a formal semantics of the target, and a machine-checked proof that the translation preserves behaviour.
- **Two weaker routes look viable.** Define a small typed subset and prove its translation correct; or validate each translation with an SMT checker, as TurboTV does for TurboFan IR. The second would be a research prototype, not an add-on.
- **Reusable verified pieces exist only at clause level**: the RegExp mechanisation and the memory-model development.
- **ESMeta suggests a realistic intermediate goal**: a specification-derived executable model as an oracle for differential testing. That yields tested assurance, not a proof.
- **Cost.** KJS took "only four months by a first year PhD student"; JSCert, on the KJS authors' account, "involved 8 people, including domain experts of JavaScript and of Coq, for a year".

## Related pages

- [Verified source-to-source transformation](source-to-source-verification.md) · [Verified compilers beyond CompCert](verified-compilers.md)
- [ECMAScript specification](ecmascript-spec.md) · [JavaScript to C and C++](js-to-c-cpp.md) · [JavaScript to C#](js-to-csharp.md)
- [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md) · [AOT compilers](../concepts/aot-compilers.md)
- [JavaScript to C++ and C#: the conversion path](../analyses/js-to-cpp-csharp-path.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)

## Sources

- [raw/formal-verification/javascript-formal-semantics.md](../../raw/formal-verification/javascript-formal-semantics.md) — §1 summary, §2 landscape table, §3.1–3.15 per-project detail, §4 gaps and the answer for converters, §6 unverified.

## Unverified

- Nothing was built or run. Twenty-eight pages were fetched; several searches ran against a rate-limited Google provider, with Crossref, OpenAlex and HAL used instead.
- **"None found" is a search result, not a proof of absence.** No formal specification, mechanised IR semantics or proof was found for SpiderMonkey, JavaScriptCore B3/DFG, Hermes or Static Hermes, QuickJS, Moddable XS, Porffor, Boa, Jint or GraalJS. Hermes bytecode verification, V8 Torque's type system and WebAssembly validator verification inside engines were not separately searched.
- **Not confirmed**: JSCert's repository activity after 2014 and the specific specification bugs it found (the paper PDF was unreachable); KJS maintenance after 2015; S5 and λJS beyond the KJS paper's account; JSExplain's content; JSkel's coverage; whether JaVerT's soundness proofs or Refined TypeScript's type-safety proof are machine-checked; JCert ("certifying compilation for JavaScript"); verified compilation to JavaScript from F*, Coq, Lean, Isabelle, Dafny or CertiCoq; the exact size of Test262 on 2026-12-20.
- **The JSCert author list** in the Crossref record differs from the one given in the research brief; the record is the evidence.
