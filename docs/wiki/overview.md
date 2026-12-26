---
title: Overview
type: meta
summary: What the research covers, the six findings that hold across all of it, and where to start reading.
tags: [spec, javascript, cpp, csharp, converters]
sources: [raw/README.md, raw/comparison.md, raw/converters/js-to-c-cpp.md, raw/converters/js-to-csharp.md, raw/converters/js-to-java.md, raw/converters/js-to-python-ruby.md, raw/converters/js-to-go-rust.md, raw/converters/js-to-php-lua.md, raw/converters/js-to-wasm.md, raw/formal-verification/compcert.md, raw/formal-verification/verified-compilers.md, raw/formal-verification/source-to-source-verification.md, raw/formal-verification/translation-validation.md, raw/formal-verification/javascript-formal-semantics.md, raw/formal-verification/wasm-and-machine-code.md, raw/formal-verification/latest-verified-compilers-2026.md, raw/formal-verification/llm-assisted-translation-and-verification.md, raw/formal-verification/cpp-csharp-java-formal-semantics.md, raw/formal-verification/javascript-engines-and-jit-verification.md, raw/formal-verification/verified-runtimes-and-gc.md, raw/formal-verification/verified-source-to-source-latest.md, raw/formal-verification/compcert-family-deep-dive.md, raw/formal-verification/translation-validation-deep.md, raw/formal-verification/rattle-deep-investigation.md, raw/formal-verification/rattle-technical-deep-dive.md, raw/formal-verification/rattle-key-learnings.md, raw/formal-verification/rattle-babel-js-common-research.md, raw/lifetime-management/javascript-lifetime-management.md]
updated: 2026-12-26
---

# Overview

A research snapshot of **20 December 2026** in three parts: the structure of the JavaScript, C++ and C# language specifications, the state of JavaScript-to-other-language converters, and formal verification of compilers and transformations. Thirty files in `docs/raw/` (`raw/README.md` plus twenty-nine research documents: eleven on specifications and converters, six first-pass formal-verification surveys, eight 2026 deep dives, and four Rattle + `babel` investigations) form the evidence base; this wiki reorganises them into cross-linked pages, while [`docs/verification-plan/`](../verification-plan/README.md) documents `babel-js`'s own verified compiler architecture and proofs.

**Update (2026-12-26).** A fourth body of research was added after the snapshot: six documents under `raw/lifetime-management/` on how long JavaScript objects live and what a compiler may do about it, gathered on 25 and 26 December 2026. They are summarised on [JavaScript lifetime management for compilers](sources/javascript-lifetime-management.md) and turned into a decision guide on [Lifetime strategy for a JavaScript compiler](analyses/lifetime-strategy-for-a-js-compiler.md). They refine finding 4 below: garbage collection is something engines do, not something ECMA-262 requires, and a program can observe it only through `WeakRef` and `FinalizationRegistry`.

## The six findings that hold across everything

1. **The three specifications are at very different stages of currency.** ECMAScript's published spec is the current language. C++'s published standard is C++23, and C++26 is not ratified. C#'s published standard is eight versions behind the shipped language. See [Spec currency](analyses/spec-currency.md).

2. **Only ECMAScript has a public conformance suite.** Test262 is why every converter document can quote a pass rate, and why those rates are comparable in a way that no C++ or C# implementation claim is. See [Test262 and conformance claims](concepts/test262-and-conformance-claims.md).

3. **No maintained tool translates modern JavaScript into idiomatic source in any surveyed language.** The production answer everywhere is to embed an engine; the alternative is an AOT compiler that ships its own JavaScript runtime. See [Converter landscape](analyses/converter-landscape.md).

4. **The reason is the same in every target: JavaScript's semantics are defined by a runtime.** Prototypes, property descriptors, doubles with `-0` and `NaN`, UTF-16 strings, closures over mutable bindings, the job queue, cycle-collecting garbage collection, and regular expressions that are not the host language's. See [Why JavaScript-to-X is hard](concepts/why-js-to-x-is-hard.md).

5. **The C++ standard cites the ECMAScript specification.** ISO/IEC 14882 lists ECMA-262, 3rd edition (1999) as a normative reference. See [Specification bodies](entities/specification-bodies.md).

6. **No JavaScript converter has a formal guarantee, and none could have one today.** Every converter surveyed is tested only. Verified compilers exist for small languages — an SML subset, C, Gallina — none takes JavaScript as source or C++ or C# as target, mechanised JavaScript semantics stop at ES5, and C++ and C# have none. The 2026 deep dives searched again and found the same: the closest new results are a Lean-verified memory-safety proof for a JavaScript-subset engine and its JIT (SafeJIT), a verified multi-generation garbage collector (CertiGC), a per-translation Rocq proof for C-to-Rust translations (R2C2) and a verified Dafny-subset-to-CakeML compiler — none of them a JavaScript converter. See [Formal assurance levels](concepts/formal-assurance-levels.md) and [Formal verification for a JavaScript-to-C++/C# converter](analyses/formal-verification-for-js-converters.md).

## Where to start

| If you want… | Read |
|---|---|
| How the three specs differ | [Spec comparison](analyses/spec-comparison.md) |
| Which edition is current, and what is pending | [Spec currency](analyses/spec-currency.md) |
| How a JavaScript converter should be chosen | [Choosing a JavaScript converter](analyses/choosing-a-js-converter.md) |
| How JavaScript becomes C++, C# or .NET output, stage by stage | [JavaScript to C++ and C#: the conversion path](analyses/js-to-cpp-csharp-path.md) |
| What formal verification would mean for a JavaScript converter | [Formal verification for a JavaScript-to-C++/C# converter](analyses/formal-verification-for-js-converters.md) |
| What verified, validated, certifying and tested mean | [Formal assurance levels](concepts/formal-assurance-levels.md) |
| What the 2026 deep dives found on verified compilers, semantics and proofs | [Verified compilation and mechanised semantics, 2025–2026](sources/latest-verified-compilers-2026.md) |
| JavaScript engines, JITs, runtimes and garbage collectors | [JavaScript engines and JIT compilers](sources/javascript-engines-and-jit-verification.md) · [Verified runtimes and garbage collection](sources/verified-runtimes-and-gc.md) |
| How long JavaScript objects live, and which memory strategy each compile target invites | [Lifetime strategy for a JavaScript compiler](analyses/lifetime-strategy-for-a-js-compiler.md) · [JavaScript lifetime management for compilers](sources/javascript-lifetime-management.md) |
| The CompCert family and Rattle in detail | [The CompCert family and derivatives](sources/compcert-family-deep-dive.md) · [Rattle compiler, AnTT, and x86-model](sources/rattle-compiler-verification.md) |
| One target language | The source page for that language under [Source pages](index.md#source-pages) |
| A specific project | The raw document's landscape table; [Converter landscape](analyses/converter-landscape.md) links to each |
| This repository's verified compiler plan & proofs | [Verification Plan](../verification-plan/README.md) |
| The original flat index of the specification & converter documents | [Research index (original)](sources/research-index.md) |
| How this wiki is maintained | [SCHEMA.md](../SCHEMA.md), [Conventions](conventions.md) and the [Log](log.md) |

## What the research did not do

- Nothing was built, run or benchmarked. Every conformance and performance figure is a project's own claim.
- iso.org refuses automated fetches, so C++ edition facts come from isocpp.org, open-std.org, cppreference and the official ISO/IEC preview PDF.
- Each raw document ends with an "Unverified" section. The wiki carries those caveats onto the pages that relay them.

## Sources

- [raw/README.md](../raw/README.md) — the original index and headline findings.
- [raw/comparison.md](../raw/comparison.md) — cross-language comparison.
- The seven converter documents under `raw/converters/`.
- The six formal-verification documents under `raw/formal-verification/` — CompCert, verified compilers, source-to-source verification, translation validation, JavaScript formal semantics, and Wasm and machine code.
- The eight 2026 formal-verification deep dives under `raw/formal-verification/` — verified compilers and semantics 2025–2026, LLM-assisted translation, C++/C#/Java semantics, JavaScript engines and JITs, runtimes and garbage collection, source-to-source translation, the CompCert family, and translation validation.
- The four Rattle + `babel` investigations under `raw/formal-verification/` — [rattle-deep-investigation.md](../raw/formal-verification/rattle-deep-investigation.md), [rattle-technical-deep-dive.md](../raw/formal-verification/rattle-technical-deep-dive.md), [rattle-key-learnings.md](../raw/formal-verification/rattle-key-learnings.md), and [rattle-babel-js-common-research.md](../raw/formal-verification/rattle-babel-js-common-research.md).
- The six lifetime-management documents under `raw/lifetime-management/` (snapshot 2026-12-26) — the synthesis report [javascript-lifetime-management.md](../raw/lifetime-management/javascript-lifetime-management.md) and five notes files on the standard, the engines, ahead-of-time compilers and .NET bridges, reference counting and ownership inference, and verified memory management.

## Unverified

- The raw documents' unverified items are collected per page. The most consequential ones are on [Spec currency](analyses/spec-currency.md) (C++26 ballot dates and feature list) and [Converter landscape](analyses/converter-landscape.md) (self-reported conformance figures).
- Formal-verification claims rest on the sources' own reports: nothing was built or run. The round-1 contradiction about CompCert's parser status is resolved by the 2026 deep dive (a Menhir `--coq`-generated parser with a vendored validator); other contradictions (CakeML's intermediate-language count, CertiRocq's C back end) are recorded on the pages that relay them.
- The lifetime series (2026-12-26) relays measurements from papers and projects as their own reports, and several of its conclusions are the report's inference; they are listed on the [source page](sources/javascript-lifetime-management.md).
