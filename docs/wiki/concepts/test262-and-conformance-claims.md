---
title: Test262 and conformance claims
type: concept
summary: Test262 is the only public conformance suite among the three languages, and the pass rates quoted for JavaScript engines and converters are project claims measured on different revisions and scopes, so they are not directly comparable.
tags: [conformance, javascript, converters, engine]
sources: [raw/javascript.md, raw/converters/js-to-csharp.md, raw/converters/js-to-go-rust.md, raw/converters/js-to-wasm.md, raw/converters/js-to-java.md, raw/converters/js-to-php-lua.md, raw/converters/js-to-c-cpp.md, raw/converters/js-to-python-ruby.md, raw/comparison.md]
updated: 2026-12-20
---

# Test262 and conformance claims

Test262 is "the Official ECMAScript Conformance Test Suite". Its README describes "over 50,000 individual test files" covering ECMA-262, ECMA-402, ECMA-404 and the ECMA-414 suite. It is also the gate for TC39 stage 4: a proposal needs two compatible implementations passing its acceptance tests.

That is why almost every converter document quotes a test262 figure. It is also why those figures must be read carefully.

## What Test262 does not cover

- **Web APIs, Node.js behaviour and npm packages.** The JS² README states this directly, and it is the gap between "passes conformance tests" and "runs real JavaScript".
- **Performance.** A test262-heavy design can still be an order of magnitude slower than a JIT engine.
- **The host.** Which APIs a runtime offers, how it embeds, and how it is sandboxed are outside the suite.

## Why the figures are not comparable

Each project reports against a **pinned revision**, with its own **scope** and its own **skip rules**. The raw documents give these examples; all are project claims, none was reproduced.

| Project | Claimed result | Scope and caveats stated by the project |
|---|---|---|
| Jint (.NET) | 99.9% (102,585 / 102,692) | Pinned test262 + ECMA-402 corpus, includes `staging` and `annexB`; 107 cases skipped. Not a pure ECMA-262 result. |
| JROC (.NET IL) | 96.82% (46,708 / 48,241) | Pinned ECMA-262 areas only (`annexB`, `built-ins`, `language`); ECMA-402, staging and harness tests excluded; `eval` counted as unsupported (0 / 347) |
| Ekuma (Go) | 99.98% (53,782 / 53,795) | ES2026 |
| go-quickjs (Go) | 100,277 / 100,319 | "In the areas it claims"; 42 skipped because decorators are not implemented |
| goant (Go) | 99.4% (53,247 / 53,573) | "With nothing excluded" |
| go-spidermonkey (Go) | 98.0% (52,266 / 53,329) | Translated SpiderMonkey baseline interpreter |
| Boa (Rust) | 95.60% | Release v0.22.0 |
| Zipp (Rust) | 96,563 / 96,564 | Very small project |
| JS² (Wasm) | 88.1% (42,488 / 48,232) | Standard + Annex B tests, standalone host-free path; strict mode only |
| Moddable XS | "better than 99%" | README claim |
| JerryScript | "ECMAScript 2025 standard compliance is 70%" | README claim; a release note also cites 84% on Test262 ES2020 |
| phasis (PHP) | 100% (53,616 / 53,616) | Pinned revision; manually triggered run; feature families can be configured to be skipped |
| wizzard0/js2lua | 3,659 / 11,725 | ES5 tests, self-reported |
| GaltaJS (Java) | "0 failing files" | Interpreted, optimised and transpiled modes; excludes `intl402` and `staging` |
| Nashorn Monflabs (Java) | "none fail" of about 78,600 selected executions | Excludes proper tail calls and ECMA-402 |
| Rhino (Java) | 71% / 71% | A kangax-based compatibility table, not test262 |

Two examples show why the scope matters. A project that excludes ECMA-402, `staging` or `eval` tests is not measuring the same language as one that includes them. And moejs's README gives two different totals (79,385 and 80,971) for the same suite.

## How to read a conformance claim

1. **Who says so.** Every figure in this wiki is the project's own report. No test suite was run for this research.
2. **Which revision, which scope.** A percentage without a numerator, a denominator and the exclusions is not evidence.
3. **What "pass" excludes.** Skipped tests, unsupported features counted as failures, and features configured out of the run all change the meaning.
4. **What it is not.** A test262 figure says nothing about Node.js APIs, npm compatibility, `Intl` data, embedding, sandboxing or speed.

## No equivalent for C++ or C#

Neither the C++ nor the C# raw document records an official conformance suite comparable to Test262. That is why implementation claims for those languages are not on a common scale. That no such suite exists is general knowledge, not something the raw documents verify.

## Related pages

- [Converter landscape](../analyses/converter-landscape.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)
- [Embedded engines](embedded-engines.md) · [AOT compilers](aot-compilers.md) · [JavaScript engines](../entities/javascript-engines.md)
- [Standardisation processes](standardization-processes.md) — Test262 as the stage 4 gate.
- [Formal assurance levels](formal-assurance-levels.md) — why a pass rate is testing, not a proof.

## Sources

- [raw/javascript.md §2, §5.2](../../raw/javascript.md) — what Test262 is and its role at stage 4.
- [raw/converters/js-to-csharp.md §1, §4.1, §6](../../raw/converters/js-to-csharp.md) — Jint and JROC figures and scopes.
- [raw/converters/js-to-go-rust.md §1, §6](../../raw/converters/js-to-go-rust.md) — the Go and Rust figures.
- [raw/converters/js-to-wasm.md §1, §6](../../raw/converters/js-to-wasm.md) — JS², Moddable XS, and what Test262 does not cover.
- [raw/converters/js-to-java.md §1, §6](../../raw/converters/js-to-java.md) — GraalJS, Nashorn Monflabs, GaltaJS, Rhino.
- [raw/converters/js-to-php-lua.md §1, §6](../../raw/converters/js-to-php-lua.md) — phasis and wizzard0/js2lua.
- [raw/converters/js-to-c-cpp.md §2, §6](../../raw/converters/js-to-c-cpp.md) — JerryScript and Moddable XS.

## Unverified

- Every figure above is unverified in the sense of [Conventions](../conventions.md): none was reproduced.
- Third-party pass rates on test262.fyi could not be read because the page's data did not render.
- The existence of a C++ or C# equivalent to Test262 was not researched.
