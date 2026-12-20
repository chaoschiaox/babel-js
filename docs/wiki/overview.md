---
title: Overview
type: meta
summary: What the research covers, the five findings that hold across all of it, and where to start reading.
tags: [spec, javascript, cpp, csharp, converters]
sources: [raw/README.md, raw/comparison.md, raw/converters/js-to-c-cpp.md, raw/converters/js-to-csharp.md, raw/converters/js-to-java.md, raw/converters/js-to-python-ruby.md, raw/converters/js-to-go-rust.md, raw/converters/js-to-php-lua.md, raw/converters/js-to-wasm.md]
updated: 2026-12-20
---

# Overview

A research snapshot of **20 December 2026** in two parts: the structure of the JavaScript, C++ and C# language specifications, and the state of JavaScript-to-other-language converters. Ten research agents wrote twelve documents; this wiki reorganises them into cross-linked pages without adding new facts.

## The five findings that hold across everything

1. **The three specifications are at very different stages of currency.** ECMAScript's published spec is the current language. C++'s published standard is C++23, and C++26 is not ratified. C#'s published standard is eight versions behind the shipped language. See [Spec currency](analyses/spec-currency.md).

2. **Only ECMAScript has a public conformance suite.** Test262 is why every converter document can quote a pass rate, and why those rates are comparable in a way that no C++ or C# implementation claim is. See [Test262 and conformance claims](concepts/test262-and-conformance-claims.md).

3. **No maintained tool translates modern JavaScript into idiomatic source in any surveyed language.** The production answer everywhere is to embed an engine; the alternative is an AOT compiler that ships its own JavaScript runtime. See [Converter landscape](analyses/converter-landscape.md).

4. **The reason is the same in every target: JavaScript's semantics are defined by a runtime.** Prototypes, property descriptors, doubles with `-0` and `NaN`, UTF-16 strings, closures over mutable bindings, the job queue, cycle-collecting garbage collection, and regular expressions that are not the host language's. See [Why JavaScript-to-X is hard](concepts/why-js-to-x-is-hard.md).

5. **The C++ standard cites the ECMAScript specification.** ISO/IEC 14882 lists ECMA-262, 3rd edition (1999) as a normative reference. See [Specification bodies](entities/specification-bodies.md).

## Where to start

| If you want… | Read |
|---|---|
| How the three specs differ | [Spec comparison](analyses/spec-comparison.md) |
| Which edition is current, and what is pending | [Spec currency](analyses/spec-currency.md) |
| How a JavaScript converter should be chosen | [Choosing a JavaScript converter](analyses/choosing-a-js-converter.md) |
| How JavaScript becomes C++, C# or .NET output, stage by stage | [JavaScript to C++ and C#: the conversion path](analyses/js-to-cpp-csharp-path.md) |
| One target language | The source page for that language under [Sources](index.md#sources) |
| A specific project | The raw document's landscape table; [Converter landscape](analyses/converter-landscape.md) links to each |
| The original flat index of the twelve documents | [Research index (original)](sources/research-index.md) |
| How this wiki is maintained | [SCHEMA.md](../SCHEMA.md), [Conventions](conventions.md) and the [Log](log.md) |

## What the research did not do

- Nothing was built, run or benchmarked. Every conformance and performance figure is a project's own claim.
- iso.org refuses automated fetches, so C++ edition facts come from isocpp.org, open-std.org, cppreference and the official ISO/IEC preview PDF.
- Each raw document ends with an "Unverified" section. The wiki carries those caveats onto the pages that relay them.

## Sources

- [raw/README.md](../raw/README.md) — the original index and headline findings.
- [raw/comparison.md](../raw/comparison.md) — cross-language comparison.
- The seven converter documents under `raw/converters/`.

## Unverified

- The raw documents' unverified items are collected per page. The most consequential ones are on [Spec currency](analyses/spec-currency.md) (C++26 ballot dates and feature list) and [Converter landscape](analyses/converter-landscape.md) (self-reported conformance figures).
