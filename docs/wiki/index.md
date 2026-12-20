---
title: Index
type: meta
summary: One line per page in the wiki — start here to find the page that answers a question.
tags: [spec, javascript, cpp, csharp, converters]
sources: [raw/README.md]
updated: 2026-12-20
---

# Index

This wiki reorganises twelve research documents in [`docs/raw`](../raw/README.md) into cross-linked pages. It is a snapshot of **20 December 2026**; nothing was built or benchmarked, and every conformance figure is a project's own claim. Read [Overview](overview.md) first, then use the list below.

## Start here

- [Overview](overview.md) — What the research covers, the five findings that hold across all of it, and where to start reading.
- [Conventions](conventions.md) — How wiki pages cite the raw documents, label project claims and unverified items, and stay inside the snapshot date.
- [Log](log.md) — Append-only journal of what was ingested, refreshed, analysed, linted or restructured, newest first.
- [SCHEMA.md](../SCHEMA.md) — The control document: layers, page format, linking, citation rules, workflows and standing rules.

## Analyses

- [Spec comparison](analyses/spec-comparison.md) — The differences between the JavaScript, C++ and C# specifications that matter in practice — governance, writing style, citation, undefined behaviour, memory model, library boundary and access.
- [Spec currency](analyses/spec-currency.md) — Which edition of each specification is current, what is pending, and how far each published document lags the language it describes.
- [Converter landscape](analyses/converter-landscape.md) — All seven converter targets in one table — what exists, the best source-to-source option, what dominates in practice, and the one finding they share.
- [Choosing a JavaScript converter](analyses/choosing-a-js-converter.md) — A decision guide for anyone who needs JavaScript in another language — what to ask first, which approach each answer leads to, and the options per target.
- [JavaScript to C++ and C#: the conversion path](analyses/js-to-cpp-csharp-path.md) — Stage by stage from JavaScript source to C, C++ or .NET output — the six routes, what each does with values, objects, closures, memory and async, and where each one stops.

## Concepts

- [How specifications are written](concepts/spec-writing-styles.md) — The three specifications use different notations and normative language, and express semantics in three distinct styles — numbered algorithms, "shall" prose over an abstract machine, and rules with examples.
- [Standardisation processes](concepts/standardization-processes.md) — How TC39, WG21 and the C# language design team turn a proposal into a standard, and where the gates are — Test262 at stage 4, ISO ballots, and for C# the shipped compiler.
- [Test262 and conformance claims](concepts/test262-and-conformance-claims.md) — Test262 is the only public conformance suite among the three languages, and the pass rates quoted for JavaScript engines and converters are project claims measured on different revisions and scopes, so they are not directly comparable.
- [Why JavaScript-to-X is hard](concepts/why-js-to-x-is-hard.md) — The same list of JavaScript semantics recurs as the reason in every converter document: values, strings, prototypes, closures, exceptions, the job queue, garbage collection, eval and regular expressions.
- [AOT compilers](concepts/aot-compilers.md) — Ahead-of-time compilers turn JavaScript into native code, IL, bytecode or Wasm before it runs; they either accept a typed subset or ship a JavaScript runtime, and they give up eval and usually Proxy.
- [Embedded engines](concepts/embedded-engines.md) — Embedding a JavaScript engine is the production answer in every surveyed target language; the choices differ in engine, binding style, binary size, threading and sandboxing.

## Entities

- [Specification bodies](entities/specification-bodies.md) — The committees and organisations that write the three specifications — Ecma TC39, ISO/IEC WG21 and Ecma TC49-TG2 — plus the host standards bodies around ECMAScript.
- [Standards documents](entities/standards-documents.md) — The published standards, drafts and companion specifications for the three languages and for WebAssembly, with their status as of 20 December 2026.
- [JavaScript engines](entities/javascript-engines.md) — The engines that the converter documents name — the C/C++ embeddable engines and the pure-language engines for .NET, the JVM, Go, Rust, Python, PHP and Ruby — with status as of 20 December 2026.

## Sources

One page per raw document, with the raw document's headline findings and caveats.

- [Research index (original)](sources/research-index.md) — The original one-page index of the twelve research documents, with the one-line finding for each and the corrections applied during review.
- [ECMAScript specification (ECMA-262)](sources/ecmascript-spec.md) — Structure, notation, editions and boundaries of ECMA-262; the current edition is the 17th (June 2026) and the living draft is the 2027 edition.
- [C++ standard (ISO/IEC 14882)](sources/cpp-standard.md) — Structure, notation and editions of the C++ standard; C++23 is the latest published edition and C++26 is not yet ratified.
- [C# specification (ECMA-334)](sources/csharp-spec.md) — Structure, notation and versions of the C# language specification; the shipped language is C# 15 but the published standard is C# 7.
- [Specification comparison (JavaScript, C++, C#)](sources/spec-comparison.md) — The cross-language comparison of the three specifications: currency, governance, structure, writing style, type and memory models, and library boundary.
- [JavaScript to C and C++](sources/js-to-c-cpp.md) — 41 entries — 20 JS/TS-to-C/C++/native tools, 17 embeddable C/C++ engines and 4 bindings; no tool emits readable C/C++ for full JavaScript.
- [JavaScript to C#](sources/js-to-csharp.md) — 26 implementations on .NET; no maintained ECMAScript-to-C# source transpiler exists, and engines and bindings dominate.
- [JavaScript to Java](sources/js-to-java.md) — 19 implementations on the JVM; JavaScript-to-Java is a runtime problem, not a transpilation one, and only GaltaJS emits Java source.
- [JavaScript to Python and Ruby](sources/js-to-python-ruby.md) — 18 Python and 9 Ruby entries; embedding V8, SpiderMonkey or QuickJS dominates, Js2Py is the only serious JS-to-Python translator, and no JS-to-Ruby transpiler exists.
- [JavaScript to Go and Rust](sources/js-to-go-rust.md) — 19 Go and 14 Rust entries; source converters barely exist, pure-language engines jumped in claimed conformance in 2026, and native bindings still dominate production.
- [JavaScript to PHP and Lua](sources/js-to-php-lua.md) — 14 PHP and 9 Lua transpiler entries plus 6 Lua embeddings; every transpiler is ES5-era, a subset, abandoned or brand new, and embedding a real engine is the only way to run modern JavaScript in PHP.
- [JavaScript to WebAssembly](sources/js-to-wasm.md) — 17 implementations; in production "JavaScript to Wasm" means packaging a real engine inside Wasm, while direct AOT compilation is a research frontier.

## Raw documents

Read-only evidence in [`docs/raw`](../raw/README.md). The wiki cites these; it never edits them.

- [javascript.md](../raw/javascript.md) · [cpp.md](../raw/cpp.md) · [csharp.md](../raw/csharp.md) · [comparison.md](../raw/comparison.md)
- [js-to-c-cpp.md](../raw/converters/js-to-c-cpp.md) · [js-to-csharp.md](../raw/converters/js-to-csharp.md) · [js-to-java.md](../raw/converters/js-to-java.md) · [js-to-python-ruby.md](../raw/converters/js-to-python-ruby.md) · [js-to-go-rust.md](../raw/converters/js-to-go-rust.md) · [js-to-php-lua.md](../raw/converters/js-to-php-lua.md) · [js-to-wasm.md](../raw/converters/js-to-wasm.md)

## Sources

- [raw/README.md](../raw/README.md) — the original index of the twelve documents that this wiki reorganises.

## Unverified

- The index relays no claims of its own. Each page's caveats are in its own "Unverified" section; the most consequential are on [Spec currency](analyses/spec-currency.md) and [Converter landscape](analyses/converter-landscape.md).
