---
title: Index
type: meta
summary: One line per page in the wiki — start here to find the page that answers a question.
tags: [spec, javascript, cpp, csharp, converters]
sources: [raw/README.md, raw/formal-verification/rattle-deep-investigation.md, raw/lifetime-management/javascript-lifetime-management.md]
updated: 2026-12-26
---

# Index

This wiki reorganises thirty files in [`docs/raw`](../raw/README.md) (`raw/README.md` plus twenty-nine research documents — eleven on the specifications and converters, and eighteen on formal verification: six from the first pass, eight 2026 deep dives, and four Rattle + `babel` investigations) into cross-linked pages, alongside the project's redesigned compiler architecture and proofs in [`docs/verification-plan`](../verification-plan/README.md). It is a snapshot of **20 December 2026**; third-party conformance figures in the wiki are each project's own claim. Six further documents on JavaScript object lifetime, under [`docs/raw/lifetime-management`](../raw/lifetime-management/javascript-lifetime-management.md), were added on **26 December 2026** and carry that date. Read [Overview](overview.md) first, then use the list below.

## Start here

- [Overview](overview.md) — What the research covers, the six findings that hold across all of it, and where to start reading.
- [Conventions](conventions.md) — How wiki pages cite the raw documents, label project claims and unverified items, and stay inside the snapshot date.
- [Log](log.md) — Append-only journal of what was ingested, refreshed, analysed, linted or restructured, newest first.
- [SCHEMA.md](../SCHEMA.md) — The control document: layers, page format, linking, citation rules, workflows and standing rules.

## Analyses

- [Spec comparison](analyses/spec-comparison.md) — The differences between the JavaScript, C++ and C# specifications that matter in practice — governance, writing style, citation, undefined behaviour, memory model, library boundary and access.
- [Spec currency](analyses/spec-currency.md) — Which edition of each specification is current, what is pending, and how far each published document lags the language it describes.
- [Converter landscape](analyses/converter-landscape.md) — All seven converter targets in one table — what exists, the best source-to-source option, what dominates in practice, and the one finding they share.
- [Choosing a JavaScript converter](analyses/choosing-a-js-converter.md) — A decision guide for anyone who needs JavaScript in another language — what to ask first, which approach each answer leads to, and the options per target.
- [JavaScript to C++ and C#: the conversion path](analyses/js-to-cpp-csharp-path.md) — Stage by stage from JavaScript source to C, C++ or .NET output — the six routes, what each does with values, objects, closures, memory and async, and where each one stops.
- [Formal verification for a JavaScript-to-C++/C# converter](analyses/formal-verification-for-js-converters.md) — What it would take to give a JavaScript-to-C++ or C# converter a formal guarantee — three missing prerequisites, the six conversion routes ranked by the assurance each could reach, and the nine hard items mapped to existing verified technique; no route has a verified precedent and every converter in the wiki is tested only.
- [Lifetime strategy for a JavaScript compiler](analyses/lifetime-strategy-for-a-js-compiler.md) — A decision guide for the memory side of a JavaScript compiler — what the standard leaves free, what it fixes, which strategy each target invites, what the measurements say about counting against tracing, and what verification can and cannot say about a collector.

## Concepts

- [How specifications are written](concepts/spec-writing-styles.md) — The three specifications use different notations and normative language, and express semantics in three distinct styles — numbered algorithms, "shall" prose over an abstract machine, and rules with examples.
- [Standardisation processes](concepts/standardization-processes.md) — How TC39, WG21 and the C# language design team turn a proposal into a standard, and where the gates are — Test262 at stage 4, ISO ballots, and for C# the shipped compiler.
- [Test262 and conformance claims](concepts/test262-and-conformance-claims.md) — Test262 is the only public conformance suite among the three languages, and the pass rates quoted for JavaScript engines and converters are project claims measured on different revisions and scopes, so they are not directly comparable.
- [Why JavaScript-to-X is hard](concepts/why-js-to-x-is-hard.md) — The same list of JavaScript semantics recurs as the reason in every converter document: values, strings, prototypes, closures, exceptions, the job queue, garbage collection, eval and regular expressions.
- [AOT compilers](concepts/aot-compilers.md) — Ahead-of-time compilers turn JavaScript into native code, IL, bytecode or Wasm before it runs; they either accept a typed subset or ship a JavaScript runtime, and they give up eval and usually Proxy.
- [Embedded engines](concepts/embedded-engines.md) — Embedding a JavaScript engine is the production answer in every surveyed target language; the choices differ in engine, binding style, binary size, threading and sandboxing.
- [Formal assurance levels](concepts/formal-assurance-levels.md) — Verified, validated, certifying and tested are four different claims about a translator — what is established, when, and what stays trusted; the eighteen formal-verification documents use the words consistently, and every third-party JavaScript converter in the wiki reaches only tested.
- [Mechanised semantics](concepts/mechanised-semantics.md) — A formal definition of a language in a proof assistant is the prerequisite for every verified translator — it exists for CompCert C, an SML subset, LLVM IR, Wasm 2.0 and several instruction sets, for JavaScript only at ES5/ES5.1 and at clause level, for C++ only at fragment level (object model, concurrency) and for C# not at all.
- [Verified program transformations](concepts/verified-transformations.md) — The transformations with machine-checked correctness proofs are passes inside verified compilers on intermediate languages with formal semantics — register allocation, instruction selection, SSA construction, scheduling, garbage collection — plus verified collectors, allocators, parsers and lexers, a few refactorings on small models, one verified Dafny-subset compiler and one decompiler; none translates JavaScript to C++ or C#.
- [The trusted computing base of a verified compiler](concepts/compiler-trust-base.md) — A verified compiler's guarantee stops at the edge of its proof — preprocessor, elaboration, assembler, linker, runtime, proof assistant and the statement of the theorem are all trusted, and the bugs that have actually been found live at those edges.

## Entities

- [Specification bodies](entities/specification-bodies.md) — The committees and organisations that write the three specifications — Ecma TC39, ISO/IEC WG21 and Ecma TC49-TG2 — plus the host standards bodies around ECMAScript.
- [Standards documents](entities/standards-documents.md) — The published standards, drafts and companion specifications for the three languages and for WebAssembly, with their status as of 20 December 2026.
- [JavaScript engines](entities/javascript-engines.md) — The engines that the converter documents name — the C/C++ embeddable engines and the pure-language engines for .NET, the JVM, Go, Rust, Python, PHP and Ruby — with status as of 20 December 2026.

## Source pages

One page per raw document (or cohesive raw series), with headline findings and caveats.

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
- [CompCert](sources/compcert.md) — The formally verified C compiler — 21 proved passes through 10 languages, a backward-simulation theorem from CompCert C to assembly, a trust base that sits at both ends, and what the approach would mean for a JavaScript converter.
- [Translation validation and certifying compilation](sources/translation-validation.md) — 26 table entries — 7 techniques and 19 tools for checking each translation instead of proving the translator, from Pnueli–Siegel–Singerman and Necula to Alive2 and DeCompCert; no validator for a JavaScript-to-C++/C# converter was found.
- [Verified source-to-source transformation](sources/source-to-source-verification.md) — 51 table entries across the assurance spectrum — certifying, verified, validated and tested translation — plus the nine things a JavaScript-to-C++/C# converter would need; every JavaScript converter surveyed is tested only.
- [Verified compilers beyond CompCert](sources/verified-compilers.md) — 26 table entries — 15 verified compilers and semantics projects, 6 system-level chains and 5 names that could not be confirmed; none takes JavaScript as source or C++/C# as target.
- [JavaScript formal semantics](sources/javascript-formal-semantics.md) — 14 entries — mechanised JavaScript semantics exist only for ES5/ES5.1 (JSCert, KJS); the current specification has an executable model (ESMeta) and two Coq proofs at clause level; no JavaScript converter claims any formal verification.
- [WebAssembly and machine code in formal verification](sources/wasm-and-machine-code.md) — 24 table entries — WasmCert-Rocq, WasmRef-Isabelle, Iris-Wasm, VeriISLE, Whisk, Sail, Islaris, seL4's binary step and others; what a verified chain to Wasm or machine code covers, where its trust base ends, and what a JavaScript converter could reuse.
- [Verified compilation and mechanised semantics, 2025–2026](sources/latest-verified-compilers-2026.md) — 61 sources fetched — CertiRocq's end-to-end theorem, CakeML v3757, Brack, the verified Dafny subset, SafeJIT, Talos, Axon, CompCert4Lean, CertiGC, Vellvm 3.0, Wasm 3.0 and WasmCert-Rocq v2.2.2; no verified compiler from or to JavaScript, C++ or C# was found.
- [LLM-assisted translation, validation and proof writing, 2024–2026](sources/llm-assisted-translation-and-verification.md) — 29 table entries — almost every "validated" LLM code translator is tested-grade; Trivet (Lean) and R2C2 (Rocq) are the two formally checked LLM-in-the-loop validators; LLM agents wrote proofs in CertiRocq, CertiGC and CakeML; no LLM work was found on JavaScript→C++ or TypeScript→C#.
- [Mechanised semantics for C++, C#, Java and the JVM/CLR](sources/cpp-csharp-java-formal-semantics.md) — 51 table entries — no mechanised semantics of C++, C# or the CLR: proof-assistant work covers C++ object-model and concurrency fragments (Isabelle/HOL, Coq) and Java/JVM (Jinja, Bali, K-Java); verified compilers target Java bytecode only, and Crane (2026) is an unverified Rocq-to-C++ extractor.
- [Formal methods in JavaScript engines and JIT compilers, 2024–2026](sources/javascript-engines-and-jit-verification.md) — 44 table entries — SafeJIT's Lean 4 safety proof for a JavaScript-subset engine with a speculating JIT is the 2026 headline; before it VeRA, Icarus, TurboTV, Optimuzz and CoreJIT were component- or model-level; V8 Turboshaft/Maglev, SpiderMonkey Ion, JavaScriptCore and Hermes have no formal work found.
- [Verified runtimes, garbage collectors and allocators, 2024–2026](sources/verified-runtimes-and-gc.md) — 40 table entries — CertiGC (2026) is a Rocq/VST-verified multi-generation collector with mutable references; CakeML and OCaml have verified collectors; StarMalloc and Verified Sequential Malloc/Free are verified allocators; SafeJIT proves a JS-subset runtime safe; no mechanised ECMAScript promises, event loop, WeakRef or Wasm GC was found.
- [Verified source-to-source translation, 2024–2026](sources/verified-source-to-source-latest.md) — 48 table entries — R2C2 validates C-to-Rust translations in Rocq, a verified Dafny-subset-to-CakeML compiler exists (CPP 2026), verified lexers and parsers arrived (Earley, Coqlex, ZipLex, VUPER), and refactoring proofs remain small-scale; no verified translator between full real languages, no verified JS parser or C++/C# pretty-printer was found.
- [The CompCert family and derivatives: a deep dive](sources/compcert-family-deep-dive.md) — 40 table entries — CompCert 3.18 is the latest release; verified separate compilation covers only CompCert-linked units; CompCertM, CompCertELF, CompCertS, CompCertTSO, CompCert-KVX/Chamois, CompCertSSA and CompCertOC live in forks; the 2026 Lean ports CompCert4Lean and VessaCC are agent-driven; no C++ front end and no CompCert ABI validation exists.
- [Translation validation, 2024–2026: Alive2, back ends, fuzzing and verified decompilation](sources/translation-validation-deep.md) — 28 table entries — Alive2 is still the unverified workhorse (101 LLVM and 24 Z3 bugs listed); arm-tv, TurboTV, Optimuzz, mlir-tv and Faultless extend SMT validation to AArch64, V8's TurboFan and MLIR; Trivet, R2C2, DeCompCert and Zero-Trust Formal Methods move the final check into Lean, Rocq or Isabelle in 2026; no validator exists for a JavaScript→C++/C# converter.
- [Rattle compiler, AnTT proof assistant, and x86-model verification](sources/rattle-compiler-verification.md) — Anthropic's research-preview Rattle compiler, 20-crate AnTT Cartesian cubical proof assistant, and dual Lean/AnTT x86-model prove structured MIR compilation down to x86-64 Linux 6.18 ELF bytes across a 7-link proof spine, informing babel-js's hybrid verification architecture.
- [JavaScript lifetime management for compilers](sources/javascript-lifetime-management.md) — Six documents of 25–26 December 2026 — ECMA-262 guarantees no reclamation and makes collection visible only through WeakRef and FinalizationRegistry; the browser engines and Hermes trace while QuickJS counts; every JavaScript system on .NET that was examined uses the CLR collector; native compilers split four ways; counting with a cycle pass runs in production and loses the one controlled measurement found; verified collectors prove graph preservation, and verified compilers assume infinite memory or allow a resource-limit outcome.

## Raw documents

Evidence corpus in [`docs/raw`](../raw/README.md), plus the active `babel-js` verification plan in [`docs/verification-plan`](../verification-plan/README.md).

- [javascript.md](../raw/javascript.md) · [cpp.md](../raw/cpp.md) · [csharp.md](../raw/csharp.md) · [comparison.md](../raw/comparison.md)
- [js-to-c-cpp.md](../raw/converters/js-to-c-cpp.md) · [js-to-csharp.md](../raw/converters/js-to-csharp.md) · [js-to-java.md](../raw/converters/js-to-java.md) · [js-to-python-ruby.md](../raw/converters/js-to-python-ruby.md) · [js-to-go-rust.md](../raw/converters/js-to-go-rust.md) · [js-to-php-lua.md](../raw/converters/js-to-php-lua.md) · [js-to-wasm.md](../raw/converters/js-to-wasm.md)
- Formal verification: [compcert.md](../raw/formal-verification/compcert.md) · [verified-compilers.md](../raw/formal-verification/verified-compilers.md) · [source-to-source-verification.md](../raw/formal-verification/source-to-source-verification.md) · [translation-validation.md](../raw/formal-verification/translation-validation.md) · [javascript-formal-semantics.md](../raw/formal-verification/javascript-formal-semantics.md) · [wasm-and-machine-code.md](../raw/formal-verification/wasm-and-machine-code.md)
- Formal verification deep dives (2026): [latest-verified-compilers-2026.md](../raw/formal-verification/latest-verified-compilers-2026.md) · [llm-assisted-translation-and-verification.md](../raw/formal-verification/llm-assisted-translation-and-verification.md) · [cpp-csharp-java-formal-semantics.md](../raw/formal-verification/cpp-csharp-java-formal-semantics.md) · [javascript-engines-and-jit-verification.md](../raw/formal-verification/javascript-engines-and-jit-verification.md) · [verified-runtimes-and-gc.md](../raw/formal-verification/verified-runtimes-and-gc.md) · [verified-source-to-source-latest.md](../raw/formal-verification/verified-source-to-source-latest.md) · [compcert-family-deep-dive.md](../raw/formal-verification/compcert-family-deep-dive.md) · [translation-validation-deep.md](../raw/formal-verification/translation-validation-deep.md)
- Rattle & `babel` investigations (2026): [rattle-deep-investigation.md](../raw/formal-verification/rattle-deep-investigation.md) · [rattle-technical-deep-dive.md](../raw/formal-verification/rattle-technical-deep-dive.md) · [rattle-key-learnings.md](../raw/formal-verification/rattle-key-learnings.md) · [rattle-babel-js-common-research.md](../raw/formal-verification/rattle-babel-js-common-research.md)
- Lifetime management (2026-12-26): [javascript-lifetime-management.md](../raw/lifetime-management/javascript-lifetime-management.md) · [ecmascript-lifetime-semantics.md](../raw/lifetime-management/ecmascript-lifetime-semantics.md) · [engine-memory-management.md](../raw/lifetime-management/engine-memory-management.md) · [aot-compilers-and-dotnet-bridges.md](../raw/lifetime-management/aot-compilers-and-dotnet-bridges.md) · [reference-counting-and-ownership-inference.md](../raw/lifetime-management/reference-counting-and-ownership-inference.md) · [verified-memory-management.md](../raw/lifetime-management/verified-memory-management.md)

## Sources

- [raw/README.md](../raw/README.md) — index of the specification, converter, and formal-verification raw documents.
- [raw/formal-verification/rattle-deep-investigation.md](../raw/formal-verification/rattle-deep-investigation.md) — Rattle, AnTT, and `x86-model` overview.
- [raw/lifetime-management/javascript-lifetime-management.md](../raw/lifetime-management/javascript-lifetime-management.md) — the lifetime-management synthesis report (snapshot 2026-12-26; not listed in `raw/README.md`).

## Unverified

- The index relays no claims of its own. Each page's caveats are in its own "Unverified" section; the most consequential are on [Spec currency](analyses/spec-currency.md) and [Converter landscape](analyses/converter-landscape.md).
