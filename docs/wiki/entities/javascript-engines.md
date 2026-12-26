---
title: JavaScript engines
type: entity
summary: The engines that the converter documents name — the C/C++ embeddable engines and the pure-language engines for .NET, the JVM, Go, Rust, Python, PHP and Ruby — with status as of 20 December 2026.
tags: [engine, javascript, converters]
sources: [raw/converters/js-to-c-cpp.md, raw/converters/js-to-csharp.md, raw/converters/js-to-java.md, raw/converters/js-to-go-rust.md, raw/converters/js-to-python-ruby.md, raw/converters/js-to-php-lua.md, raw/converters/js-to-wasm.md, raw/lifetime-management/javascript-lifetime-management.md, raw/lifetime-management/engine-memory-management.md]
updated: 2026-12-26
---

# JavaScript engines

The engines named across the converter documents. Status is as of 20 December 2026. Conformance figures are project claims; see [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md) for why they are not comparable.

## Engines written in C or C++

| Engine | Language level (as stated by the project) | Licence | Status (2026-12-20) |
|---|---|---|---|
| **V8** | Full modern JavaScript and WebAssembly | BSD-style | Active; Chrome 159 stable (2026-12-17) |
| **SpiderMonkey** | Full modern JavaScript and WebAssembly | MPL 2.0 | Active; Firefox 162.0.1 (2026-12-08) |
| **JavaScriptCore** | Full modern JavaScript | LGPL | Active; WebKit `main` commit 2026-12-20 |
| **Hermes** | AOT bytecode, optional baseline JIT; `shermes` native | MIT | Active; newest tag 2026-11-25 |
| **QuickJS** | ES2025 (bellard.org: "It supports the ES2025 specification") | MIT | Active; release 2026-06-04 |
| **QuickJS-NG** | "Latest ECMAScript specification" | MIT | Active; v0.18.0 (2026-11-01) |
| **ChakraCore** | Not stated in the fetched pages | MIT | Community-run; last release v1.11.24 (2020-12-09) |
| **Duktape** | ES5.1 plus partial ES2015/ES2016 | MIT | Stable, slow; release v2.7.0 (2022-02-18) |
| **JerryScript** | Full ES5.1; "ECMAScript 2025 standard compliance is 70%" (README) | Apache-2.0 | Low activity; v3.0.0 (2024-12-18) |
| **Moddable XS** | "2026 JavaScript language standard", "better than 99% conformance" (README) | GPL 3.0 / LGPL 3.0 / Apache 2.0 / CC-BY 4.0 mix; commercial option | Active; Moddable SDK 10.5.0 (2026-12-10) |
| **MuJS** | ES5 | ISC | Active; tag 1.3.11 (2026-10-19); moved to Codeberg |
| **Espruino** | ES5 "with parts of the ES6 spec" | MPLv2 | Active; `RELEASE_2V29` (2026-02-24) |
| **LibJS** | Not stated | BSD-2-Clause | Active; SerenityOS `main` commit 2026-12-19 |
| **mJS** | Strict-mode ES6 subset (no closures, no stdlib) | GPLv2 or commercial | Active; commit 2026-11-30 |
| **Elk** | Small ES6 subset | AGPLv3 or commercial | Low activity; commit 2026-03-18 |
| **V7** | ES5.1 | GPLv2 or commercial | Deprecated in favour of mJS; last commit 2020-11-30 |
| **tiny-js** | Simple JS-like scripting; no compliance guarantee | MIT | Occasional; commit 2026-02-24 |

V8, SpiderMonkey and JavaScriptCore are the browser engines; QuickJS and Duktape dominate the small-footprint space; XS, JerryScript, MuJS, mJS, Elk and Espruino cover microcontrollers.

## Engines written in a managed or high-level language

| Engine | Host language | Language level / claimed conformance | Status (2026-12-20) |
|---|---|---|---|
| **Jint** | .NET | Reports 99.9% (102,585 / 102,692) of a pinned test262 + ECMA-402 corpus | Active; NuGet 4.18.2 (2026-11-30) |
| **GraalJS** | JVM (Truffle) | Claims full ECMAScript 2026, ECMA-402 on by default | Very active; GraalVM 25.6.5.1 (2026-11-24) |
| **Nashorn (OpenJDK)** | JVM | ECMAScript 5.1 plus selected ES6 features | Low activity; 15.7 (2025-08-21) |
| **Nashorn (Monflabs fork)** | JVM | Claims ECMAScript 2026 plus Annex B; no proper tail calls, no ECMA-402 | New; 2026.0.0 (2026-09-16); JDK 25+ |
| **Rhino** | JVM | Default `VERSION_ES6`; no `class`, no `async`/`await` | Active; 1.9.3 (2026-12-11) |
| **goja** | Go | Full ES5.1; most of ES6 | Active; commit 2026-12-18 |
| **Sobek** | Go | Fork of goja; experimental ESM | Active; commit 2026-12-14 |
| **Ekuma** | Go | Claims 99.98% (53,782 / 53,795); ES2026 | Active; v0.5.2 (2026-12-11) |
| **go-quickjs** | Go | Claims 100,277 / 100,319 in claimed areas; optional JIT | Active; v0.48.0 (2026-12-14) |
| **goant** | Go | Claims 99.4%; ES2025, `Temporal`, `Intl` | v0.2.1 (2026-08-20) |
| **Boa** | Rust | 95.60% in v0.22.0 | Active; v0.22.0 (2026-08-28) |
| **Brimstone** | Rust | Claims ">97% of the ECMAScript language"; ES2026 | Work in progress; commit 2026-12-07 |
| **Nova** | Rust | About 80% | `nova_vm` 1.0.0 (2026-03-15) |
| **Zipp** | Rust | Claims 96,563 / 96,564; ES2015–ES2025 | v0.0.50 (2026-12-15); very small project |
| **Js2Py** | Python | ES5.1; translator and interpreter | Unmaintained; 0.74 (2022-11-06); CVE-2024-28397 unpatched |
| **phasis** | PHP | Claims ES2024+ and 100% of a pinned test262 revision | New, very active; 2 stars |

## Engines compiled to WebAssembly

QuickJS and SpiderMonkey are the two engines packaged for Wasm in production: Javy embeds QuickJS (via `rquickjs`), and StarlingMonkey is SpiderMonkey compiled to Wasm. QuickJS is also the engine behind quickjs-emscripten, Extism's JS PDK, and many host-language bindings (rquickjs, quickjs-go, quickjs.rb, php-quickjs, quickjs-java and others).

## QuickJS and its forks

QuickJS is the most widely embedded small engine in this research. Its site says it "supports the ES2025 specification" (release 2026-06-04). **QuickJS-NG** is the maintained community fork ("Latest ECMAScript specification" per its README). **rqjs-core** is a pure-Rust reimplementation of QuickJS-NG, and **go-quickjs** began as a pure-Go reimplementation. Bindings often pin older QuickJS releases and describe them with the wording of the time ("ES2020"), so a binding's README is not a statement about current upstream.

## Update (2026-12-26): how these engines manage memory

The lifetime series read the memory management of six of the engines above from each project's default branch on 2026-12-25 and 2026-12-26.

| Engine | Collector | Objects move | Roots on the native stack |
|---|---|---|---|
| V8 | Parallel scavenger; incremental, concurrent mark-sweep with selective compaction | Yes | Precise handles |
| JavaScriptCore | Riptide: concurrent, generational through sticky mark bits | No | Conservative scan |
| SpiderMonkey | Incremental, generational, parallel; compaction rare | Yes | Exact rooting, enforced by static analysis |
| Hermes | Hades: generational, old generation concurrent on 64-bit | Young generation; old generation compacted one segment at a time | Precise |
| QuickJS | Reference counting plus a whole-heap cycle pass | No | None needed |
| Moddable XS | Mark-sweep over fixed slots and compacted chunks | Chunks only | Explicit (`xsVars`, `xsRemember`) |

The same series records that Duktape offers three build-time models (reference counting with mark-and-sweep, reference counting alone, mark-and-sweep alone), and that JerryScript's internals document describes a counter for references from outside the object graph plus a mark-sweep collector. The engines also differ in how much a closure retains and in what happens on stack overflow and heap exhaustion; see [JavaScript lifetime management for compilers](../sources/javascript-lifetime-management.md).

## Related pages

- [JavaScript lifetime management for compilers](../sources/javascript-lifetime-management.md) — collectors, closure retention, handle APIs and failure behaviour of six engines.
- [Embedded engines](../concepts/embedded-engines.md) — how these are bound into hosts, and what each binding must decide.
- [AOT compilers](../concepts/aot-compilers.md) — the engines' compile-ahead cousins.
- [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md)
- [Converter landscape](../analyses/converter-landscape.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)

## Sources

- [raw/converters/js-to-c-cpp.md §2.2, §3.9–3.24](../../raw/converters/js-to-c-cpp.md) — the C/C++ table and per-engine detail.
- [raw/converters/js-to-csharp.md §1, §3](../../raw/converters/js-to-csharp.md) — Jint and the managed .NET engines.
- [raw/converters/js-to-java.md §1, §3](../../raw/converters/js-to-java.md) — GraalJS, Nashorn, Rhino.
- [raw/converters/js-to-go-rust.md §2, §3](../../raw/converters/js-to-go-rust.md) — the Go and Rust engines.
- [raw/converters/js-to-python-ruby.md §1, §3](../../raw/converters/js-to-python-ruby.md) — Js2Py.
- [raw/converters/js-to-php-lua.md §1, §3](../../raw/converters/js-to-php-lua.md) — phasis.
- [raw/converters/js-to-wasm.md §1, §3](../../raw/converters/js-to-wasm.md) — Javy, StarlingMonkey, quickjs-emscripten.
- [raw/lifetime-management/engine-memory-management.md](../../raw/lifetime-management/engine-memory-management.md) — §1 per-engine collector design, §2 reference counting in QuickJS and the other counting engines; [raw/lifetime-management/javascript-lifetime-management.md](../../raw/lifetime-management/javascript-lifetime-management.md) — the engine table (the 2026-12-26 update).

## Unverified

- Every conformance figure is the project's own claim and was not reproduced.
- SpiderMonkey's and JavaScriptCore's ECMAScript edition claims were not verified in the raw document.
- Moddable XS's licence breakdown was not fetched. JerryScript's collector is described in the 2026-12-26 update from its internals document only, which may be stale relative to its source; the source was not read.
- LibJS states no ECMAScript edition or Test262 result.
- The QuickJS version bundled by each binding was not verified.
