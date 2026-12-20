---
title: Choosing a JavaScript converter
type: analysis
summary: A decision guide for anyone who needs JavaScript in another language — what to ask first, which approach each answer leads to, and the options per target.
tags: [converters, engine, aot, transpiler, wasm, conformance]
sources: [raw/converters/js-to-c-cpp.md, raw/converters/js-to-csharp.md, raw/converters/js-to-java.md, raw/converters/js-to-python-ruby.md, raw/converters/js-to-go-rust.md, raw/converters/js-to-php-lua.md, raw/converters/js-to-wasm.md]
updated: 2026-12-20
---

# Choosing a JavaScript converter

A decision guide drawn from the seven converter documents. It assumes the question is "I need JavaScript to work in, or become, something in another language" and that the answer is not "write it by hand".

## Step 1: what do you actually need?

| If you need… | Then… | Why |
|---|---|---|
| To **run** existing JavaScript in a host program | Embed an engine | Real semantics, no conversion step. The production answer in every document that has one; Lua has no mature embedding. |
| A **native binary** or **Wasm module** from typed code | Use a typed-subset AOT compiler | Active in 2026 (scriptc, Perry, tslang, TypeScript2Cxx, geatsc). The compilable fraction depends on how typed the input is. |
| A **native binary** or **Wasm module** from arbitrary JavaScript | For Wasm, an engine packaged for Wasm; for native code, full-language AOT with a runtime | Javy and ComponentizeJS + StarlingMonkey are the production-grade Wasm route. Static Hermes (experimental), Porffor (alpha) and JS² (research prototype) compile directly but are not finished. |
| **Readable source** in the target language | There is no maintained tool | Budget for manual porting or LLM-assisted translation with review. |
| A **sandbox** for untrusted JavaScript | An engine with process or Wasm isolation | The documents that address it agree that no in-process wrapper is a security boundary: Jint is "not a security boundary" and the Python/Ruby document says "no wrapper is a security boundary". |
| **Node.js APIs and npm packages** | A real Node.js process (bridge), or a binding that hosts Node.js | Most embedded engines give ECMAScript, not the DOM, `fs`, `http` or npm. Javet, Microsoft.JavaScript.NodeApi, JSPyBridge and ExecJS with the Node runtime do bring Node.js. |
| **Deterministic execution** | Engine-on-Wasm (ComponentizeJS can disable clocks and randomness) | — |

## Step 2: if you are embedding, decide five things

1. **Which engine.** Full browser engines (V8, SpiderMonkey, JavaScriptCore) for speed and coverage; QuickJS or Duktape for a small footprint; a pure-host-language engine when a native dependency is not allowed.
2. **How values cross.** JSON-only is simplest and lossy; live proxies keep objects but not prototypes, symbols or descriptors; explicit handles (V8 bindings) give control and leak into application code.
3. **Who drives the event loop.** The JavaScript job queue does not run itself. Decide whether Promises and timers are drained by the host (`asyncio`, Ruby threads, an explicit `drain_jobs!`) or not supported.
4. **Threading.** Engines are single-threaded per isolate or context. Know whether the binding releases the host's GIL, and whether host coroutines or virtual threads can call into it (Javet says they cannot for V8).
5. **What "sandbox" means.** Jint's untrusted-code limits are "cooperative" and it is "not a security boundary"; the Python/Ruby document says "no wrapper is a security boundary". Js2Py has an unpatched sandbox-escape advisory (CVE-2024-28397).

## Step 3: pick the option for your target

| Target | Default choice | When you need something else |
|---|---|---|
| **C / C++** | QuickJS or QuickJS-NG (MIT, small, ES2025) | V8, SpiderMonkey, JavaScriptCore or Hermes for full engines; Duktape for ES5.1; Moddable XS or JerryScript for microcontrollers |
| **C# / .NET** | Jint (managed, broadest published conformance) | ClearScript or Microsoft.JavaScript.NodeApi for V8/Node semantics; JROC for IL; ScriptBox for a restrictive sandbox |
| **Java** | GraalJS (most complete pure-Java) or Javet (real V8) | Monflabs Nashorn for pure Java without GraalVM (JDK 25+); Rhino only for JavaScript without classes or `async`/`await`; QuickJS bindings for a small native engine |
| **Python** | mini-racer (V8), PythonMonkey (SpiderMonkey) or quickjs-ng | JSPyBridge when Node.js and npm are needed; Js2Py only for ES5.1 in pure Python, with the CVE in mind |
| **Ruby** | mini_racer (V8), usually through ExecJS | quickjs.rb or mquickjs-ruby for a small engine; ExecJS with Node when npm is needed |
| **Go** | goja or Sobek (stable) | Ekuma, go-quickjs or goant for higher claimed conformance; modernc.org/quickjs for no cgo |
| **Rust** | `v8` / rusty_v8, rquickjs or mozjs | Boa, Brimstone or Nova for pure Rust |
| **PHP** | v8js (V8 via PECL) | eddmann/php-quickjs or wasm-php/quickjs for QuickJS; phasis for pure PHP (young; about 100× slower than V8 by its own statement) |
| **Lua** | Nothing mature; Skydimo-Team/Lua-QuickJS is the only modern binding (Lua 5.4 only, 7 commits) | — |
| **WebAssembly** | Javy (QuickJS) or ComponentizeJS + StarlingMonkey (SpiderMonkey) | JS² for engine-free Wasm from a strict-mode subset |

The engines are listed with status and licence in [JavaScript engines](../entities/javascript-engines.md).

## Step 4: check the claim before you rely on it

- **Conformance figures are project claims**, measured on different test262 revisions with different exclusions. Ask for the numerator, the denominator and the scope. See [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md).
- **Check the date.** Several widely cited projects were archived or superseded in 2024–2026 (STPyV8, ccxt/ast-transpiler, jsxx, Roblox/js-to-lua, PyExecJS). A recommendation from before 2025 should be re-checked.
- **Read the project's own "unsupported" list.** YantraJS's README and its `UNSUPPORTED.md` disagree; documentation drift is a named failure mode in the .NET document.

## What not to expect

- **A general JavaScript-to-target-language transpiler.** None exists as a maintained tool; see [Converter landscape](converter-landscape.md).
- **One "fastest" engine.** The .NET document puts it plainly: "Performance is workload-shaped… There is no single 'fastest' option." Prepared-script startup favours an interpreter; long compute-heavy loops favour V8.
- **`Intl` by default.** It depends on how the engine was built; several pure-language engines omit it.
- **A security boundary from an in-process binding.** See step 2, item 5.

## Related pages

- [Converter landscape](converter-landscape.md) · [Spec comparison](spec-comparison.md) · [Spec currency](spec-currency.md)
- [JavaScript to C++ and C#: the conversion path](js-to-cpp-csharp-path.md) — what each route does with values, objects, closures, memory and async.
- [Embedded engines](../concepts/embedded-engines.md) · [AOT compilers](../concepts/aot-compilers.md) · [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md)
- [JavaScript engines](../entities/javascript-engines.md)
- Source pages: [C/C++](../sources/js-to-c-cpp.md) · [C#](../sources/js-to-csharp.md) · [Java](../sources/js-to-java.md) · [Python/Ruby](../sources/js-to-python-ruby.md) · [Go/Rust](../sources/js-to-go-rust.md) · [PHP/Lua](../sources/js-to-php-lua.md) · [WebAssembly](../sources/js-to-wasm.md)
- [Formal verification for a JavaScript-to-C++/C# converter](formal-verification-for-js-converters.md) · [Formal assurance levels](../concepts/formal-assurance-levels.md)

## Sources

- The summary and guidance sections of each converter document: [js-to-csharp.md §1, §4.4](../../raw/converters/js-to-csharp.md), [js-to-go-rust.md §1, §4.4](../../raw/converters/js-to-go-rust.md), [js-to-python-ruby.md §1, §4.2–4.3](../../raw/converters/js-to-python-ruby.md), [js-to-php-lua.md §1, §4.1](../../raw/converters/js-to-php-lua.md), [js-to-c-cpp.md §1, §4](../../raw/converters/js-to-c-cpp.md), [js-to-java.md §1, §4](../../raw/converters/js-to-java.md), [js-to-wasm.md §1, §6](../../raw/converters/js-to-wasm.md).

## Unverified

- Every conformance and performance figure behind this guide is a project claim.
- Status labels are as of 2026-12-20.
- This guide is a synthesis; it adds no project facts beyond the raw documents. Where a raw document's own recommendation and this guide differ, the raw document is the evidence.
