---
title: JavaScript to C and C++
type: source
summary: 41 entries — 20 JS/TS-to-C/C++/native tools, 17 embeddable C/C++ engines and 4 bindings; no tool emits readable C/C++ for full JavaScript.
tags: [converters, cpp, aot, transpiler, engine]
sources: [raw/converters/js-to-c-cpp.md]
updated: 2026-12-20
---

# JavaScript to C and C++

Covers implementations that take JavaScript (or TypeScript) to C, C++ or native code, and the embeddable engines written in C/C++ that C/C++ hosts use to run JavaScript. Wasm-only compilers are in [JavaScript to WebAssembly](js-to-wasm.md). The raw document has six sections and is the longest of the converter documents.

## What was found

| Group | Count | Examples |
|---|---|---|
| JS/TS → C/C++/native tools | 20 | Static Hermes, Porffor, scriptc, Perry, oseo, tslang, ts2c, JS-CMP, jspp, jsxx, NectarJS/Nerd, TypeScript2Cxx, geatsc, QuickJS `qjsc` |
| Embeddable C/C++ engines | 17 | V8, SpiderMonkey, JavaScriptCore, Hermes, ChakraCore, QuickJS, QuickJS-NG, Duktape, JerryScript, MuJS, mJS, Elk, V7, Espruino, Moddable XS, LibJS, tiny-js |
| Bindings and wrappers | 4 | rusty_v8, rquickjs, PythonMonkey, jescx |

## Which approaches dominate

1. **Typed-subset AOT compilers** are the most active group in 2026: scriptc (Vercel Labs), Perry, tslang, TypeScript2Cxx, geatsc, and the older ts2c and NectarJS/Nerd. They compile a subset and reject unsupported constructs at build time.
2. **Full-language AOT compilers that emit C, LLVM IR or native code and link a runtime**: Static Hermes (`shermes`, via C and clang/LLVM; native compilation labelled experimental; keeps an interpreter for `eval`), Porffor (JS → IR → C; alpha) and oseo (ahead-of-time native compiler using type annotations as guarded hints).
3. **Readable source-to-source transpilers** cover the smallest part of the language: ts2c (about 70% of ES3 → C89, 16-bit integer numbers), JS-CMP, jspp (C++23), jsxx (archived 2026-12-18), NectarJS/Nerd (dormant since 2022).
4. **Embedding an engine** is the only production-grade way to run arbitrary JavaScript in a C/C++ host.
5. **Bytecode serialised into C**: QuickJS's `qjsc` writes bytecode into a C file. It is the most widely deployed "JavaScript → C → native binary" pipeline, and it is not transpilation.

## What no implementation does well

- **Full ECMAScript semantics as standalone, readable C/C++ source.** Every full-language AOT compiler links a runtime (garbage collector, built-ins, Promise machinery, often an interpreter for `eval`).
- **Dynamic code.** `eval`, `new Function` and `node:vm` defeat AOT; Static Hermes embeds an interpreter, Porffor accepts only build-time-known strings, the transpilers do not support it.
- **Numbers and strings.** ECMAScript doubles and UTF-16 strings are simplified by the C/C++ transpilers (ts2c uses `int16_t`; mJS and Elk use byte strings).
- **Garbage collection and cycles**, **exceptions across the C boundary**, **the event loop and microtask ordering**, **`this` and Annex B behaviour**, and **debugging** (no source mapping from generated C/C++ to the original JavaScript).

The raw document lists nine things a new JavaScript → C++ converter would have to solve, and names the projects that are actively developed as of December 2026. The pipelines of these tools, stage by stage, are in [JavaScript to C++ and C#: the conversion path](../analyses/js-to-cpp-csharp-path.md).

## Related pages

- [JavaScript to C++ and C#: the conversion path](../analyses/js-to-cpp-csharp-path.md) — the six routes, stage by stage.
- [Converter landscape](../analyses/converter-landscape.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)
- [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [AOT compilers](../concepts/aot-compilers.md) · [Embedded engines](../concepts/embedded-engines.md)
- [JavaScript engines](../entities/javascript-engines.md) · [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md)
- [JavaScript to WebAssembly](js-to-wasm.md) — Static Hermes and Porffor also appear there.
- [Formal verification for a JavaScript-to-C++/C# converter](../analyses/formal-verification-for-js-converters.md) · [Verified source-to-source transformation](source-to-source-verification.md) · [JavaScript formal semantics](javascript-formal-semantics.md)

## Sources

- [raw/converters/js-to-c-cpp.md](../../raw/converters/js-to-c-cpp.md) — §1 summary, §2 landscape table, §3 per-implementation detail, §4 gaps, §6 unverified.

## Unverified

- Nothing was built or run; all behaviour statements come from documentation, READMEs and authors' write-ups.
- **Project claims**: Porffor's "76.8% of 1,295 popular npm packages" and "96.8% of Effect's test suite"; Perry's "97% pass rate on Node's test suite" and runtime size; Moddable XS's "better than 99% conformance"; JerryScript's "ECMAScript 2025 standard compliance is 70%".
- **JS-CMP** is undocumented: pipeline, coverage and semantics are unknown, and its Lexer submodule has conflicting licence metadata.
- **NectarJS/Nerd**: the README does not say it emits C++; that is inferred from repository files.
- **Static Hermes** GC and string internals, and the full `shermes` flag set, were not verified.
- **scriptc**: number, string and async semantics are undocumented; a "C backend" in secondary sources is absent from current docs.
