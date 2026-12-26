---
title: Why JavaScript-to-X is hard
type: concept
summary: The same list of JavaScript semantics recurs as the reason in every converter document: values, strings, prototypes, closures, exceptions, the job queue, garbage collection, eval and regular expressions.
tags: [converters, javascript, engine, aot, transpiler]
sources: [raw/converters/js-to-c-cpp.md, raw/converters/js-to-csharp.md, raw/converters/js-to-java.md, raw/converters/js-to-python-ruby.md, raw/converters/js-to-go-rust.md, raw/converters/js-to-php-lua.md, raw/converters/js-to-wasm.md, raw/javascript.md, raw/lifetime-management/javascript-lifetime-management.md]
updated: 2026-12-26
---

# Why JavaScript-to-X is hard

Every one of the seven converter documents ends with a section on what a new converter would have to solve. The lists are nearly the same, because the difficulty is not the target language. It is that JavaScript's semantics are defined by a runtime, and that runtime has to exist somewhere after the conversion.

This page collects the recurring items. It is the "why" behind the finding in [Converter landscape](../analyses/converter-landscape.md) that no maintained tool produces idiomatic target-language source from modern JavaScript.

## The recurring list

| Item | The JavaScript semantics | What it looks like in a target language |
|---|---|---|
| **Numbers** | One numeric type: an IEEE-754 double, with `-0`, `NaN`, `±Infinity`, 32-bit integer coercion in bitwise operators, and `BigInt` for arbitrary precision | Every host separates integers and floats (Python, Ruby, PHP, Lua 5.3+, Java, Go, Rust); ts2c uses `int16_t` and has no floats; Nashorn and GaltaJS box numbers as `Integer`/`Long`/`Double`; no Python or Ruby wrapper documents `NaN`, `-0` or integers beyond 2^53 |
| **Strings** | Sequences of UTF-16 code units, with code-unit `.length` and indexing, and legal lone surrogates | Go, Rust, PHP and Lua strings are UTF-8 or bytes; goja's `JSON.parse` mishandles `\uD800`; mJS and Elk use byte strings (`'ы'.length === 2`); MuJS uses NUL-terminated CESU-8; Wasm's boundary is UTF-8 |
| **Objects and prototypes** | Prototype chains, property descriptors, getters and setters, symbol keys, enumeration order, `Proxy`, `Reflect` | No host has them. JROC stays early-bound where prototype changes cannot be observed and falls back to runtime helpers where they can; GaltaJS maps objects to its own `JSObject`; Lua metatables can model prototypes but per-property attributes need side tables |
| **Closures and `this`** | Closures capture mutable bindings; `var` hoisting; `let`/`const` temporal dead zone; `this` binding rules; `arguments`; `new.target` | Java lambdas capture effectively final values; PHP closures capture by value unless `use (&$x)` is used; Rust ownership makes cyclic object graphs hard; jsxx passes `thisArg` explicitly |
| **Garbage collection** | Tracing, cycle-collecting GC; `WeakRef` and `FinalizationRegistry` | C and C++ have none: outputs leak cycles (`shared_ptr`), use manual `malloc`/`free`, or ship a GC; cross-language cycles between a JS object and a host object are "the classic leak hazard" in the Python and Ruby bindings; Wasm converters choose among Wasm GC, the engine's GC, or a linear-memory GC |
| **Exceptions** | `throw` of any value; `try`/`catch`/`finally` | PHP exceptions must be `Throwable`; Lua has no try/catch (`pcall`/`xpcall`); C has none (MuJS uses `longjmp`, ts2c caps `try` nesting at 10); Java has no uniform model across the bindings |
| **Async and the event loop** | Run-to-completion, a microtask queue for Promises, timers, generators, `async`/`await` with observable ordering | PHP has no event loop; QuickJS does not drain promise jobs after synchronous evaluation (quickjs.rb needs `drain_jobs!`); jspp and jsxx use C++20 coroutines; Monflabs Nashorn and GaltaJS run generators on virtual threads; Wasm needs the component model's async, JSPI or stack switching, none of them finished core features |
| **`eval` and dynamic code** | `eval`, `new Function`, `with`, dynamic `require` | The line every AOT project draws: Static Hermes embeds an interpreter, Porffor accepts only build-time-known strings, JROC and Okojo reject it, JS² falls back to a separate interpreter provider, the transpilers do not support it |
| **Regular expressions** | Backtracking semantics with flags `y`, `u`, `v`, `d`, `s`, named groups, lookbehind, Annex B legacy syntax | Not Go's RE2 or Rust's `regex` (linear time); not Lua patterns; close to PCRE but not identical; goja and Sobek use regexp2; Okojo built a spec-compatible backtracking engine |
| **Modules** | ES modules with live bindings, cycles, top-level `await`, dynamic `import()`, `import.meta`; CommonJS `require` | Every host needs a loader and resolver; goja has no native ESM; JROC reports module code at 100% and dynamic import at 99.89% |
| **`Intl` and `Temporal`** | ECMA-402 internationalisation and the Temporal date API | A data problem (CLDR, ICU, tzdata) as much as an engine problem; the most common hole in the Java, Go, Rust and PHP options |
| **Interop** | Calling host objects from JavaScript and JavaScript objects from the host, with identity, lifetimes and a security boundary | Reflection-based in .NET (Jint `AllowClr`, ClearScript host objects); explicit handles in V8 bindings (`close()`, `release()`); two heaps and two threading models in every native binding |
| **Code-size limits** | No limit | The JVM caps methods and constant pools at 64K and does not JIT methods over 8000 bytes; GaltaJS documents four kinds of code splitting for this reason |

## The two contracts a converter can pick

Every converter document arrives at the same fork:

1. **A typed subset.** Require types (TypeScript, Flow, JSDoc), reject or box the rest, and special-case hot code. This is what scriptc, Perry, tslang, TypeScript2Cxx and geatsc do. How much of a real program compiles is program-dependent — scriptc ships a `coverage` command for that reason.
2. **A full-language AOT compiler relying on a runtime or managed GC target.** Accept arbitrary JavaScript and either bundle a C/native runtime (Static Hermes, Porffor, oseo), emit managed IL/bytecode/Java against a runtime library (JROC, Rhino's `jsc`, GaltaJS), or target WasmGC with an interpreter fallback only for dynamic `eval` (JS²). That is most of an engine.

The raw C++ document puts the middle path plainly: mixing the two without a dynamic tier "either fails on real code or gives up performance". jsxx's author, who deferred typing to the C++ compiler and got a runtime where every operator is a chain of type checks, called the approach "a dead end".

## Why this matters for the specs

The language specifications explain the difficulty from the other side. [ECMA-262](../sources/ecmascript-spec.md) defines an object as a set of internal slots and methods, defines control flow through Completion Records, defines a job queue and a memory model, and defines hosts as the suppliers of everything else. A converter that emits C#, C++ or Java source is choosing to re-implement all of it, or to give up part of the language.

## Update (2026-12-26): the standard does not require garbage collection

The lifetime series narrows the garbage-collection row of the table above. ECMA-262 does not require collection: its §9.9.1 gives no guarantee that any object is ever reclaimed, and collection is visible to a program only through `WeakRef` and `FinalizationRegistry`. A converter therefore does not have to reproduce a collector. For a subset that excludes those two features it may never free, count references or trace, and no program can tell the difference except by running out of memory, which already differs from engine to engine.

What a converter does have to reproduce is scope behaviour that looks like lifetime and is not: closures capture bindings, and `for (let …)` gives each iteration its own binding. Cycles that cross two heaps stay a leak hazard in every bridge the series examined `[inference]`.

Details are on [JavaScript lifetime management for compilers](../sources/javascript-lifetime-management.md) and [Lifetime strategy for a JavaScript compiler](../analyses/lifetime-strategy-for-a-js-compiler.md).

## Related pages

- [Lifetime strategy for a JavaScript compiler](../analyses/lifetime-strategy-for-a-js-compiler.md) — what the garbage-collection item leaves free, and what it fixes.
- [Converter landscape](../analyses/converter-landscape.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)
- [AOT compilers](aot-compilers.md) · [Embedded engines](embedded-engines.md) · [Test262 and conformance claims](test262-and-conformance-claims.md)
- [ECMAScript specification](../sources/ecmascript-spec.md) — where these semantics are defined.
- [JavaScript to C++ and C#: the conversion path](../analyses/js-to-cpp-csharp-path.md) — how each route handles the items above.
- [Mechanised semantics](mechanised-semantics.md) — which of these items has a mechanised treatment. · [Formal assurance levels](formal-assurance-levels.md)

## Sources

- [raw/converters/js-to-c-cpp.md §4.1–4.3](../../raw/converters/js-to-c-cpp.md) · [raw/converters/js-to-csharp.md §4.3](../../raw/converters/js-to-csharp.md) · [raw/converters/js-to-java.md §4.3](../../raw/converters/js-to-java.md) · [raw/converters/js-to-python-ruby.md §4.2, §4.4](../../raw/converters/js-to-python-ruby.md) · [raw/converters/js-to-go-rust.md §4.2–4.3](../../raw/converters/js-to-go-rust.md) · [raw/converters/js-to-php-lua.md §4.2–4.3](../../raw/converters/js-to-php-lua.md) · [raw/converters/js-to-wasm.md §6](../../raw/converters/js-to-wasm.md).
- [raw/javascript.md §3–4](../../raw/javascript.md) — internal slots, completion records, jobs, hosts.
- [raw/lifetime-management/javascript-lifetime-management.md](../../raw/lifetime-management/javascript-lifetime-management.md) — sections "ECMA-262 sets a floor on what stays alive and no ceiling on what is kept" and "Every .NET bridge leaks cross-heap cycles unless someone disposes" (the 2026-12-26 update).

## Unverified

- Specific figures quoted here are project claims (for example JROC's 100% module and 99.89% dynamic-import pass rates).
- Items marked "[analysis]" or "[inference]" in the raw PHP/Lua and Go/Rust documents are the researchers' reasoning, not project documentation.
- In the 2026-12-26 update, the statement that cycles crossing two heaps leak in the bridges examined is the lifetime series' inference; no vendor states it.
