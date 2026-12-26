---
title: "JavaScript to C++ and C#: the conversion path"
type: analysis
summary: Stage by stage from JavaScript source to C, C++ or .NET output — the six routes, what each does with values, objects, closures, memory and async, and where each one stops.
tags: [converters, cpp, csharp, aot, transpiler, engine]
sources: [raw/converters/js-to-c-cpp.md, raw/converters/js-to-csharp.md, raw/javascript.md, raw/lifetime-management/javascript-lifetime-management.md, raw/lifetime-management/aot-compilers-and-dotnet-bridges.md]
updated: 2026-12-26
---

# JavaScript to C++ and C#: the conversion path

"Convert JavaScript to C++" and "convert JavaScript to C#" are not single operations. The research documents describe 41 entries for C/C++ and 26 for .NET, and they fall into six routes that differ in what comes out at the end: readable source, native code, an assembly, or nothing but a running engine. This page follows each route stage by stage. Status is as of 2026-12-20; nothing was built or run.

## What has to survive

ECMA-262 defines JavaScript's behaviour in terms that have no direct C++ or C# equivalent:

- **Values** are seven language types (clause 6.1), with Number and BigInt as the numeric types.
- **Objects** are sets of internal slots and internal methods (6.1.7.2, 10.1). Property access is `[[Get]]` and `[[Set]]` walking a prototype chain, and `Proxy` (10.5) can intercept them.
- **Control flow** is a Completion Record (6.2.4) with `[[Type]]`, `[[Value]]` and `[[Target]]`. `break`, `continue`, `return` and `throw` are all abrupt completions of the same kind.
- **Scopes** are Environment Records (9.1); closures capture mutable bindings.
- **Async** is jobs on a queue (9.5), with observable ordering.

Every route either re-implements these in the target language, ships a runtime that does, or rejects the programs that use them. [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) collects the recurring list.

## The six routes

| Route | What comes out | Representative projects | State (2026-12-20) |
|---|---|---|---|
| 1. Source-to-source to C/C++ | C or C++ source | ts2c, jsxx, JS-CMP, jspp, NectarJS/Nerd; TypeScript2Cxx and geatsc (TypeScript input) | Subsets; one archived, one dormant |
| 2. Source-to-source to C# | C# source | UnityScript2CSharp, ccxt/ast-transpiler, rollrat, vscode-ts-to-cs, sharpify, JS-to-CSharp-Converter | No maintained tool for ECMAScript |
| 3. AOT to native (typed subset or full language) | A native binary (with or without a JS runtime) | Static Hermes, Porffor, oseo (full-language + runtime); scriptc, Perry, tslang (typed subset) | Active; all experimental, alpha or early |
| 4. Bytecode in C | A C file containing bytecode | QuickJS `qjsc` | Ships with QuickJS |
| 5. AOT to .NET IL | A `.dll` plus a runtime assembly | JROC, YantraJS, Jurassic, IronJS, JScript .NET | JROC and YantraJS active |
| 6. Embed an engine | No target-language source | C++: V8, QuickJS, SpiderMonkey, JavaScriptCore, Hermes. .NET: Jint, ClearScript, NodeApi, ScriptBox | The production answer |

## The stages every route passes through

| Stage | What is decided | On the C/C++ routes | On the .NET routes |
|---|---|---|---|
| 1. Parse | Which parser, and how much of the language it accepts | Kataw (ts2c), swc (jsxx), Hermes's own (Static Hermes), the TypeScript parser (scriptc, geatsc), SWC (Perry), a compiler written in JavaScript (Porffor) | Acornima (Jint, JROC), its own parser and scanner (YantraJS), the TypeScript compiler (ccxt/ast-transpiler) |
| 2. Types (optional) | Whether the input must be typed | TypeScript checker (scriptc, geatsc), Flow or TypeScript syntax and type inference (Static Hermes), annotations as guarded hints (oseo) | Type checker (ccxt/ast-transpiler); JROC infers where it can prove a variable's type stable |
| 3. IR | What the middle representation is | None, a direct AST pass (ts2c, jsxx); SSA IR (Static Hermes); typed IR (scriptc, geatsc); an IR in JavaScript (Porffor) | HIR then LIR (JROC); expression trees (YantraJS) |
| 4. Lowering | How values, objects, closures, control flow and async are represented | The step where the routes diverge most (see the table below) | Same |
| 5. Emit | What text or bytes are produced | C89, C++, C, LLVM IR | C# source, IL |
| 6. Runtime | What has to be linked in | Nothing (ts2c), a header-only library (TypeScript2Cxx), a static library (jspp), an engine runtime (Static Hermes), a precompiled C runtime (scriptc) | `JavaScriptRuntime.dll` (JROC); the CLR plus JavaScript value classes (YantraJS, Jurassic) |
| 7. Build | Who compiles the result | The host C or C++ compiler, or an LLVM helper | The CLR, through `dotnet` or an MSBuild step |

## Route 1: JavaScript → C or C++ source

Pipeline: source → parser → AST or CST → C/C++ text → host compiler. No engine is involved; the generated code has to be complete on its own or against a small library.

| Project | Parser → middle | Output | Value and object model | Memory | Status |
|---|---|---|---|---|---|
| ts2c | Kataw CST → direct emission | C89 | Numbers are `int16_t`; an object literal becomes a C `struct` | `malloc` and `free`; no GC or runtime library | Active; about 70% of ES3 |
| jsxx | swc → one AST pass; type checking and scoping deferred to the C++ compiler | C++ | `JSValue` is a `std::variant`; objects are ordered key/value vectors; every operator is a runtime type check | `shared_ptr`; cycles leak | Archived 2026-12-18 |
| JS-CMP | Its own lexer and parser (inferred) | C++ plus its own runtime classes | Not documented | Not documented | Low activity |
| jspp | Not documented | C++23 against `libjspp.a` | NaN-boxed 64-bit values; classes and a prototype chain are claimed | Not documented | Experimental; 2 stars |
| NectarJS / Nerd | A JavaScript compiler that fills C++ templates | C++ against `nerdcore` | Not documented beyond "No Garbage Collector" | No GC | Dormant since 2022 |
| TypeScript2Cxx (TypeScript) | Not documented | One `.h`/`.cpp` pair per module against header-only `cpplib` | `cpplib` supplies `any`, `string`, `number`, `object`, `array` and JS-flavoured operators | Not documented | Active |
| geatsc (TypeScript) | TypeScript compiler → typed IR | C++ with no engine | Classes become structs and numbers become native numeric types; no boxing | Not documented | Active |

Where the projects are documented, the limits are the same. ts2c supports no `eval`, `prototype`, `Math` or `Date`, and 17% of built-in objects. jsxx has no full prototype chain and does not discuss `eval`. jspp has no module system yet. None of the tools that take JavaScript documents Node.js API support; geatsc, which takes TypeScript, is the one with a Node.js compatibility plugin. None documents a cycle-collecting garbage collector: ts2c uses `malloc` and `free`, jsxx's `shared_ptr` leaks cycles, Nerd's README says "No Garbage Collector", and jspp, TypeScript2Cxx and geatsc do not describe memory management at all. jsxx's author, who deferred typing to the C++ compiler, concluded the approach was "a dead end" because every operator became a chain of type checks.

## Route 2: JavaScript → C# source

There is no maintained tool that takes ECMAScript and emits C# source. What exists:

| Project | Input | What it does | Status |
|---|---|---|---|
| UnityScript2CSharp | UnityScript, Unity's statically typed JavaScript dialect | Converts to C#; aimed "at common features rather than complete syntax coverage" | The only production-grade tool in the family; last commit 2022-01-17 |
| ccxt/ast-transpiler | TypeScript | TypeScript AST and type checker → C#, PHP, Python, Go, Java, Rust, C++ | Archived 2026-12-15 |
| rollrat/typescript-to-csharp-transpiler | TypeScript | Babel TypeScript plugin → restricted intermediate form → C# | Dormant since 2022 |
| vscode-ts-to-cs | TypeScript declarations | Interfaces and classes → C# classes; no statements | 25 commits |
| sharpify | A JavaScript subset | "Javascript to C# Transpiler" with a one-line README | 6 commits, 2015 |
| JS-to-CSharp-Converter | Snippets | A browser demo | 16 commits |
| JScript .NET | The JScript .NET dialect | Microsoft's historical compiler for .NET Framework 2 and 4 | Discontinued; versions 7.0 (2002) to 10.0 (2010) |

The pattern is the lesson. UnityScript2CSharp is the only one that ever worked in production, and it could work because its input already had static types and a C#-like object model, so ECMAScript's dynamic semantics never had to be translated. The TypeScript tools inherit the same advantage and the same limit: ccxt/ast-transpiler's README warns that without types the output can be invalid, and lists C#-specific problems (a name cannot be rebound to a different type, numbers map to `object`, JSON objects need dictionary and list approximations, static targets need runtime helper methods). AI translation services also appear in the raw document; they are not compilers and publish no conformance.

## Route 3: full-language AOT to native code

Pipeline: source → parser → IR → C or LLVM IR → native code, always linked against a runtime that provides garbage collection, built-ins and Promises.

| Project | Pipeline | What it links | Dynamic code | Status |
|---|---|---|---|---|
| Static Hermes | Hermes parser → SSA IR with type inference → C (`-emit-c`) → clang/LLVM, or Emscripten for Wasm | Hermes runtime libraries, statically | `eval` and `new Function` through an embedded interpreter; `eval` sees globals only | Active; native compilation experimental |
| Porffor | A compiler written in JavaScript (parse, semantic, IR, codegen, render) → C → the host C compiler (clang, cc, tcc; Zig for static and cross builds) | Its own runtime | Only code strings known at build time | Active; alpha |
| scriptc | TypeScript parser and type checker → typed IR → LLVM IR → an LLVM 22 helper → runtime pack | A precompiled C runtime | Not documented | Active; experimental |
| Perry | SWC → LLVM | A runtime with a generational GC, once the program needs it | Not documented | Active |
| oseo | Every function compiled ahead of time: a generic path plus specialised paths behind runtime guards | Its own runtime | No interpreter or JIT | Active; early |
| tslang (TypeScript) | TypeScript → LLVM/MLIR; no C stage | One of four heap modes (Boehm GC, reference counting, none, inferred ownership) | Not documented | Active |

Three details show how the route handles JavaScript's dynamism:

- Static Hermes's typed mode accepts Flow syntax and, partially, TypeScript. Annotations are "not trusted at runtime", so the compiler inserts checks.
- scriptc accepts JavaScript only when the TypeScript checker can check it (`// @ts-check` or `checkJs`). Values whose type is known only at runtime are "checked values"; functions that operate on them fall into a "dynamic tier", and `--fail-on=dynamic` turns that into a build error.
- oseo uses TypeScript and JSDoc annotations only to choose specialisations. It does not type-check, and every assumption stays behind a runtime guard.

The raw document's summary of the C stage: Static Hermes and Porffor both emit C and rely on an existing C toolchain, which "avoids writing a machine-code backend". scriptc, Perry and tslang go straight to LLVM.

## Route 4: bytecode in C

`qjsc`, which ships with QuickJS, compiles scripts or modules to QuickJS bytecode and writes that bytecode into a C source file (`-c` for bytecode only, `-e` to add `main()`). The system C compiler then builds it with the QuickJS libraries. The output is not translated code and does not implement the program's logic. The bytecode is tied to a QuickJS version, and the documentation calls it unsafe for untrusted input. It is nonetheless the most robust "JavaScript → C → binary" path in the C/C++ document.

## Route 5: JavaScript → .NET IL

Everything that "compiles JavaScript to .NET" emits IL and ships a runtime; none emits C# source.

**JROC** is the most transparent about how it works. Acornima parses; method bodies go through a two-phase pipeline, AST → HIR → LIR → IL. The mapping from JavaScript to .NET is explicit:

| JavaScript | .NET |
|---|---|
| A module | A `Modules.<ModuleId>` type with a static `__js_module_init__` |
| A lexical scope | A nested "scope-as-class" reference type whose variables are fields |
| A function declaration | A nested type with `__js_call__(object[] scopes, ...)`; closures use a "scopes ABI" |
| A value | A boxed CLR `object`: `undefined` is CLR `null`, `null` is `JavaScriptRuntime.JsNull.Null`, numbers are usually `double`, and some variables are unboxed where inference proves them stable |
| Property access | Early-bound IL by default; late-bound runtime helpers when the program can observe prototype mutation |
| `eval` | Rejected at validation with a compile-time diagnostic |

The output is a `.dll`, a `.runtimeconfig.json` and `JavaScriptRuntime.dll`. `Jroc.SDK` runs the compiler during `dotnet build` and generates typed `Import`/`Run` APIs so C# can call the exports. The project reports 96.82% (46,708 / 48,241) of its pinned test262 corpus, with `eval` at 0 of 347 and Annex B at 56.63%.

**YantraJS** uses its own parser and scanner, builds `YExpression` expression trees, and compiles them to IL in memory (a `DynamicMethod`) or into an assembly. Values derive from `JSValue`; functions are delegates taking an `Arguments` struct that carries `This` and `NewTarget`; CLR objects are wrapped in a `ClrProxy`. It is strict-mode only, and its README and `UNSUPPORTED.md` disagree about generators and `async`/`await`.

**Jurassic** compiles to CIL with lightweight code generation and is complete for ES3/ES5 with partial ES6; it has no generators, arrow functions, destructuring or rest/spread. **Okojo** is a register bytecode VM rather than an IL compiler, and excludes direct `eval`, `with` and legacy behaviour by design.

## Route 6: embed an engine instead

The production answer on both targets is not to convert.

**In a C++ host**, the engine is linked in and driven through its API:

| Engine | Model | Notes |
|---|---|---|
| V8 | An isolate (a VM with its own heap), contexts, handles | C++ API; a large build with ICU data |
| QuickJS | `JSRuntime` (object heap) and `JSContext` (realm); refcounted `JSValue` with cycle removal | Memory limit, stack limit and interrupt handler; no JIT |
| SpiderMonkey | A `JSContext` and a global object; C++-held values must be rooted | The `JSNative` callback signature is marked obsolescent |
| JavaScriptCore | C API; `JSValueRef` handles protected with `JSValueProtect` | Ships with WebKit |
| Hermes | JSI: `jsi::Runtime`, `jsi::HostObject`, `drainMicrotasks` | The same repository as Static Hermes |

**In a .NET host**, the choice is between a managed interpreter, a native engine and a bridge:

| Option | Model | Notes |
|---|---|---|
| Jint | Acornima parses; a tree-walking interpreter executes prepared syntax trees in-process | No native dependency; reports 99.9% (102,585 / 102,692) of its pinned corpus; "not an operating-system security boundary" |
| ClearScript | Native V8 in-process | Every interaction is marshalled across the managed/native boundary |
| Microsoft.JavaScript.NodeApi | Node-API; a Node.js runtime hosted in-process | Public Preview |
| ScriptBox | QuickJS compiled to WebAssembly, in-process | A JSON-only boundary that rejects functions, `BigInt`, symbols and class instances; an opt-in API surface |
| Edge.js | Node.js and .NET in one process | JSON-serialisable values |
| Jering.Javascript.NodeJS | Node.js out of process, over HTTP | Node.js must be installed |
| JavaScriptEngineSwitcher | A facade over several engines | Exposes only `Undefined`, `Boolean`, `Int32`, `Double` and `String` |

## The same semantic item, on both targets

| Item | C/C++ routes | .NET routes |
|---|---|---|
| Numbers | `int16_t` (ts2c); `double` in a variant (jsxx); NaN-boxing (jspp); unboxed `f64` where inference allows (Static Hermes); native numeric types from TypeScript (geatsc) | `double` in a boxed `object`, with `int32` locals where inference proves them (JROC); `JSNumber` (YantraJS); numbers cross only as `int` or `double` (Jurassic) |
| Strings | C string constants (ts2c); `std::string` (jsxx) | CLR `string` (JROC); the raw document still lists UTF-16 code-unit indexing and lone surrogates among the things C# cannot take naively |
| Objects and prototypes | A `struct` with no prototype chain (ts2c); ordered vectors with string lookup (jsxx); structs from classes (geatsc); a claimed prototype chain (jspp) | Early-bound IL with a late-bound fallback (JROC); `JSValue` and `ClrProxy` (YantraJS); `ObjectInstance` (Jurassic) |
| Closures and `this` | `thisArg` passed to every function (jsxx); explicit captures (Static Hermes, scriptc) | Scope-as-class types and a scopes ABI (JROC); `This` and `NewTarget` in an `Arguments` struct (YantraJS) |
| Memory | Manual (ts2c); reference counting that leaks cycles (jsxx); a GC (Static Hermes, Perry; scriptc uses reference counting plus a cycle collector); undocumented (jspp, TypeScript2Cxx, geatsc) | The CLR's GC |
| Exceptions | C has none; `try` nesting is capped at 10 (ts2c); partial (jsxx) | CLR exceptions; a thrown value need not be an `Error` |
| Async | C++20 coroutines (jspp; jsxx for generators only); a Promise polyfill with documented deviations and `drainMicrotasks` (Static Hermes) | The CLR has no resumable functions, so generators and `async`/`await` are lowered to state machines; YantraJS's `UNSUPPORTED.md` cites this |
| `eval` | Not supported (transpilers); an embedded interpreter (Static Hermes); build-time strings only (Porffor) | Rejected (JROC); excluded (Okojo); supported (Jint) |
| Modules and Node.js | No Node modules (Static Hermes); 28 of 50 core modules by its own count (Porffor); partial npm (scriptc); a Node.js compatibility plugin (geatsc) | Module code at 100% and dynamic import at 99.89% on test262; npm packages by `--moduleid` (JROC) |
| Regular expressions and `Intl` | Regex literals are partial (ts2c) | Not `System.Text.RegularExpressions`; Okojo has its own backtracking engine. `Intl` is embedded in Jint, lacks `DateTimeFormat` in YantraJS, and is outside JROC's test262 scope |

## Where each route stops

| Route | Stops at |
|---|---|
| Source-to-source, C/C++ | Modern language features. ts2c covers about 70% of ES3 with 17% of built-ins; jsxx's author calls its subset "minuscule"; jspp has no module system yet |
| Source-to-source, C# | ECMAScript itself. The tools that worked took statically typed input |
| Full-language AOT | `eval` and a finished implementation. Static Hermes needs an embedded interpreter for `eval`, Porffor accepts only build-time strings, and oseo has no interpreter. Native compilation is experimental (Static Hermes) or alpha (Porffor) |
| Bytecode in C | Portability: the bytecode is version-specific |
| AOT to IL | `eval` (JROC, Okojo), Annex B (JROC at 56.63%), and a runtime dependency that is not C# source |
| Embedding | No target-language source at all; on .NET, either a native dependency (ClearScript, NodeApi) or a managed interpreter (Jint) |

## Which route to take

- **Run existing JavaScript in a C++ or .NET program**: embed (route 6).
- **Ship a native binary from typed code**: a typed-subset AOT compiler such as scriptc, Perry, tslang or geatsc (route 3).
- **Ship a native binary from arbitrary JavaScript**: Static Hermes or Porffor, accepting a bundled runtime and no `eval` (route 3).
- **Call a JavaScript library from C# without rewriting it**: JROC (route 5).
- **Get readable C++ or C# source**: no maintained tool; the raw C# document's advice is manual porting or LLM-assisted translation with review.

[Choosing a JavaScript converter](choosing-a-js-converter.md) covers the other targets the same way.

## Update (2026-12-26): the memory column

The lifetime series read the memory management of several projects in the tables above from their sources, as of 2026-12-26.

- **TypeScript2Cxx** emits `std::shared_ptr` for class instances, and its support library defines objects, arrays and functions as shared pointers. Its README makes no statement on cycles or collection, which is what "undocumented" above refers to, and no cycle handling appears in the lines that were read.
- **Static Hermes** uses the Hades collector with precise roots: each compiled function owns an `SHLocals` record that the runtime links into its root list.
- **Porffor** (alpha-28) carries its own non-moving generational collector with a conservative stack scan in its C output.
- **tslang**'s four heap modes are the Boehm collector (the default), reference counting that by its own documentation "does not collect reference cycles", no freeing, and an ownership mode in development.
- **Jint, Jurassic and YantraJS** all leave script objects to the CLR collector; none ships a second one.
- **Bridges between a JavaScript heap and the CLR** (ClearScript, Blazor interop, `[JSImport]`/`[JSExport]`, node-api-dotnet) hold objects of the other side through a handle table and proxies. That a cycle crossing the two heaps is not reclaimed is the series' inference; no vendor states it.

Which strategy each target invites, and what the measurements say, is on [Lifetime strategy for a JavaScript compiler](lifetime-strategy-for-a-js-compiler.md). The source page is [JavaScript lifetime management for compilers](../sources/javascript-lifetime-management.md).

## Related pages

- [Lifetime strategy for a JavaScript compiler](lifetime-strategy-for-a-js-compiler.md) — the memory side of these routes, target by target.
- [Converter landscape](converter-landscape.md) · [Choosing a JavaScript converter](choosing-a-js-converter.md) · [Spec comparison](spec-comparison.md) · [Spec currency](spec-currency.md)
- [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [AOT compilers](../concepts/aot-compilers.md) · [Embedded engines](../concepts/embedded-engines.md) · [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md)
- [JavaScript engines](../entities/javascript-engines.md) · [ECMAScript specification](../sources/ecmascript-spec.md)
- Source pages: [C/C++](../sources/js-to-c-cpp.md) · [C#](../sources/js-to-csharp.md)
- [Formal verification for a JavaScript-to-C++/C# converter](formal-verification-for-js-converters.md) — what a formal guarantee would take for these routes. · [Formal assurance levels](../concepts/formal-assurance-levels.md)

## Sources

- [raw/converters/js-to-c-cpp.md](../../raw/converters/js-to-c-cpp.md) — §1 summary, §2 landscape, §3.1–3.13 and §3.25–3.27 per-implementation detail, §4 gaps, §6 unverified.
- [raw/converters/js-to-csharp.md](../../raw/converters/js-to-csharp.md) — §1 summary, §2 landscape, §3.1–3.11 detail, §4 gaps and guidance, §6 unverified.
- [raw/javascript.md](../../raw/javascript.md) — §3.3–3.4 (clauses 6–10), §4.3–4.5 (Completion Records, specification types, internal slots).
- [raw/lifetime-management/aot-compilers-and-dotnet-bridges.md](../../raw/lifetime-management/aot-compilers-and-dotnet-bridges.md) — key questions 1, 3 and 4; [raw/lifetime-management/javascript-lifetime-management.md](../../raw/lifetime-management/javascript-lifetime-management.md) — section "Compilers borrow the host collector where one exists; without one, full-JavaScript projects ended up tracing" (the 2026-12-26 update).

## Unverified

- Nothing was built or run. Every conformance, coverage and performance figure is a project claim: ts2c's 70% of ES3, JROC's 96.82%, Jint's 99.9%, Porffor's 28 of 50 Node modules, Perry's 97% of Node's test suite.
- Status labels are as of 2026-12-20.
- JS-CMP's pipeline and NectarJS/Nerd's C++ emission are inferred from repository files. jsxx's details come from its author's blog post. Memory management is undocumented for jspp and geatsc; for TypeScript2Cxx see the 2026-12-26 update, which read only its README and part of one support header.
- Static Hermes's string internals were not verified; its collector was read for the 2026-12-26 update, from headers and internal documents only. scriptc's number, string, exception and async handling is not summarised in its documentation.
