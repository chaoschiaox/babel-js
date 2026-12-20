# JavaScript-to-C# Converters and JavaScript on .NET

*Research snapshot: 20 December 2026. Every version number, date and status below was taken from a page fetched on that date (project READMEs, NuGet pages, GitHub release/commit feeds, docs). Claims made by a project are labelled as claims; things this research could not confirm are collected in the final section.*

Scope of this document: implementations that take JavaScript (or a JavaScript-derived language such as UnityScript or TypeScript) as input and produce C# source or .NET assemblies, and implementations that run JavaScript inside a .NET process. The reverse direction (C# to JavaScript) is covered briefly at the end of Section 3 so that it is not confused with JavaScript-to-C# conversion.

---

## 1. Summary

**How many implementations.** This document covers **26 implementations in scope**, discovered through web searches and then verified against primary sources, plus **8 reverse-direction tools** listed separately for contrast:

| Category | Count | Projects |
|---|---:|---|
| Source-to-source or JavaScript-derived-to-C# source emitters | 6 | UnityScript2CSharp, ccxt/ast-transpiler, rollrat/typescript-to-csharp-transpiler, vscode-ts-to-cs, sharpify, JS-to-CSharp-Converter |
| JavaScript (or JS-dialect)-to-.NET-IL compilers | 5 | JROC (formerly js2il), YantraJS, Jurassic, IronJS, JScript .NET (historical Microsoft compiler) |
| Managed interpreters, bytecode VMs and .NET/Mono engines | 5 | Jint, NiL.JS, Okojo, EcmaScript.Net, RemObjects Script |
| Native engine bindings and Node.js bridges | 9 | ClearScript, Microsoft.JavaScript.NodeApi, Javascript.Net, V8.NET, QuickJS.NET, QuickJSharp, ScriptBox, Edge.js (edge-js), Jering.Javascript.NodeJS |
| Engine-switcher facade | 1 | JavaScriptEngineSwitcher |

**Which approach dominates.** Running JavaScript through an embedded engine or IL compiler, not translating it to C# source. Twenty of the 26 projects are engines, compilers-to-IL, bindings, bridges or a facade over engines. Of the 6 projects that emit C# source, only one was ever production-grade - Unity's UnityScript2CSharp - and it converts UnityScript, a statically typed JavaScript *dialect*, not ECMAScript, and has had no commits since January 2022. The rest are two TypeScript-oriented experiments, a VS Code type-declaration converter, a six-commit 2015 repository, and a browser demo (while Microsoft's discontinued JScript .NET compiled its dialect to .NET Framework 2/4 assemblies rather than C# source). There is **no maintained, general-purpose ECMAScript-to-C# source transpiler**.

**The honest state of the art.** Real-world JavaScript does run on .NET, but through engines:

- **Most complete managed option: Jint.** A pure-.NET tree-walking interpreter with no native dependencies. Its README reports **99.9% (102,585 / 102,692)** on a pinned test262 + ECMA-402 corpus (107 cases skipped), with `Intl` and `Temporal` implemented, and it is under active development (NuGet 4.18.2 published 2026-11-30; commit on 2026-12-19).
- **Full V8 semantics when a native dependency is acceptable: ClearScript** (binds V8; NuGet 7.5.1.1, 2026-09-04; V8 on Windows/Linux/macOS plus Windows-only JScript/VBScript) and **Microsoft.JavaScript.NodeApi** (hosts Node.js in-process or loads .NET into Node.js via Node-API; Public Preview; 0.9.47, 2026-12-03).
- **Managed compilers to .NET IL** exist and are active (JROC, YantraJS) or semi-dormant (Jurassic). They emit assemblies, not C# source. The most transparent about conformance is JROC: **96.82% (46,708 / 48,241)** of its pinned test262 corpus, with `eval` deliberately unsupported (0/347 `eval-code` tests). Jurassic is complete for ES3/ES5 but its ES6 support is partial and its feature table has not been updated since v3.1. Okojo is a new experimental bytecode VM (0.1.2-preview.1, 2026-04-18) claiming 100% of a "baseline" test262 subset excluding legacy, direct `eval` and `with`.
- **What "JavaScript-to-C#" usually means in practice** is either (a) "run my JS inside a .NET app" - solved by the engines and bindings above - or (b) "translate this JS library into maintainable C# source" - for which no serious maintained tool exists. LLM-based web services (for example CodeConvert.ai) will translate snippets, but they are not compilers and publish no semantics or conformance.

---

## 2. Landscape table

### 2.1 Implementations in scope

Status column: latest release and/or commit date, with where it was verified. "Commit" dates come from each repository's GitHub Atom commit feed, fetched 2026-12-20. "NuGet" dates come from the package page.

| Name | Approach | Input | Output | Licence | Status (verified source) | URL |
|---|---|---|---|---|---|---|
| **Jint** | Managed interpreter (tree-walking) | Modern ECMAScript incl. modules, promises, async functions, generators, `Intl`, `Temporal` (project README); test262+ECMA-402 99.9% claim | In-process execution; no generated artifact | BSD-2-Clause | Active. v4.18.2 on NuGet 2026-11-30; commit 2026-12-19; README says Jint 5 is in development on `main` | https://github.com/sebastienros/jint |
| **Jurassic** | Compiler to .NET IL (CIL) | ES3/ES5 complete; ES6 partial (README table "correct as of version 3.1") | In-memory IL, run in-process | MIT | Low activity. v3.2.9 on NuGet 2025-02-04; last commit 2025-02-04 | https://github.com/paulbartrum/jurassic |
| **NiL.JS** | Managed interpreter with an optimizing pass over its syntax tree (description from Jint's engine-comparison doc) | "ECMAScript 6.0 (ES2015)" (README claim) | In-process | BSD-3-Clause | Active. 2.6.1725 on NuGet 2026-10-31; last commit 2026-11-22 | https://github.com/nilproject/NiL.JS |
| **YantraJS** | Managed compiler emitting .NET IL | ES5 + many ES6 features; strict mode only (README claim); no test262 figures published | IL (DynamicMethod or saved assembly) | Apache-2.0 | Active. v1.2.515 on NuGet 2026-12-01 (release feed 2026-12-04); last commit 2026-12-01 ("async in progress") | https://github.com/yantrajs/yantra |
| **Okojo** | Managed bytecode VM (register VM) | Modern ECMAScript; README claims 100% of a "baseline" test262 subset excluding legacy, direct `eval` and `with` | In-process | MIT | Prerelease, active. 0.1.2-preview.1 on NuGet 2026-04-18; last commit 2026-11-19 | https://github.com/akeit0/okojo |
| **JROC** (repo `tomacox74/js2il`; earlier package `js2il`) | AOT compiler: JS → .NET IL assemblies | "targets ECMAScript 2025"; test262 96.82% (46,708/48,241) per project docs; `eval` unsupported | `.dll` + `JavaScriptRuntime.dll` | Apache-2.0 | Active. `jroc` 0.12.41 on NuGet 2026-12-02; last commit 2026-12-16 | https://github.com/tomacox74/js2il |
| **ClearScript** | Native binding to V8 (plus Windows JScript/VBScript) | V8's ECMAScript support (bundled V8 version not stated on README; exact version unverified) | In-process native V8 | MIT | Active. 7.5.1.1 on NuGet 2026-09-04; last commit 2026-11-11 | https://github.com/ClearFoundry/ClearScript |
| **Microsoft.JavaScript.NodeApi** (`node-api-dotnet`) | Native binding via Node-API; hosts Node.js in-process or loads .NET into Node.js | Node.js's JavaScript engine (V8 in Node.js; Node-API-compatible runtimes such as Deno) | In-process, both directions | MIT | Active, "Public Preview". 0.9.47 on NuGet 2026-12-03; last commit 2026-12-10 | https://github.com/microsoft/node-api-dotnet |
| **JavaScriptEngineSwitcher** | Managed facade over multiple engines | Engine-dependent | In-process | Apache-2.0 | Active. Core 3.31.0 on NuGet 2026-02-23; last commit 2026-12-01 | https://github.com/Taritsyn/JavaScriptEngineSwitcher |
| **Javascript.Net** (formerly Noesis.Javascript) | Native binding to V8 via C++/CLI | V8 (README: "V8 version 9.8.177.4 via NuGet packages") | In-process | BSD-2-Clause | Low activity. Last commit 2026-03-13; current NuGet is the old `Noesis.Javascript` 0.7.1 (2012-07-08) | https://github.com/JavascriptNet/Javascript.Net |
| **V8.NET** (`rjamesnw/v8dotnet`) | Native binding to V8 (C++ proxy, reverse P/Invoke) | V8 | In-process | LGPL-2.1 | Dormant. `V8.Net` 1.1.8 on NuGet 2019-09-11; last commit 2019-09-11 ("v1.1.4") | https://github.com/rjamesnw/v8dotnet |
| **QuickJS.NET** (`vmas/quickjs.net`) | Native binding to QuickJS | QuickJS (NuGet release notes: "QuickJS 2021-03-27") | In-process | MIT | Stale. 0.0.3 on NuGet 2021-05-24 | https://www.nuget.org/packages/QuickJS.NET (repo: https://github.com/vmas/quickjs.net) |
| **QuickJSharp** | Native binding to quickjs-ng | quickjs-ng | In-process | MPL-2.0 | Early. Last commit 2026-03-28; 22 commits; no releases shown | https://github.com/the-byte-bender/QuickJSharp |
| **ScriptBox** | Native engine compiled to WebAssembly (QuickJS → WASM), sandboxed | QuickJS | In-process sandbox | MIT | Active. Last commit 2026-10-29; 121 commits | https://github.com/Frederik91/ScriptBox |
| **Edge.js** (`agracio/edge-js`) | In-process Node.js/.NET bridge (maintained fork of `tjanczuk/edge`) | Node.js | In-process | MIT | Active. Last commit 2026-12-12; NuGet `EdgeJs` 22.12.0 (2024-12-27) | https://github.com/agracio/edge-js |
| **Jering.Javascript.NodeJS** | Out-of-process Node.js invocation over HTTP | Node.js | Out-of-process | Apache-2.0 | Low activity. NuGet 7.0.0 (2023-09-16); last commit 2024-02-08 | https://github.com/JeringTech/Javascript.NodeJS |
| **IronJS** | DLR-based engine written in F# | ECMAScript 3.0 | In-process | Apache-2.0 | Archived 2025-01-27; last commit 2013-12-31; `IronJS.Runtime` 1.16.1 on NuGet (page shows 2023-11-08) | https://github.com/fholm/IronJS |
| **EcmaScript.Net** | Managed interpreter (legacy) | ES3-era (unverified) | In-process | Not verified | Legacy. NuGet 2.0.0 published 2018-07-21; no repository verified | https://www.nuget.org/packages/EcmaScript.Net |
| **RemObjects Script** | Native ECMAScript engine for .NET and Mono | ECMAScript 1.5 ("a fully native ECMAScript 1.5 (a.k.a. JavaScript) engine for .NET and Mono") | In-process | BSD-3-Clause | Dormant. Last commit 2022-07-28; 44 stars | https://github.com/remobjects/script |
| **UnityScript2CSharp** | Source-to-source transpiler | UnityScript (Unity's JavaScript-like language, not ECMAScript) | C# source files | MIT | Dormant. Last commit 2022-01-17 ("add try/catch/finally support"); announced 2017-08-11 | https://github.com/Unity-Technologies/unityscript2csharp |
| **ccxt/ast-transpiler** | AST transpiler (TypeScript → C#, PHP, Python, Go, Java, Rust, C++) | TypeScript; README says JS "in theory ... should transpile ... as well" | C# and other source languages | MIT | Archived 2026-12-15; last commit 2026-12-13; README says "WORK IN PROGRESS" | https://github.com/ccxt/ast-transpiler |
| **rollrat/typescript-to-csharp-transpiler** | Transpiler ("written by Typescript Babel") | TypeScript | C# source | No licence shown | Dormant. Last commit 2022-08-27; 28 commits; 5 stars | https://github.com/rollrat/typescript-to-csharp-transpiler |
| **vscode-ts-to-cs** | VS Code extension: TypeScript interfaces/classes → C# classes (types only) | TypeScript declarations | C# class source | Not shown | Unclear cadence; 25 commits; 12 stars | https://github.com/Box-Of-Hats/vscode-ts-to-cs |
| **sharpify** | Experimental JS → C# transpiler | JavaScript subset (unverified) | C# source | MIT | Abandoned/toy. 6 commits; last commit 2015-06-16 ("Initial Commit."); 4 stars | https://github.com/kthompson/sharpify |
| **JS-to-CSharp-Converter** (ChristmasCatt) | Browser demo ("Example JavaScript to C# Code Converter") | Snippets (demo) | Text (demo) | None shown | Toy. 16 commits; 2 stars; no C# project files | https://github.com/ChristmasCatt/JS-to-CSharp-Converter |
| **JScript .NET** (`jsc.exe`) | Historical Microsoft compiler for a JavaScript-derived CLI language | JScript .NET dialect ("lacks many features of the original JScript language") | .NET Framework 2/4 assemblies | Proprietary | Discontinued line; versions 7.0 (2002) to 10.0 (2010); not in .NET Core/.NET 5+ | https://en.wikipedia.org/wiki/JScript |

### 2.2 Reverse direction (C# → JavaScript) and bridges, for contrast

| Name | What it does | Licence | Status | URL |
|---|---|---|---|---|
| Bridge.NET (fork `cshtml5/Bridge`) | C# → JavaScript compiler | Apache-2.0 | Last commit 2019-06-17 | https://github.com/cshtml5/Bridge |
| h5 (`curiosity-ai/h5`) | "Modern fork of the original Bridge" C# → JavaScript compiler; README says replaced by Transpose | Apache-2.0 | Archived 2026-07-30 | https://github.com/curiosity-ai/h5 |
| SharpKit | C# → JavaScript compiler | MIT | Last commit 2024-11-14 | https://github.com/SharpKit/SharpKit |
| Script# | C# → JavaScript compiler | Apache-2.0 | Last commit 2013-11-18 | https://github.com/nikhilk/scriptsharp |
| JSIL | CIL (.NET bytecode) → JavaScript compiler | MIT | Archived 2022-08-24; last commit 2017-03-09 | https://github.com/sq/JSIL |
| CSharpToJavaScript / CSTOJS_CLI (TiLied) | C# → JavaScript translator and CLI (NuGet `TiLied.CSTOJS_CLI`) | Not verified | Active; last commit 2026-11-27 (Atom feed) | https://github.com/TiLied/CSharpToJavaScript |
| Fable | F# → JavaScript compiler | Not verified | Active; last commit 2026-12-17 (Atom feed) | https://github.com/fable-compiler/Fable |
| Haxe | Multi-target compiler with a C# backend (input is Haxe, not JavaScript) | Not verified | Active; last commit 2026-12-19 (Atom feed) | https://github.com/HaxeFoundation/haxe |

Two more things frequently mistaken for converters: **Blazor/.NET JavaScript interop** (`IJSRuntime`, `[JSImport]`/`[JSExport]`, `Microsoft.JSInterop`) is a call bridge between .NET and JS that serializes arguments with `System.Text.Json`; it does not translate code. **Edge.js**, **node-api-dotnet** and **Jering.Javascript.NodeJS** are similarly bridges/embeddings, listed in the main table because they run JavaScript on .NET.

---

## 3. Per-implementation detail

The eight most important implementations get the full treatment (3.1-3.8). Everything else gets one paragraph (3.9-3.10), and the reverse direction gets a short subsection (3.11).

### 3.1 Jint — managed tree-walking interpreter

**What it is and who maintains it.** Jint is "a modern ECMAScript interpreter for .NET" maintained by Sébastien Ros (`sebastienros/jint`) [Jint README]. It is a pure .NET library: "runs JavaScript directly in your process without native dependencies, bytecode generation, or a separate runtime" [Jint README]. Third-party projects listed as users in the README include RavenDB, EventStoreDB, Orchard Core, Elsa Workflows, Docfx and JavaScriptEngineSwitcher.

**How it works.** Jint's own engine-comparison document describes it as "a fully managed tree-walking interpreter that executes prepared JavaScript syntax trees in-process" [Jint docs, engine-comparison.md]. It does not emit IL or bytecode. Parsing is done by the separate **Acornima** library: the project file on `main` contains `<PackageReference Include="Acornima" />` [Jint.csproj]. Acornima is "a standard-compliant JavaScript parser ... a fork of Esprima.NET combined with the .NET port of the acornjs parser" [Acornima NuGet description via search], and is actively maintained (last commit 2026-12-19 per its Atom feed). `Prepared<Script>` and `Prepared<Module>` hold parsed, shareable programs ("Prepared<Script> and Prepared<Module> are thread-safe and may be shared across engines. JavaScript objects are not: a JsValue that contains an object belongs to the engine and realm that created it" [Jint README]).

**Coverage (project claims, with source noted).** The README lists "Modern ECMAScript, modules, promises, async functions, generators, `Intl`, and `Temporal`" and publishes these numbers for its pinned corpora [Jint README, "Standards conformance"]:

| Surface | Result | Scope as described by the README |
|---|---:|---|
| ECMAScript and ECMA-402 | 99.9% (102,585 / 102,692) | Generated test262 cases from `annexB`, `built-ins`, `intl402`, `language` and `staging`; 107 cases skipped; pinned to test262 commit `419d3e0` |
| WinterTC Minimum Common API | 79.5% (62 / 78) | 16 missing members are WebAssembly, "which Jint declines by design" |
| Jint runtime Web APIs | 92.9% (38,649 / 41,581) | Assertions in a vendored `.any.js` WPT corpus across 44 suite directories |
| Jint.Browser | 84.0% (9,691 / 11,541) | Gated in-process browser WPT corpus |

The README does not enumerate every language feature one by one (Proxy, Reflect, private fields, BigInt, typed arrays, regex and so on are not individually named in the feature list); the test262 figure is the evidence for those, and the README itself warns that these percentages "describe the pinned test corpora in this repository, not the entire web platform". Note that the corpus includes `staging` proposals, so the figure is not a pure ECMA-262 result. Optional packages add a Chrome DevTools Protocol debugger (`Jint.DevTools`), a headless browser (`Jint.Browser`, `Jint.Browser.Tool`, `Jint.Browser.Mcp`), and opt-in Web APIs / Node-compatible modules [Jint README].

**Semantics and interop.** Interop is a first-class feature: "Direct projection of .NET values, delegates, objects, collections, and types" [Jint README]. The README quick start shows both directions:

```csharp
var engine = new Engine();
var result = engine.Evaluate("40 + 2").AsNumber();
```

```csharp
var engine = new Engine()
    .SetValue("log", new Action<string>(Console.WriteLine))
    .Execute("""
        function greet(name) { ... return message; }
        """);
var greeting = engine.Invoke("greet", "Ada").AsString();
```

(abridged from the Jint README quick start). Scripts can be run with `Execute`/`Evaluate`, prepared with `Engine.PrepareScript`, and modules loaded with synchronous or asynchronous loaders. Results are surfaced as `JsValue` in the current API (the README examples call `.AsNumber()` / `.AsString()`); JavaScript objects belong to the engine/realm that created them, while prepared scripts/modules are shareable. **Threading:** "Give each engine to only one operation at a time; await async operations before reusing or disposing it" [Jint README, "Recommended usage"]. **Security:** "Jint is an in-process interpreter, not an operating-system security boundary." The opt-in untrusted-code profile (`Options().ForUntrustedCode(limits)`, `UntrustedCodeLimits`) disables "broad CLR and reflection access, module loading, string compilation, projected CLR writes, live CLR-array views, registered extension methods, and blocking `Atomics.wait`" and applies limits on parsing, execution, memory, recursion, regular expressions, promises and result size; the README stresses that "Constraints are cooperative and cannot preempt arbitrary host callbacks" and recommends an external deadline and a least-privileged process for hostile code. `AllowClr` / `SetValue(string, object?)` are marked `[RequiresUnreferencedCode]` and the project file documents real Native AOT gaps for reflection-based interop paths [Jint.csproj comments]. `Intl` data is shipped as embedded resources in the assembly (`Native/Intl/Data/*.bin`) [Jint.csproj].

**Performance (project's own benchmark).** The README states that in its BenchmarkDotNet comparison Jint "is the fastest managed engine on 10 of 12 scripts and the fastest interpreter on all 12", has "the lowest managed allocation on 10 of 12 scripts", that "Script-to-host interop is 3.4x to 11.2x faster than the measured ClearScript lanes", and that a minimal prepared script starts in "about 1.1 us ... compared with about 380 us for the compiled V8 lane". It also states plainly: "Native V8 remains faster on long, compute-heavy loops", and that allocation figures exclude V8's native heap [Jint README, "Benchmarks"].

**Build and usage.** `dotnet add package Jint`. The README documents `Engine.Evaluate`, `Engine.Execute`, `Engine.SetValue`, `Engine.Invoke`, `Engine.PrepareScript` and `Options`. Targets on `main`: "Jint targets .NET Framework 4.7.2, .NET Standard 2.0/2.1, .NET 10, and .NET 11" (README; the `main` project file lists `net472;netstandard2.0;netstandard2.1;net10.0;net11.0`). The published stable package is on the 4.x line: NuGet lists 4.18.2 (published 2026-11-30, 42.6M total downloads) targeting .NET 8.0, .NET Standard 2.0 and .NET Framework 4.6.2.

**Limitations and known issues.** No native/JIT execution speed (slower than V8 on compute-heavy code, by the project's own statement). Not a security boundary; untrusted-code limits are cooperative. One engine per concurrent operation; JS values are realm-bound. WebAssembly is declined by design. Reflection-based CLR interop has documented Native AOT/trimming gaps. The README says "Jint 5 is under development on `main` and has not been released" and that "The `4.x` branch is the maintenance lane for Jint 4.16" - a statement that sits oddly with NuGet showing 4.18.2; the versioning nuance was not resolved (see final section). `3.x` receives only security and severe-correctness fixes.

**Status and licence.** BSD-2-Clause [Jint README; NuGet]. Latest stable: 4.18.2, published 2026-11-30 [NuGet package page; GitHub releases Atom feed]. Latest commit on `main`: 2026-12-19; the repository page shows 3,343 commits [GitHub commits Atom feed; repo page]. Jint 5 is in development on `main` (unreleased); preview packages are published to a separate feed per README.

**Sources.** https://github.com/sebastienros/jint; https://raw.githubusercontent.com/sebastienros/jint/main/README.md; https://raw.githubusercontent.com/sebastienros/jint/main/Jint/Jint.csproj; https://raw.githubusercontent.com/sebastienros/jint/main/docs/guide/engine-comparison.md; https://www.nuget.org/packages/Jint; https://github.com/sebastienros/jint/releases.atom; https://github.com/sebastienros/jint/commits/main.atom; https://github.com/adams85/acornima (Acornima repo page, fetched); https://www.nuget.org/packages/Acornima/1.0.0 (search result).

---

### 3.2 Jurassic — JavaScript compiled to .NET IL

**What it is and who maintains it.** Jurassic is "an implementation of the ECMAScript language and runtime" by Paul Bartrum (`paulbartrum/jurassic`). The README says it "is not intended for end-users; instead it is intended to be integrated into .NET programs" [Jurassic README]. 952 stars, 692 commits, 128 forks [GitHub repo page].

**How it works.** Jurassic compiles rather than interprets: its feature list says "Compiles JavaScript into .NET bytecode (CIL); not an interpreter", "Deployed as a single .NET assembly (no native code)" and "Uses light-weight code generation, so generated code is fully garbage collected" [Jurassic README]. It also advertises "Basic support for integrated debugging within Visual Studio". The image of the pipeline is lexer/parser → IL code generator producing in-memory methods executed by the CLR [README + a third-party DeepWiki "Compilation Pipeline" page seen in search results; the latter was not relied on]. JavaScript values crossing to .NET are restricted to a small supported type set: `bool`, `int`, `double`, `string`, `Jurassic.Null`, `Jurassic.Undefined` and `Jurassic.Library.ObjectInstance` (or a derived type) [Jurassic wiki, "Supported types"].

**Coverage.** The README claims: "Supports all ECMAScript 3 and ECMAScript 5 functionality, including ES5 strict mode" and "passes over five thousand unit tests (with over thirty thousand asserts)". ES6 status is given as a per-feature table "correct as of version 3.1" [Jurassic README, "ECMAScript 6 status"]:

- **Complete or nearly complete:** classes 24/24, `super` 8/8, `const` 18/18, `Symbol` 12/12, typed arrays 45/46, object literal extensions 6/6, octal/binary literals 4/4, `new.target` 2/2, Unicode code point escapes 4/4.
- **Partial:** `let` 14/16, `Proxy` 33/34 (but internal `get` calls 19/36, `set` 7/11, `defineProperty` and `deleteProperty` marked unsupported), `Reflect` 18/20, `Promise` 4/8, `Map` 18/19, `Set` 18/19, `WeakMap` 11/12, `WeakSet` 10/11, `for..of` 6/9, template literals 6/7, default parameters 4/7, Array subclassing 9/11, Function subclassing 4/6, `Array` static methods 8/11, well-known symbols 23/26.
- **Marked unsupported (x):** generators, arrow functions, rest parameters, spread syntax, destructuring (declarations, assignment and parameters), block-level function declarations, proper tail calls, RegExp `y`/`u` flags, Promise subclassing, `__proto__` in object literals, HTML-style comments.

The table does not address async/await, modules, BigInt or `eval`, and it is labelled as of v3.1 even though NuGet now ships v3.2.9, so its currency is unknown [Jurassic README]. No independent test262 pass rate was found.

**Semantics and interop.** .NET classes are exposed by inheriting from `Jurassic.Library.ObjectInstance`, assigning properties through the indexer or `DefineProperty`, and marking static methods with `[JSFunction(Name = "...")]` followed by `PopulateFunctions()`; scripts are run with `ScriptEngine.Evaluate<T>(...)` and values injected with `SetGlobalValue` [Jurassic wiki, "Exposing a .NET class to JavaScript"]. Example from that wiki page:

```csharp
var engine = new Jurassic.ScriptEngine();
engine.SetGlobalValue("appInfo", new AppInfo(engine));
Console.WriteLine(engine.Evaluate<string>("appInfo.name + ' ' + appInfo.version"));
```

**Threading:** "Jurassic is not thread-safe. However, it also does not use any thread-local or global state. Therefore, as long as you ensure that no Jurassic object is called from multiple threads at once, it will work. The easiest way to ensure this is to use multiple script engines (one per thread is ideal)" [Jurassic wiki, "Threading and concurrency"]. Non-primitive objects are tied to one engine; sharing between engines requires serialization (e.g. JSON). **Safety:** the wiki states that unless .NET values/methods/types are exposed, Jurassic isolates scripts, but warns of denial-of-service via endless loops or unbounded recursion (which can terminate the process with an uncatchable `StackOverflowException`); `ScriptEngine.RecursionDepthLimit` turns excessive recursion into a catchable Jurassic exception [Jurassic wiki, "Safely executing user-provided scripts"].

**Build and usage.** `dotnet add package Jurassic`. The wiki documents hosting scenarios (evaluating expressions, executing scripts, calling a single .NET method from JavaScript, calling a JS function from .NET, loading scripts from a custom source, debugging) [Jurassic wiki Home].

**Limitations.** ES6 support is incomplete and effectively frozen at the 2020-era table: no generators, arrow functions, destructuring, rest/spread; Promise only 4/8; no `y`/`u` regex flags. The README still says "Tested on .NET 3.5, .NET 4 and Silverlight" although the NuGet package targets .NET Standard 2.0. Activity is minimal: one release and one commit in the last two years.

**Status and licence.** MIT [Jurassic README; NuGet]. NuGet 3.2.9 published 2025-02-04 (3.2M total downloads) [NuGet package page]; the last commit is 2025-02-04, "Fix bug in with statement and bump to v3.2.9." [GitHub commits Atom feed]. Targets .NET Standard 2.0 [NuGet].

**Sources.** https://github.com/paulbartrum/jurassic; https://raw.githubusercontent.com/paulbartrum/jurassic/master/README.md; https://www.nuget.org/packages/Jurassic; https://github.com/paulbartrum/jurassic/commits/master.atom; https://raw.githubusercontent.com/wiki/paulbartrum/jurassic/Home.md; .../Exposing-a-.NET-class-to-JavaScript.md; .../Threading-and-concurrency.md; .../Safely-executing-user-provided-scripts.md; .../Supported-types.md (all under https://github.com/paulbartrum/jurassic/wiki).

---

### 3.3 NiL.JS — ES2015 interpreter with an optimizing tree pass

**What it is and who maintains it.** NiL.JS is "an open source ECMAScript 6.0 (ES2015) (JavaScript) engine" for .NET written in C#, hosted in the `nilproject` GitHub organisation (`nilproject/NiL.JS`) [NiL.JS README]. The repository carries an "AI Free" note: "All code in this repository was written by humans without direct LLM assistance" [NiL.JS README]. 350 stars, 1,733 commits on `develop` [GitHub repo page].

**How it works.** Jint's engine-comparison document (August 2026) classifies NiL.JS as "a managed interpreter with an optimizing pass over its JavaScript syntax tree" [Jint docs, engine-comparison.md]. The repository's own README gives no architecture description. The source tree has `NiL.JS`, `Examples`, `Tests`, `TestSets`, `Sandbox` and `Utility` directories [GitHub tree listing]. Its usage surface is a `Context` object with `Eval` [README example]. Changelog entries show CLR interop has been extended over time: support for `IReadOnlyList`, `NativeList`, `ParamsArrayAttribute` (`params` keyword), iterating .NET arrays passed into JS, module resolution via `IModuleResolver`, dynamic `import` (2021), nullish coalescing (2020), and Promise/`await` fixes [NiL.JS changelog].

**Coverage.** The README's only coverage statement is "Open source ECMAScript 6.0 (ES2015) (JavaScript) engine" [README]; there is no feature matrix and no test262 figure on the page. Changelog entries confirm arrow functions, classes (including TypeScript-compiled classes), modules and `import`/dynamic `import`, and Promise handling exist. The changelog file on `develop` stops at "2.5.1514 - 3 June 2021" even though NuGet releases continue through 2.6.1725 (2026-10-31), so it is not a reliable guide to current 2.6.x coverage [changelog.md; NuGet version history]. Specific support for Proxy, Reflect, private fields, BigInt, typed arrays, `Intl`, generators, async/await or `eval` could not be confirmed from primary pages.

**Semantics and interop.** The README example is minimal [NiL.JS README]:

```csharp
var context = new Context();
context.Eval(@"console.log(`This is a JavaScript engine written in C#. ...`)");
```

The `Examples` directory contains samples titled "Using modules", "Pass values into JavaScript environment", "Get values from JavaScript environment", "Methods and Events", "Namespaces and external types", "Syntax extensions", "Few words about Global Context" and "Debugger callback" - indicating that .NET types, methods and events can be exposed to scripts and values taken back out - but their contents were not fetched, so the concrete API names are unverified [GitHub tree, Examples]. Changelog entries show .NET lists/arrays and `params` arrays are marshalled.

**Build and usage.** `dotnet add package NiL.JS`; `new Context()` then `Eval(...)`. NuGet 2.6.1725 lists targets .NET 8.0, .NET Standard 2.1 and .NET Framework 4.6.1; the README says ".NET Framework 4.6.1+, .NET Standard 1.3+, .NET Core 3.1, 5.0 and 6.0".

**Limitations.** Sparse README; no published conformance figures or feature matrix; stale changelog; no independent benchmark data beyond being one lane in Jint's benchmark (where NiL.JS was typically slower than Jint on script workloads and roughly tied or faster on some host-interop workloads; the benchmark doc states Jint and NiL.JS "share the fastest shade for collection traversal" and NiL.JS was fastest on "Method calls" in that table) [Jint docs, engine-comparison.md].

**Status and licence.** BSD-3-Clause [README; NuGet]. NuGet 2.6.1725 published 2026-10-31 (718.0K total downloads) [NuGet]; GitHub release 2.6.1725 dated 2026-10-31 [releases Atom feed]; last commit 2026-11-22, "Merge pull request #312 from Taritsyn/update-target-frameworks" [commits Atom feed]. Active, with releases through 2025-2026 after a gap in 2024.

**Sources.** https://github.com/nilproject/NiL.JS; https://raw.githubusercontent.com/nilproject/NiL.JS/develop/README.md; https://raw.githubusercontent.com/nilproject/NiL.JS/develop/changelog.md; https://www.nuget.org/packages/NiL.JS; https://github.com/nilproject/NiL.JS/commits/develop.atom; https://github.com/nilproject/NiL.JS/releases.atom; https://github.com/nilproject/NiL.JS/tree/develop; https://github.com/nilproject/NiL.JS/tree/develop/Examples; https://raw.githubusercontent.com/sebastienros/jint/main/docs/guide/engine-comparison.md.

---

### 3.4 YantraJS — managed compiler emitting .NET IL

**What it is and who maintains it.** YantraJS is "a Managed JavaScript Engine for .NET (Core and Standard 2) written completely in C#" hosted at `yantrajs/yantra` [YantraJS README]. The README frames it as a potential replacement for performance-sensitive parts of Node.js with "smooth connectivity between C# and JavaScript as both objects live under same runtime". It acknowledges the authors of Jurassic (number parser, promise, some unit tests) and EsprimaDotNet (initial prototype) [YantraJS README, "Special Thanks"]. 260 stars, 2,210 commits.

**How it works.** YantraJS compiles JavaScript to .NET IL. The README's first feature is "Compiles JavaScript to .Net Assembly"; NuGet packages are split into `YantraJS.Core (Compiler)` and `YantraJS.ExpressionCompiler (IL Compiler)` [README]. Its parser/scanner was built from scratch ("we initially built prototype over EsprimaDotNet, but we chose to build our parser/scanner from scratch to support token spans") [README]. The `YantraJS.Core` directory contains `Parser`, `FastParser`, `Emit`, `CodeGen`, `LambdaGen` and `LinqExpressions` folders [GitHub tree listing]. The companion wiki describes `YExpression` expression trees whose `Compile` method "will compile expression to IL in memory" returning a `DynamicMethod` delegate, with `CompileInAssembly` / `CompileToMethod` variants; it notes validation is skipped because "we are using this to generate JavaScript IL code" and the JS parser/compiler has already validated it [YantraJS wiki, "Expression Compiler"]. The README credits ILPack for "saving IL to Assembly" and says the project is "AOT ready (Source Generators have been used for loading Runtime Objects)" [README]. Jint's engine-comparison document summarises it as "a managed compiler that emits .NET IL, which the CLR then compiles to native code" and notes it "leads the managed engines on the two compute workloads where its compiled IL repays the startup cost" [Jint docs, engine-comparison.md].

**Values and interop.** JavaScript values derive from `JSValue` (`JSNumber`, `JSString`, `JSPromise` appear in the wiki examples); functions are `JSFunctionDelegate` taking `in Arguments` (a readonly struct holding `This`, `NewTarget` and arguments, with the first four arguments inline to avoid allocation); CLR objects are wrapped in `ClrProxy` (a `JSValue` subclass) [YantraJS wiki, "JavaScript Engine Example"]. A `JSModuleContext` exposes a `clr` module: `clr.getClass("System.Int32")` returns a CLR type usable with `new`, and CLR public methods/properties appear in camelCase. The wiki's conversion table: integer types/double/float → `number`; `bool` → `boolean`; enum → `string`; `long`/`ulong` → `BigInt`; `string`/`char` → `string`; `DateTime`/`DateTimeOffset` → `Date`; `IEnumerable` → iterable; `Task` → `Promise` [same wiki page]. YantraJS also adds a non-standard decimal literal: `typeof 0.2m` is `'decimal'`, "Behaviour of decimal is similar to BigInt" [README]. Async contexts use `SynchronizationContext`; `Execute` runs its own `AsyncPump` to convert async to sync, and `require` uses `AsyncPump` to wait on the async module loader [wiki; README].

**Coverage (project claims).** The README lists: arrow functions; classes and class members; enhanced object literals; template strings and tagged templates; destructuring; `let`/`const`; `Map`, `Set`, `WeakMap`, `WeakSet`; Symbols; subclassable built-ins; binary and octal literals; module support; nullish coalescing; optional chaining; rest/default/spread parameters; generators, iterators, `for..of`; async/await; optional parameters; tail call optimization; "Many ES5 + ES6 features"; CommonJS and ES6 modules (mixed `require`/`import`); explicit resource management (`using` and `await using`) [YantraJS README]. It is **strict mode only**: "Most JavaScript today is available in strict mode, we do not feel any need to support non strict mode as modules are strict by default" [README]. No test262 pass rate is published on the README or NuGet page.

There is a **conflict inside the project's own documentation**: the README lists "Generators, iterators, for..of" and "Async/Await" as features, while `UNSUPPORTED.md` says "Since CLR does not allow resumable functions, it is not possible to create generators without changing whole expression tree. This may be created in future" [YantraJS UNSUPPORTED.md]. The latest commit (2026-12-01) is titled "async in progress" [commits Atom feed]. `UNSUPPORTED.md` also lists: `Date.prototype.setFullYear(0)` unsupported; `Intl.DateTimeFormat` not supported; double-precision differences versus V8/Firefox; and returning control from a `finally` block not supported [UNSUPPORTED.md]. Proxy, Reflect, private class fields, typed arrays, `eval` and ECMAScript regex details are not addressed on the README page and could not be confirmed [README].

**Build and usage.** Packages: `YantraJS.Core`, `YantraJS.ExpressionCompiler`, `YantraJS.ModuleExtensions`, `YantraJS` (with CSX module support) [README]. Minimal example from the project wiki [YantraJS wiki, "JavaScript Engine Example"]:

```csharp
var context = new JSContext();
context["add"] = new JSFunction((in Arguments a) => {
    return new JSNumber((a[0]?.IntValue ?? 0) + (a[1]?.IntValue ?? 0));
});
var result = context.Eval("add(4,5)", "script.js");
```

Module usage uses `new JSModuleContext(rootFolder)` and `await context.RunAsync(cwd, scriptPath)` [wiki].

**Limitations.** Strict-mode-only; own documentation contradicts itself on generators; `Intl.DateTimeFormat` unsupported; no published conformance data; README roadmap says "node's existing code will not work on YantraJS" while forward compatibility (YantraJS code running on Node) is a goal; module loading is asynchronous with synchronous `require` implemented via `AsyncPump` [README]. CLR marshalling and interop are tied to the managed object model rather than a separate boundary.

**Status and licence.** Apache-2.0 [README; NuGet]. NuGet `YantraJS.Core` 1.2.515 published 2026-12-01 (436.9K total downloads); targets .NET Standard 2.0, .NET Standard 2.1, .NET 8.0 [NuGet]. GitHub release feed shows `v1.2.515` (feed updated 2026-12-04) [releases Atom feed]; last commit 2026-12-01 [commits Atom feed].

**Sources.** https://github.com/yantrajs/yantra; https://raw.githubusercontent.com/yantrajs/yantra/main/README.md; https://raw.githubusercontent.com/yantrajs/yantra/main/UNSUPPORTED.md; https://raw.githubusercontent.com/wiki/yantrajs/yantra/Expression-Compiler.md; https://raw.githubusercontent.com/wiki/yantrajs/yantra/JavaScript-Engine-Example.md; https://www.nuget.org/packages/YantraJS.Core; https://github.com/yantrajs/yantra/commits/main.atom; https://github.com/yantrajs/yantra/releases.atom; https://github.com/yantrajs/yantra/tree/main/YantraJS.Core; https://raw.githubusercontent.com/sebastienros/jint/main/docs/guide/engine-comparison.md.

---

### 3.5 Okojo — experimental register-VM bytecode engine

**What it is and who maintains it.** Okojo is "an experimental low allocation managed JavaScript engine for .NET" by GitHub user `akeit0` (`akeit0/okojo`) [Okojo README]. 165 stars, 567 commits, 4 forks. It came to wider attention through Jint's 2026 benchmark, which includes Okojo 0.1.2-preview.1 as a bytecode-VM lane [Jint docs, engine-comparison.md].

**How it works.** "Okojo targets low-allocation execution on a register VM." The core package contains the parser, compiler, VM, realms and intrinsics; additional layered packages cover embedding, hosting/schedulers, diagnostics, a standalone RegExp engine ("spec-compatible backtracking engine"), Unicode, numerics, globalization/Intl, web-platform APIs, WebAssembly with a Wasmtime backend, source generation and declaration generation [Okojo README]. It is AOT-friendly by default, with reflection-based interop split into an opt-in package. The embedding API names are `JsRuntime.CreateBuilder()`, `JsRuntime`, `JsRealm.Eval/Import/LoadModule`, `JsValue` and `UseGlobals(...)` [Okojo README].

**Coverage.** No ECMAScript edition is named. The README claims: "Except for intentional legacy, direct-eval, and the skipping of `with` statements, the baseline passes 100% of test262" [Okojo README]. The project tracks passed, failed and classified skips (standard, legacy, Annex B, proposal, finished, other), and the "Baseline Passed %" excludes the non-baseline skip categories; no numeric aggregate table was visible in the fetched page, so the 100% claim is the project's own and could not be checked numerically. Legacy/deprecated behaviour, direct `eval` and `with` are intentionally skipped.

**Semantics and interop.** Reflection-backed CLR access is opt-in through `Okojo.Reflection` (`AllowClrAccess`, plus `clr`, `$using`, `$place`, `$null`, `$cast`); source generation uses `[GenerateJsGlobals]`, `[GenerateJsObject]` and `[JsMember]`; `Okojo.DocGenerator.Cli` emits `.d.ts` declarations [Okojo README]. Hosting/web APIs include timers, event loops, workers, fetch and WebAssembly [README]. Jint's benchmark notes Okojo is absent from the interop suite "because the benchmarked version has no public way to enable CLR access" [Jint docs, engine-comparison.md].

**Build and usage.** `Okojo` NuGet package (0.1.2-preview.1) targets .NET 10.0; "runtime support is currently .NET 10+" and building requires the .NET 10 SDK [NuGet; README].

**Limitations.** Prerelease: public APIs and package boundaries are still changing. Browser, Node, CLI, REPL, debug-server and compiler-experimental projects are outside the first public package wave; some `src/` projects remain internal. Legacy behaviour, direct `eval` and `with` are not supported. Only .NET 10+ is supported. The debug host's private protocol is explicitly "not DAP" [Okojo README]. In Jint's benchmark, Okojo's "Minimal script" and "Expression evaluation" lanes were the slowest of the five engines (1,154 us and 1,437 us versus Jint's 1.09 us and 4.65 us), reflecting bytecode-compilation startup cost [Jint docs, engine-comparison.md].

**Status and licence.** MIT [Okojo README; NuGet]. NuGet versions: 0.1.0-preview.1 (2026-04-10), 0.1.1-preview.1 (2026-04-15), 0.1.2-preview.1 (2026-04-18, 20.1K total downloads) [NuGet page]. Last commit on `main`: 2026-11-19 [GitHub commits Atom feed].

**Sources.** https://github.com/akeit0/okojo; https://www.nuget.org/packages/Okojo; https://github.com/akeit0/okojo/commits/main.atom; https://raw.githubusercontent.com/sebastienros/jint/main/docs/guide/engine-comparison.md.

---

### 3.6 JROC (formerly js2il) — ahead-of-time JavaScript-to-.NET-IL compiler

**What it is and who maintains it.** JROC is "a JavaScript compiler for .NET. It turns JavaScript into .NET assemblies so you can run scripts with `dotnet` or reuse JavaScript libraries in C# without rewriting them" [JROC README]. It is maintained by GitHub user `tomacox74` in the repository `tomacox74/js2il`; the project has been renamed from js2il to JROC (the `js2il` NuGet line reached 0.9.27 on 2026-06-05 and the `jroc` package line is now at 0.12.41 on 2026-12-02; `Jroc.Core`, `Jroc.SDK`, `Jroc.Runtime` are the current packages) [NuGet js2il; NuGet jroc; README]. 2,243 commits, 7 stars.

**How it works.** It is an ahead-of-time compiler. The project file for `Jroc.Core` references **Acornima** for parsing (`<PackageReference Include="Acornima" />`, `net10.0`) [Jroc.Core.csproj]. Method bodies go through a "two-phase compilation pipeline" that lowers AST → HIR → LIR → IL: "The legacy AST→IL generator stack ... has been removed; method bodies compile via the IR pipeline (`JsMethodCompiler`) or fail fast" [docs/compiler/TwoPhaseCompilationPipeline.md]. Output is a `.dll`, a `.runtimeconfig.json` and `JavaScriptRuntime.dll` [README]. Program structure maps to .NET types as follows [docs/compiler/JavaScriptToDotNetTypeMapping.md]: a module becomes a `Modules.<ModuleId>` type with a static `__js_module_init__`; lexical scopes become nested "scope-as-class" reference types whose variables become fields; function declarations become nested types with `__js_call__(object[] scopes, ...)`; closures use a "scopes ABI". **Runtime values:** "JROC generally represents JavaScript values as boxed CLR values (`object`) at runtime"; `undefined` is CLR `null`; `null` is `JavaScriptRuntime.JsNull.Null`; `number` is typically `double`; `boolean` is `bool`; `string` is `string`; some variables may be stored unboxed when type inference proves them stable, and `Int32Array`/bitwise paths can use `int32` IL locals [JavaScriptToDotNetTypeMapping.md]. The runtime has design docs for ordinary-object representation, execution frames, inline caches and prototype mutation epochs [docs/runtime/Index.md]. **Prototype strategy:** the compiler stays "early-bound" (direct IL field/method access) by default and escalates to late-bound runtime helpers implementing JS property lookup when the program can observe prototype mutation, per `PrototypeChainSupport.md`. `eval` is not supported: "General `eval` is still rejected during validation with a compile-time diagnostic" (a proposed design document exists) [EvalSupportDesign.md]. Dynamic `Function` and `ShadowRealm` are opt-in hosted features added in v0.12.41 [CHANGELOG.md]. An event loop and scheduling design document exists [docs/runtime/Index.md].

**Coverage.** README: "It targets ECMAScript 2025" and "Most remaining compatibility gaps are in Node.js APIs. JROC also lacks support for some ECMAScript features, including `eval`." The project publishes per-area test262 results in `docs/ECMA262/Index.md` (last generated 2026-12-02), measured on a pinned test262 revision and covering `annexB`, `built-ins` and `language` (ECMA-402, staging and harness tests excluded) [docs/ECMA262/Index.md, Test262Conformance.md]:

| Area | Verified passing | Known unsupported | Applicable | Verified |
|---|---:|---:|---:|---:|
| Annex B | 615 | 471 | 1,086 | 56.63% |
| Built-in objects and APIs | 23,448 | 64 | 23,512 | 99.73% |
| Language syntax and semantics | 22,645 | 998 | 23,643 | 95.78% |
| **Total** | **46,708** | **1,533** | **48,241** | **96.82%** |

Notable per-feature rows from the same page: `eval-code` 0/347 (0.00%), `class` 97.44%, `async-generator` 99.20%, `generators` 98.28%, `dynamic-import` 99.89%, `import`/`module-code`/`export` 100%, `optional-chaining` 97.37%, `tagged-template` 85.19%, `this` 33.33% (2/6), `statementList` 50.00%, `arrow-function` 99.42% [Test262Conformance.md]. "Known unsupported" tests are "primarily `eval`". The ECMA-262 coverage index rates 15 top-level sections "Supported with Limitations", 6 "Incomplete", and 1 "Not Yet Supported" (as of 2026-12-02) [docs/ECMA262/Index.md]. Node.js API coverage is partial ("a growing set of supported Node.js APIs"; npm/CommonJS packages can be compiled by ID with `--moduleid`) [README].

**Build and usage.** `dotnet tool install --global jroc`; then [README]:

```shell
jroc hello.js out
dotnet out/hello.dll
```

with `hello.js` containing `const name = "JROC"; console.log(`Hello from ${name}!`);`. `Jroc.SDK` compiles JavaScript during `dotnet build` and exposes "MSBuild with generated typed `Import` / `Run` APIs" so C# can call exports through a strongly typed API; `Jroc.Core` compiles JavaScript supplied at runtime in memory; `Jroc.Runtime` supplies execution support. CLI options include `--moduleid` (compile an npm/CommonJS package by name), `--target-framework net10.0|net11.0`, `--pdb`, `--coverage`, and `--assume-unmodified-host-globals` (an opt-in guard-removal optimization that is only safe under host guarantees) [README]. It runs on Windows, Linux and macOS and targets .NET 10 (CLI) with optional .NET 11 output [README; NuGet].

**Limitations.** `eval` unsupported; Annex B only 56.63%; several ECMA-262 sections still "Incomplete" (including Executable Code and Execution Contexts, and Ordinary and Exotic Objects Behaviours); Node.js APIs incomplete; young project with a very small community (7 stars). The older NuGet description for `js2il` 0.9.27 (2026-06-05) still says it "is a prototype with incomplete JavaScript feature coverage and that emitted IL/runtime APIs may change between previews" [NuGet js2il]. How .NET types are exposed to JavaScript is not described on the README page (the documented C# interop direction is C# calling compiled JS exports) [README].

**Status and licence.** Apache-2.0 [README; NuGet]. `jroc` 0.12.41 published 2026-12-02 (12.8K total downloads) [NuGet jroc]; GitHub release `v0.12.41` dated 2026-12-02 [releases Atom feed]; last commit 2026-12-16, "Streamline the JROC README introduction (#2494)" [commits Atom feed]; CHANGELOG lists v0.12.41 - 2026-12-02 [CHANGELOG.md].

**Sources.** https://github.com/tomacox74/js2il; https://raw.githubusercontent.com/tomacox74/js2il/master/README.md; https://raw.githubusercontent.com/tomacox74/js2il/master/CHANGELOG.md; https://raw.githubusercontent.com/tomacox74/js2il/master/docs/compiler/Index.md; https://raw.githubusercontent.com/tomacox74/js2il/master/docs/compiler/TwoPhaseCompilationPipeline.md; https://raw.githubusercontent.com/tomacox74/js2il/master/docs/compiler/JavaScriptToDotNetTypeMapping.md; https://raw.githubusercontent.com/tomacox74/js2il/master/docs/compiler/EvalSupportDesign.md; https://raw.githubusercontent.com/tomacox74/js2il/master/docs/compiler/PrototypeChainSupport.md; https://raw.githubusercontent.com/tomacox74/js2il/master/docs/ECMA262/Index.md; https://raw.githubusercontent.com/tomacox74/js2il/master/docs/ECMA262/Test262Conformance.md; https://raw.githubusercontent.com/tomacox74/js2il/master/docs/runtime/Index.md; https://raw.githubusercontent.com/tomacox74/js2il/master/src/Jroc.Core/Jroc.Core.csproj; https://www.nuget.org/packages/jroc; https://www.nuget.org/packages/js2il; https://github.com/tomacox74/js2il/releases.atom; https://github.com/tomacox74/js2il/commits/master.atom.

---

### 3.7 ClearScript — V8 (and Windows JScript/VBScript) hosted in .NET

**What it is and who maintains it.** ClearScript is "a library for adding scripting to .NET applications" hosted in the `ClearFoundry` GitHub organisation (the repository was previously under the `microsoft` organisation; the NuGet repository field still points to `github.com/Microsoft/ClearScript`, which redirects) [ClearScript README; NuGet Microsoft.ClearScript.V8]. It supports V8 on Windows, Linux and macOS, and JScript and VBScript on Windows only. 2.0k stars, 291 commits; 26.5M NuGet downloads.

**How it works.** ClearScript is a managed library that hosts native script engines in-process. V8 is delivered as platform-specific native libraries ("Platform-specific V8 libraries" for Windows x86/x64/arm64, Linux x64/arm/arm64 and macOS x64/arm64), and there is an optional V8 ICU Data package [ClearScript README]. Packaging is available as a complete package, platform composite packages, and component packages (Core, Windows JScript/VBScript, V8, V8 ICU Data). The README describes the basic workflow as: "create a script engine, add your objects and/or types, run scripts" [ClearScript README]; the README page fetched contains no code blocks, so no official snippet is reproduced here. Because the engine is native, every host interaction crosses the managed/native boundary; Jint's benchmark documents two ClearScript interop modes, "its ordinary reflection-based host object and its lower-overhead FastProxy API, where every exposed member is explicitly registered", and states "ClearScript must marshal each interaction across the managed/native boundary" [Jint docs, engine-comparison.md].

**Interop.** Exposed .NET resources "require no modification, decoration, or special coding of any kind". Scripts can reach methods, properties, fields, events, indexers, extension methods, conversion operators, explicitly implemented interfaces, constructors, nested types, and generic types and methods; collections support V8's `for...of` and `for await...of`; "Script delegates enable callbacks into script code" and "The host can invoke script functions and access script objects directly"; optional assembly-wide type exposure is supported [ClearScript README]. V8-specific features listed include typed arrays, JavaScript and CommonJS modules, BigInt/BigInteger conversion, optional Date/DateTime conversion, optional Task/Promise conversion, and "Full support for script debugging" [ClearScript README]. Types and assemblies can optionally be imported from script [README].

**Coverage.** ClearScript depends on the bundled V8 version for ECMAScript coverage; the README page states supported languages and features as above but gives no ECMAScript edition, no V8 version number and no test262 figure [ClearScript README]. No independent conformance measurement was found. Because the engine is V8, feature coverage is expected to track V8 (inference, not a project claim).

**Semantics and threading.** Scripts run in a native V8 engine hosted by ClearScript; values must be marshalled between the CLR heap and V8's heap (two garbage collectors). Jint's benchmark calls out the cost of crossing "the managed/native boundary" and notes that "Managed allocation figures cannot include V8's native heap" [engine-comparison.md]. The README lists supported .NET versions and platforms; specific threading/isolate rules were not described in the material fetched and are not asserted here.

**Build and usage.** Packages: `Microsoft.ClearScript.V8` plus a native runtime package for the target RID (e.g. `Microsoft.ClearScript.V8.Native.win-x64`), or the complete package [README; NuGet]. NuGet lists `Microsoft.ClearScript.V8` 7.5.1.1 (published 2026-09-04) with target frameworks net5.0, netcoreapp3.1, netstandard2.1, net462, net471 and uap10.0.

**Limitations.** Native binaries per platform/RID must be shipped and loaded; interop across the managed/native boundary costs more than in-process managed engines (Jint's benchmark says Jint's script-to-host interop is 3.4x-11.2x faster than the measured ClearScript lanes, while V8 leads on long compute-heavy loops) [Jint README; engine-comparison.md]. JScript and VBScript engines are Windows-only. ChakraCore is not mentioned in the current README.

**Status and licence.** MIT [ClearScript README]. NuGet 7.5.1.1 published 2026-09-04; version history shows 7.5.1 (2026-05-10), 7.5.0 (2025-03-07), 7.4.5 (2024-03-25) [NuGet Microsoft.ClearScript.V8]. GitHub release feed: "Version 7.5.1.1" dated 2026-09-04, "Version 7.5.1" dated 2026-05-10 [releases Atom feed]. Last commit on `main`: 2026-11-11 [commits Atom feed].

**Sources.** https://github.com/ClearFoundry/ClearScript; https://www.nuget.org/packages/Microsoft.ClearScript.V8; https://github.com/ClearFoundry/ClearScript/releases.atom; https://github.com/ClearFoundry/ClearScript/commits/main.atom; https://raw.githubusercontent.com/sebastienros/jint/main/docs/guide/engine-comparison.md.

---

### 3.8 Microsoft.JavaScript.NodeApi (`node-api-dotnet`) — in-process .NET/Node.js interop

**What it is and who maintains it.** Microsoft's `node-api-dotnet` provides "advanced interoperability between .NET and JavaScript in the same process": load .NET assemblies and call .NET APIs in-process from a JavaScript application, or load JavaScript packages and call JS APIs in-process from a .NET application [node-api-dotnet overview]. The README marks it "**Status: Public Preview** - Most functionality works well, though there are some known limitations around the edges, and there may still be minor breaking API changes." MIT licence.

**How it works.** It is built on **Node-API** and "is compatible with any Node.js version (without recompiling) or other JavaScript runtime that supports Node API, such as Deno" [overview.md]. In .NET-to-JS mode the .NET host starts a Node.js runtime in-process (`NodeEmbeddingPlatform`, `CreateThreadRuntime`, `NodeEmbeddingRuntimeSettings`, `Import`, `CallMethod`) using the `Microsoft.JavaScript.NodeApi` and `Microsoft.JavaScript.LibNode` packages; in JS-to-.NET mode a Node.js app does `require('node-api-dotnet')` to reach .NET namespaces (for example `require('node-api-dotnet').System.Console`) [overview.md; repo page]. Values cross through Node-API marshalling; the project lists TypeScript type-definition generation, async tasks/promises, streams and exception propagation as supported features [overview.md].

**Minimal examples (from the project's overview document).**

```javascript
const Console = require('node-api-dotnet').System.Console;
Console.WriteLine('Hello from .NET!'); // JS writes to the .NET console API
```

```csharp
// C# (references Microsoft.JavaScript.NodeApi + Microsoft.JavaScript.LibNode)
using NodeEmbeddingPlatform platform = new(new NodeEmbeddingPlatformSettings());
using NodeEmbeddingThreadRuntime nodejs = platform.CreateThreadRuntime(
    settings: new NodeEmbeddingRuntimeSettings { MainScript = "" });
nodejs.Run(() => nodejs.Import("global", "console").CallMethod("log", "Hello from JS!"));
```

[overview.md, "Minimal example - JS calling .NET" and ".NET calling JS"].

**Coverage.** The JavaScript language coverage is whatever the underlying Node.js/V8 provides; the project does not publish its own ECMAScript conformance figures. Its documented feature set is interop-focused: type-definition generation, async (tasks/promises), streams, exception propagation, and the two embedding directions above [overview.md].

**Semantics and interop.** Both heaps coexist in one process (CLR and the Node.js engine's heap); .NET objects are called from JS through `require('node-api-dotnet')` proxies and JS values are marshalled through Node-API. Threading: the embedding API creates an explicit "thread runtime" (`CreateThreadRuntime`), and the docs list pages for "js-threading-async" and "async (tasks/promises)" [overview.md links] (inference: hosting a Node.js runtime inside a .NET process implies the .NET host must respect the runtime's thread affinity; the exact rules were not fetched). The JS-to-.NET example uses `require` and direct calls; the .NET-to-JS example passes a callback to `nodejs.Run(...)`.

**Build and usage.** NuGet `Microsoft.JavaScript.NodeApi` (0.9.47, published 2026-12-03; 1.0M total downloads) targeting .NET 8.0, .NET Standard 2.0 and .NET Framework 4.7.2; npm package `node-api-dotnet`; examples in the repository's `examples` directory [NuGet; overview.md; repo page]. A Node.js runtime must be available for the JS engine.

**Limitations.** Public Preview: "some known limitations around the edges" and possible "minor breaking API changes" [repo page]. Depends on Node.js (or another Node-API-compatible runtime) being present; not a standalone ECMAScript engine.

**Status and licence.** MIT [repo page; NuGet]. NuGet 0.9.47 published 2026-12-03 [NuGet]. Last commit on `main`: 2026-12-10; 282 commits [commits Atom feed; repo page].

**Sources.** https://github.com/microsoft/node-api-dotnet; https://raw.githubusercontent.com/microsoft/node-api-dotnet/main/docs/overview.md; https://www.nuget.org/packages/Microsoft.JavaScript.NodeApi; https://github.com/microsoft/node-api-dotnet/commits/main.atom.

---

### 3.9 Other engines, bindings and bridges (one paragraph each)

**JavaScriptEngineSwitcher** (`Taritsyn/JavaScriptEngineSwitcher`) is a managed facade that "determines unified interface for access to the basic features of popular JavaScript engines" and "allows you to quickly and easily switch to using of another JavaScript engine" [JES README]. Adapters exist for ChakraCore, Jint, Jurassic, MSIE (legacy Internet Explorer engine), NiL.JS, Node (via Jering.Javascript.NodeJS), ClearScript.V8, VroomJs and YantraJS; native runtime packages ship for ChakraCore and ClearScript V8 [JES README]. The unified API supports only the value types `Undefined`, `Boolean`, `Int32`, `Double` and `String`, so it is a lowest-common-denominator surface rather than an interop API; engine-specific features require using the underlying engine directly [JES README]. Core targets .NET Framework 4.0/4.5, .NET Standard 1.3/2.0 and .NET 10; licence Apache-2.0; Core 3.31.0 published 2026-02-23 (21.1M downloads); last commit 2026-12-01 ("In JavaScriptEngineSwitcher.Yantra added support for the YantraJS ver...") [NuGet; commits Atom feed]. Its README lists users including ReactJS.NET, Bundle Transformer, Dart Sass Host for .NET and Statiq. Sources: https://github.com/Taritsyn/JavaScriptEngineSwitcher; https://raw.githubusercontent.com/Taritsyn/JavaScriptEngineSwitcher/master/README.md; https://www.nuget.org/packages/JavaScriptEngineSwitcher.Core; https://github.com/Taritsyn/JavaScriptEngineSwitcher/commits/master.atom.

**ScriptBox** (`Frederik91/ScriptBox`) "runs untrusted JavaScript inside QuickJS compiled to WebAssembly, in-process in a .NET application" (the guest artifact is `scriptbox-async.wasm`), plus a Node host sharing the same contract [ScriptBox README]. Access is strictly opt-in: "A script can reach exactly the C# APIs you register and nothing else: no file system, no network, no ambient globals." APIs are registered with attributes (`[SandboxApi("tasks")]`, `[SandboxMethod("list")]`) and a builder (`ScriptBoxBuilder.Create().RegisterApisFrom<TaskApi>().SealHostResults().Build()`); scripts are strict-mode async function bodies and every host call returns a promise. Defaults include a 30-second execution timeout covering host calls, 256 MiB linear memory, four concurrent calls, about 3,600 recursion frames and 1,000 log entries; "At most 16 calls can wait at once." Values cross as JSON and reject `NaN`, `Infinity`, `BigInt`, functions, symbols, class instances, array holes and cycles; each execution gets a fresh realm; only `ScriptApiException` messages reach scripts [ScriptBox README]. MIT licence; last commit 2026-10-29; 121 commits; the README's benchmark refers to .NET 10 (target frameworks not stated on the fetched page) [README; commits Atom feed]. Sources: https://github.com/Frederik91/ScriptBox; https://github.com/Frederik91/ScriptBox/commits/main.atom.

**Javascript.Net** (`JavascriptNet/Javascript.Net`, formerly published as Noesis.Javascript) is ".Net bindings to the V8 JavaScript engine" using C++/CLI (`CLRSupport=NetCore`) rather than P/Invoke, with "V8 version 9.8.177.4 via NuGet packages" per the README [repo page]. Interop is through a `JavascriptContext` with `SetParameter`, `GetParameter` and `Run`; "Simple values and arrays are copied between the native memory space (where v8 resides)" and the CLR, while "Complex .Net types (delegates, objects) are proxied" [repo page]. "Targets: .NET 8" with legacy .NET Framework 4.7.2 support in older versions; building requires Windows, Visual Studio with C++/CLI support, the .NET 8 SDK and Windows SDK; no other OS support is mentioned. The README says old versions were published as Noesis.JavaScript and "Publishing a newer version is a work in progress"; the NuGet package `Noesis.Javascript` 0.7.1 dates from 2012-07-08 [repo page; NuGet page]. BSD-2-Clause; 830 stars; last commit 2026-03-13 [commits Atom feed]. Sources: https://github.com/JavascriptNet/Javascript.Net; https://github.com/JavascriptNet/Javascript.Net/commits/master.atom; https://www.nuget.org/packages/Noesis.Javascript.

**V8.NET** (`rjamesnw/v8dotnet`) is "a fairly non-abstracted wrapper for Google's V8 JavaScript engine", using a native "C++ proxy wrapper to help marshal fast data transfers between the V8 engine and the managed side", callbacks via "reverse P/Invoke", and a custom C# indexed-array mapping of V8 objects [V8.NET README]. Building requires the V8 source and Visual Studio 2017. NuGet `V8.Net` 1.1.8 was published 2019-09-11; the last commit is 2019-09-11 ("v1.1.4" - the version mismatch between the NuGet package and commit message was not reconciled) [NuGet; commits Atom feed]. LGPL-2.1; 157 stars; supports .NET 4.6.1+ and .NET Standard 2.0 per the README [repo page]. Dormant since 2019. Sources: https://github.com/rjamesnw/v8dotnet; https://github.com/rjamesnw/v8dotnet/commits/master.atom; https://www.nuget.org/packages/V8.Net.

**QuickJS.NET** (`vmas/quickjs.net`; NuGet `QuickJS.NET`) is "C# bindings for QuickJS, a small JavaScript engine by Fabrice Bellard and Charlie Gordon" [NuGet page]. Latest version 0.0.3, published 2021-05-24, release notes "QuickJS 2021-03-27"; targets .NET Framework 2.0/4.0 and .NET Standard 2.0; MIT; 9.2K downloads. No commits or updates since 2021 were found. Sources: https://www.nuget.org/packages/QuickJS.NET.

**QuickJSharp** (`the-byte-bender/QuickJSharp`) is "a modern, high-performance .NET wrapper for the quickjs-ng JavaScript engine" aiming at type-safe C#/JavaScript interop including source-generated bridges without reflection or dynamic code generation; it contains `QuickJSharp.Bindings` and `QuickJSharp.Bindings.Generators` with a `quickjs` submodule [repo page]. MPL-2.0; 22 commits; 5 stars; last commit 2026-03-28; no releases or packages listed; target frameworks not stated. Very early stage. Sources: https://github.com/the-byte-bender/QuickJSharp; https://github.com/the-byte-bender/QuickJSharp/commits/master.atom.

**Edge.js** (`agracio/edge-js`, a maintained fork of Tomasz Janczuk's `tjanczuk/edge`) "Run[s] .NET and Node.js code in-process on Windows, MacOS, and Linux": Node.js calls .NET via `edge.func(...)` (passing JSON-serializable values, `Buffer` mapped to `byte[]`, calling a `.NET` `Func<object,Task<object>>`), and CLR code calls Node.js via `Edge.Func(...)`; "Edge.js takes care of marshaling data between CLR and V8" and reconciles the two threading models and object lifetimes [edge-js README]. .NET code may be inline C#, `.cs`/`.csx` files or a precompiled assembly; supported runtimes include .NET Framework, Mono and .NET Core/CoreCLR; scripting Node.js from CLR is documented as Windows-only. MIT; 840 stars; last commit on the fork 2026-12-12; NuGet `EdgeJs` 22.12.0 published 2024-12-27; npm package `edge-js` [repo page; NuGet; commits Atom feed]. The original `tjanczuk/edge` repository's last commit was 2024-11-14 [Atom feed]. Sources: https://github.com/agracio/edge-js; https://github.com/agracio/edge-js/commits/master.atom; https://www.nuget.org/packages/EdgeJs; https://github.com/tjanczuk/edge/commits/master.atom.

**Jering.Javascript.NodeJS** "enables you to invoke javascript in NodeJS, from C#" and is presented as a replacement for the discontinued `Microsoft.AspNetCore.NodeServices` [Jering README]. It is out-of-process: the default `HttpNodeJSService` "communicates with the NodeJS process via HTTP"; modules can be supplied as files, strings or streams, cached and invoked as callbacks or async functions; invocations are thread-safe, with timeouts, retries, file watching and round-robin multi-process concurrency; Node.js must be installed on `PATH` [Jering README]. Apache-2.0; 482 stars; NuGet 7.0.0 published 2023-09-16; last commit 2024-02-08; it is also the engine behind JavaScriptEngineSwitcher's `Node` adapter [NuGet; commits Atom feed; JES README]. Sources: https://github.com/JeringTech/Javascript.NodeJS; https://github.com/JeringTech/Javascript.NodeJS/commits/master.atom; https://www.nuget.org/packages/Jering.Javascript.NodeJS.

**IronJS** (`fholm/IronJS`, by Fredrik Holmström) is "a JavaScript implementation for .NET" - an "ECMAScript 3.0 implementation built on top of the Dynamic Language Runtime" - written in F#, for embedding a JavaScript runtime in .NET applications [IronJS README]. Targets .NET 3.5/4.0 and Mono 2.10, with .NET 2.0/3.0 as "experimental support"; Apache-2.0; 681 stars. The repository "was archived by the owner on Jan 27, 2025. It is now read-only." The last commit is 2013-12-31 [commits Atom feed]. NuGet `IronJS.Runtime` 1.16.1 is listed with a 2023-11-08 page date (who republished it and why was not verified) [NuGet]. It is dead and ES3-only. Sources: https://github.com/fholm/IronJS; https://github.com/fholm/IronJS/commits/master.atom; https://www.nuget.org/packages/IronJS.Runtime.

**EcmaScript.Net** is known only from NuGet: version 2.0.0, published 2018-07-21, described as "a custom modified version of the EcmaScript code, mainly created for YUICompressor.NET" [NuGet page]. Its source repository, ECMAScript coverage and licence could not be verified; search results describe it as a C# port of Rhino (unverified). It is a legacy ES3-era engine and should not be chosen for new work. Sources: https://www.nuget.org/packages/EcmaScript.Net.

**RemObjects Script** (`remobjects/script`) is "a fully native ECMAScript 1.5 (a.k.a. JavaScript) engine for .NET and Mono", BSD-3-Clause, 44 stars, 227 commits, last commit 2022-07-28 [repo page; commits Atom feed]. It predates ES5 and is dormant; listed for completeness. Sources: https://github.com/remobjects/script; https://github.com/remobjects/script/commits/master.atom.

**JScript .NET** (`jsc.exe`, Microsoft) is a historical, proprietary "Microsoft .NET implementation of JScript" that is "a CLI language" compiled for .NET Framework 2 or 4 with optional static type annotations; Wikipedia notes it "lacks many features of the original JScript language", was "unsupported within the Visual Studio IDE" and was a separate product line with versions 7.0 (2002) to 10.0 (2010) [Wikipedia, "JScript"]. `jsc.exe` and `Microsoft.JScript.dll` shipped with the .NET Framework. It is not an ECMAScript 5+ compiler and has no place in .NET Core/.NET 5+ [Wikipedia]. Sources: https://en.wikipedia.org/wiki/JScript.

---

### 3.10 Source-to-source converters that emit C# (one paragraph each)

**UnityScript2CSharp** (`Unity-Technologies/unityscript2csharp`) is "Tool to convert UnityScript (a.k.a, Javascript in Unity parlance) to C#", MIT licence, 150 stars, 232 commits, last commit 2022-01-17 [repo page; commits Atom feed]. It was announced on the Unity Discussions forum on 2017-08-11 by Unity staff as part of "we are planning to deprecate support for UnityScript"; the announcement said the converter aims "at common features rather than complete syntax coverage" and noted limitations including command-line use and stripped comments [Unity Discussions thread]. Because UnityScript was a statically typed class-based language with a C#-like object model, this converter did not have to solve ECMAScript's dynamic semantics - which is precisely why it could work where general JS-to-C# converters have not. Sources: https://github.com/Unity-Technologies/unityscript2csharp; https://github.com/Unity-Technologies/unityscript2csharp/commits/master.atom; https://discussions.unity.com/t/unityscript-2-csharp-conversion-tool/673905.

**ccxt/ast-transpiler** ("WORK IN PROGRESS") "allows transpiling typescript code to different languages" using "typescript's abstract syntax tree (AST) and type checker"; its stated targets are PHP, Python, C#, Go, Java, Rust and C++ [repo page]. Input is TypeScript; the README says "in theory, it should transpile Javascript seamlessly as well", but warns that lacking types can produce invalid output and that "it's not possible to transpile Typescript to Python or PHP in a 1:1 parity". C#-specific caveats listed: "C# does not allow changing the type of a variable/rebinding the same name to a different type"; numbers currently map to `object`; JSON objects need dictionary/list approximations; static targets need runtime helper methods; type information is required; some comments are lost [repo page]. MIT; 79 stars; **archived 2026-12-15**; last commit 2026-12-13 [repo page; commits Atom feed]. It was built for ccxt's own code generation, not general porting. Sources: https://github.com/ccxt/ast-transpiler; https://github.com/ccxt/ast-transpiler/commits/master.atom.

**rollrat/typescript-to-csharp-transpiler** is a "Typescript to C# Transpiler written by Typescript Babel": it builds a TS AST via Babel's TypeScript plugin, transforms it into a restricted intermediate form, runs optimization passes, then emits C# [repo page]. The README states "This will be and can be used limited circumstances." 28 commits, 5 stars, no licence file shown, last commit 2022-08-27. Hobby/research stage. Sources: https://github.com/rollrat/typescript-to-csharp-transpiler; https://github.com/rollrat/typescript-to-csharp-transpiler/commits/main.atom.

**vscode-ts-to-cs** (`Box-Of-Hats/vscode-ts-to-cs`) is "A VSCode extension for converting Typescript to C#" that converts TypeScript interfaces and classes into C# classes (mapping primitives, arrays to `IEnumerable<T>`, recursive types, PascalCase properties and `[JsonProperty]` attributes); there are commands for the current selection and for exported declarations only [repo page]. 25 commits, 12 stars, licence and last-commit date not shown on the fetched page. It is a declaration/type converter, not a statement-level transpiler. Sources: https://github.com/Box-Of-Hats/vscode-ts-to-cs.

**sharpify** (`kthompson/sharpify`) is described only as a "Javascript to C# Transpiler" with a one-line README: 6 commits, 4 stars, MIT, last commit 2015-06-16 ("Initial Commit."). It has a `Sharpify.Tests` project and `docs`/`notes.md`, but no releases, no documentation of supported syntax and no activity for over a decade [repo page; commits Atom feed]. It surfaced through the `jarble/list-of-transpilers` list, the only JavaScript-to-C# entry there [list-of-transpilers]. Sources: https://github.com/kthompson/sharpify; https://github.com/kthompson/sharpify/commits/main.atom; https://github.com/jarble/list-of-transpilers.

**JS-to-CSharp-Converter** (`ChristmasCatt/JS-to-CSharp-Converter`) is a public template repository for an "Example JavaScript to C# Code Converter", a "ShowCase" consisting of `index.html`, `script.js`, `style.css` and a README: 16 commits, 2 stars, no licence, no C# project files [repo page]. It is a browser demonstration, not a transpiler. Sources: https://github.com/ChristmasCatt/JS-to-CSharp-Converter.

**AI/LLM translation services (adjacent, not compilers).** CodeConvert.ai offers a free browser-based "JavaScript to C# Converter" and presents it as AI/LLM-based code translation ("Translate JavaScript into C# code with a click of a button"; two conversions daily without an account) [codeconvert.ai page]. CodingFleet and FavTutor appeared with similar landing pages in search results but were not fetched or verified [search results only]. These services produce snippet-level C# translations with no published semantics, no conformance testing and no guarantee of runnable output; they are not counted in the 26 implementations above. Sources: https://www.codeconvert.ai/javascript-to-csharp-converter.

---

### 3.11 The reverse direction (C# → JavaScript) and bridges, briefly

These are frequently confused with JavaScript-to-C# tools. All of them take C# (or .NET IL) as input and emit JavaScript:

- **Bridge.NET** (`bridgedotnet/Bridge` originally; the original URL returned 404 on 2026-12-20; the fork `cshtml5/Bridge` is a "C# to JavaScript compiler", Apache-2.0, 5,539 commits, last commit 2019-06-17) [cshtml5/Bridge; commits Atom feed].
- **h5** (`curiosity-ai/h5`) is "a modern fork of the original Bridge" C# to JavaScript compiler, updated for .NET 8/.NET Standard 2.1, Apache-2.0, 292 stars; the page says it was archived on 2026-07-30 and has been replaced by Transpose (Transpose itself was not verified) [h5 repo page; commits Atom feed].
- **SharpKit** - "C# to JavaScript Compiler", MIT, 197 stars, 168 commits, last commit 2024-11-14 [SharpKit repo; commits Atom feed].
- **Script#** - compiles C# source into JavaScript; Apache-2.0, 681 stars, 668 commits, last commit 2013-11-18 [scriptsharp repo; commits Atom feed].
- **JSIL** - "CIL to Javascript Compiler": transforms .NET CIL bytecode into JavaScript; MIT, 1.7k stars; archived 2022-08-24; last commit 2017-03-09 [JSIL repo; commits Atom feed].
- **CSharpToJavaScript / CSTOJS_CLI** (`TiLied`) - a library and dotnet CLI that translate C# to JavaScript (NuGet `TiLied.CSTOJS_CLI`); active, last commit 2026-11-27 [commits Atom feed; project description from search results].
- **Fable** - F# to JavaScript compiler; active (last commit 2026-12-17 per Atom feed) [Atom feed].
- **Haxe** - a multi-target language whose backends include C#; its input is Haxe, not JavaScript, and its C# backend emits C# from Haxe [awesome-transpilers list]. Active (last commit 2026-12-19 per Atom feed).

**Bridges, not converters.** Blazor's JavaScript interop lets a Blazor app "invoke JavaScript (JS) functions from .NET methods and .NET methods from JS functions"; calls are asynchronous and arguments are serialized with `System.Text.Json`; `[JSImport]`/`[JSExport]` interop is available for client-side components in ASP.NET Core on .NET 7 or later [Microsoft Learn, Blazor JS interop]. It is a call bridge inside a running app, not a translation of JavaScript into C#. The same is true of Edge.js, node-api-dotnet and Jering.Javascript.NodeJS (Section 3.9) and of Microsoft's `node-api-dotnet` JS-in-.NET hosting.

Sources: https://github.com/cshtml5/Bridge; https://github.com/curiosity-ai/h5; https://github.com/SharpKit/SharpKit; https://github.com/nikhilk/scriptsharp; https://github.com/sq/JSIL; https://github.com/TiLied/CSharpToJavaScript; https://github.com/fable-compiler/Fable; https://github.com/HaxeFoundation/haxe; https://raw.githubusercontent.com/milahu/awesome-transpilers/master/README.md; https://learn.microsoft.com/en-us/aspnet/core/blazor/javascript-interoperability/ (plus the Atom commit feeds listed above).

---

## 4. Gaps and observations

### 4.1 What no implementation does well

1. **JavaScript source to readable, maintainable C# source: nobody does it.** No maintained project takes general ECMAScript and emits idiomatic C#. The only production-grade tool in that family (UnityScript2CSharp) handled a statically typed Unity dialect and is frozen since 2022. Everything that "compiles JavaScript to .NET" emits IL assemblies, not C# source, and keeps a JavaScript runtime library alongside the generated code (JROC ships `JavaScriptRuntime.dll`).
2. **Conformance transparency is uneven.** Only Jint (99.9% of a pinned test262+ECMA-402 corpus including `staging`, 107 skipped) and JROC (96.82% of pinned ECMA-262 areas, excluding ECMA-402/staging) publish recent, checkable test262 numbers. Okojo claims "100% of baseline" without a visible numeric table in the pages fetched. Jurassic's ES6 table is explicitly "correct as of version 3.1" (2020) and its latest release is 3.2.9 (2025). NiL.JS and YantraJS publish no conformance figures. ClearScript and node-api-dotnet inherit an engine's behaviour but state no ECMAScript edition or test262 figure on their READMEs.
3. **`eval`, `with`, Annex B and dynamic code.** Compile-ahead engines give these up: JROC rejects general `eval` (0/347 `eval-code`; Annex B 56.63%); Okojo excludes direct `eval`, legacy and `with` from its baseline; YantraJS is strict-mode only. Interpreters (Jint) or native engines (V8) are the only options when code relies on them.
4. **Sandboxing hostile code in-process.** Jint says explicitly it "is not an operating-system security boundary" and its limits are cooperative. Jurassic warns about stack overflow and infinite loops unless limited. Native V8 bindings put a large native engine in-process. ScriptBox is the most restrictive design found (QuickJS-WASM, JSON-only boundary, time/memory/concurrency limits), but it deliberately forbids functions, BigInt, symbols and class instances from crossing the boundary.
5. **Intl / ECMA-402.** Jint implements `Intl` (and `Temporal`) with embedded data; YantraJS documents `Intl.DateTimeFormat` as unsupported; the other managed engines publish nothing on ECMA-402. JROC excludes ECMA-402 from its published test262 measure.
6. **WebAssembly, SharedArrayBuffer, threads.** Jint "declines WebAssembly by design" (16 of the 78 WinterTC members). Okojo has a WebAssembly package with a Wasmtime backend. No managed engine was found with a credible Workers/SharedArrayBuffer story.
7. **Native AOT and trimming.** Reflection-based interop between JS and CLR is the standard design (Jint `AllowClr`, Jurassic `ObjectInstance`, ClearScript host objects). Jint's project file documents real Native AOT gaps for runtime-type reflection paths; Okojo responds by making reflection interop an opt-in package; JROC emits IL ahead of time and targets .NET 10 with source generators where possible.
8. **Maintenance half-life.** IronJS (archived, last commit 2013), EcmaScript.Net (2018), RemObjects Script (2022), V8.NET (2019), QuickJS.NET (2021), Javascript.Net (C++/CLI, Windows-only, 2026 commit but old NuGet 2012) and Jurassic (ES6 frozen in 2020, one release in 2025) all stop at ES3/ES5 or partial ES6 or are dormant. The projects that are clearly alive in December 2026 are Jint, ClearScript, JavaScriptEngineSwitcher, YantraJS, NiL.JS, JROC, node-api-dotnet, ScriptBox and the experimental Okojo.

### 4.2 Common failure modes of the managed engines and compilers

- **Documentation drift.** YantraJS's README lists generators and async/await while its own `UNSUPPORTED.md` says generators are not possible; Jurassic's ES6 table is tied to v3.1 while v3.2.9 ships; NiL.JS's changelog stops in 2021 while 2.6.x releases continue; JROC's older NuGet description still calls it a prototype.
- **Incomplete ES6-era features.** Missing generators (Jurassic), missing arrow functions/destructuring/rest/spread (Jurassic), 4/8 Promise (Jurassic), partial Proxy internal traps (Jurassic), strict-mode-only (YantraJS), no `eval` (JROC, Okojo explicit; ancient engines by age).
- **Interop limited by type system.** Jurassic supports only a handful of .NET types across the boundary (`bool`, `int`, `double`, `string`, `Null`, `Undefined`, `ObjectInstance`). JavaScriptEngineSwitcher's common API exposes only `Undefined`, `Boolean`, `Int32`, `Double`, `String`. Managed engines that allow arbitrary CLR access (Jint `AllowClr`, YantraJS `ClrProxy`) pay for it in reflection, AOT and security complexity.
- **Two-heap / two-thread meshes.** With ClearScript, Javascript.Net, V8.NET, node-api-dotnet, Edge.js or Jering, values and exceptions cross a native or process boundary; lifetimes, threading and GC are split between heaps (or processes, for Jering).
- **Performance is workload-shaped.** Jint's own benchmark: prepared-script startup favours an interpreter (Jint 1.1 us vs V8 380 us on the minimal script), V8 wins long compute-heavy loops, YantraJS's IL wins two compute workloads where compilation cost is repaid, and Okojo's bytecode VM pays a large startup cost (1,154 us on the minimal script) [Jint docs, engine-comparison.md]. There is no single "fastest" option.

### 4.3 What a new JavaScript-to-C# converter would have to solve that existing ones do not

A source-level JS-to-C# translator must preserve ECMAScript semantics inside C# code, or ship a runtime that does so. The existing engine projects show what that entails:

- **Numbers and strings.** All JS numbers are IEEE-754 doubles with 32-bit bitwise coercions, `-0`, `NaN`, `Infinity`, and `BigInt`; JS strings are sequences of UTF-16 code units with lone surrogates and code-unit indexing. JROC's own mapping document shows the practical consequence: values are boxed `object`, `undefined` is CLR `null`, JS `null` is a sentinel enum, and numbers are `double` except where type inference proves an `int32` path [JavaScriptToDotNetTypeMapping.md]. C#-native code cannot simply use `int`, `decimal` or `string` naively.
- **Objects and prototypes.** JS property lookup walks a prototype chain and is affected by getters/setters, property descriptors, `Object.defineProperty`, proxy traps, symbol keys, property enumeration order, `delete`, `Object.freeze`/`seal`, and prototype mutation at runtime. JROC's prototype strategy admits the only tractable answer inside an AOT compiler: stay early-bound where the program cannot observe prototype changes, and fall back to late-bound runtime helpers when it can [PrototypeChainSupport.md].
- **Scopes, closures and `this`.** `var` hoisting, `let`/`const` temporal dead zone, block scope, per-call `arguments` (mapped in sloppy mode), `this` binding rules (`call`/`apply`/`bind`, arrow functions, method calls, `new`), `super`, `new.target`, direct vs indirect `eval`. JROC models lexical scopes as generated types and a "scopes ABI" passed into `__js_call__(object[] scopes, ...)` [JavaScriptToDotNetTypeMapping.md; CapturedVariables_ScopesABI.md listed in docs/compiler/Index.md].
- **Generators and async.** The CLR has no resumable functions; generators and `async`/`await` must be lowered into state machines, and the event loop, microtask ordering, `Promise` and timers must be provided by a runtime (YantraJS `UNSUPPORTED.md` cites exactly this CLR limitation; JROC has separate lowering specifications for async/await and synchronous generators [docs/compiler/Index.md]).
- **Modules.** ES modules (live bindings, cycles, top-level `await`, dynamic `import()`, `import.meta`) plus CommonJS `require`; JROC's test262 shows `import`/`export`/module-code at 100% and dynamic-import at 99.89% [Test262Conformance.md].
- **Regular expressions and Intl.** ECMAScript regex semantics (flags `y`, `u`, `v`, `d`, `s`, named groups, Annex B legacy syntax, lookbehind) are not identical to `System.Text.RegularExpressions`; Okojo built a "spec-compatible backtracking engine" and JROC's changelog includes legacy `RegExp.compile` and escape handling. ECMA-402 `Intl` requires large locale data (Jint embeds it; YantraJS omits `Intl.DateTimeFormat`).
- **`eval` and `Function`.** Dynamic code compilation cannot be reconciled with pure AOT without shipping a parser/interpreter in the runtime; JROC and Okojo exclude it, Jint supports it but disables "string compilation" in its untrusted profile.
- **Typed arrays and memory.** `ArrayBuffer`/typed arrays need byte-level layout, endianness, detached/resizable buffers; JROC's docs discuss `Int32Array` lowering and detached/shared buffer fallbacks. `SharedArrayBuffer`/`Atomics` imply real threads.
- **Exceptions, GC, realms.** JS exceptions (thrown values need not be Error objects) across the boundary, WeakMap/WeakRef/FinalizationRegistry semantics, realm identity.
- **Interop ergonomics.** Exposing .NET objects to JS (overload resolution, generics, indexers, events, extension methods) and JS objects to .NET with sensible marshalling, without losing AOT compatibility or creating a security hole; Jint, ClearScript, node-api-dotnet and YantraJS each solve this differently, and none claims to be a sandbox.
- **Conformance evidence.** A new converter would need test262 (and ideally ECMA-402) results, which only Jint and JROC currently publish in a checkable form.

### 4.4 Practical guidance

- **Run existing JS in a .NET process, managed and simple:** Jint (no native dependencies, broadest published conformance, active).
- **Run existing JS in a .NET process, V8/Node semantics needed:** ClearScript (V8, mature, MIT) or Microsoft.JavaScript.NodeApi (Node-API, both directions, Public Preview).
- **Need JavaScript compiled ahead of time to .NET IL:** JROC (active, test262 numbers published, `eval` unsupported) is the most transparent; YantraJS is active but its docs conflict; Jurassic only if ES5-level JavaScript suffices.
- **Need a second engine behind one API (for example a JS engine in a web framework):** JavaScriptEngineSwitcher with Jint, ClearScript V8 or YantraJS adapters.
- **Need an in-process sandbox for untrusted JS:** ScriptBox (QuickJS-WASM, strict opt-in API, JSON-only boundary), understanding its restrictions.
- **Need JavaScript translated to C# source:** no maintained tool; budget for manual porting or LLM-assisted translation with review.

---

## 5. Sources

All URLs below were fetched on 2026-12-20 (via an HTTP fetch tool or `curl`). Web search was used for discovery and the resulting primary pages were then fetched. Atom feeds (`commits/*.atom`, `releases.atom`) were used only to read commit/release dates.

**Jint**
- https://github.com/sebastienros/jint - README, features, test262/WinterTC/WPT figures, branches policy, benchmarks, untrusted-code profile, licence, stars.
- https://raw.githubusercontent.com/sebastienros/jint/main/README.md - raw README (quotes, quick-start snippets).
- https://raw.githubusercontent.com/sebastienros/jint/main/Jint/Jint.csproj - target frameworks on `main`, `Acornima` package reference, embedded Intl data, Native AOT notes.
- https://raw.githubusercontent.com/sebastienros/jint/main/docs/guide/engine-comparison.md - engine taxonomy (Jint, NiL.JS, Okojo, YantraJS, ClearScript), benchmark table, methodology and limits.
- https://www.nuget.org/packages/Jint - 4.18.2, published 2026-11-30, 42.6M downloads, target frameworks, BSD-2-Clause.
- https://github.com/sebastienros/jint/releases.atom - v4.18.2 date 2026-11-30.
- https://github.com/sebastienros/jint/commits/main.atom - latest commit 2026-12-19.
- https://github.com/adams85/acornima - Acornima parser repository (fetched page).
- https://www.nuget.org/packages/Acornima/1.0.0 - Acornima description (search result).

**Jurassic**
- https://github.com/paulbartrum/jurassic - README features, ES6 status table, 952 stars, 692 commits, MIT.
- https://raw.githubusercontent.com/paulbartrum/jurassic/master/README.md - raw README and ES6 table.
- https://www.nuget.org/packages/Jurassic - 3.2.9 published 2025-02-04, 3.2M downloads, .NET Standard 2.0.
- https://github.com/paulbartrum/jurassic/commits/master.atom - last commit 2025-02-04.
- https://raw.githubusercontent.com/wiki/paulbartrum/jurassic/Home.md - wiki contents list.
- https://raw.githubusercontent.com/wiki/paulbartrum/jurassic/Exposing-a-.NET-class-to-JavaScript.md - `ObjectInstance`, `[JSFunction]`, `SetGlobalValue`, example.
- https://raw.githubusercontent.com/wiki/paulbartrum/jurassic/Threading-and-concurrency.md - thread-safety statement.
- https://raw.githubusercontent.com/wiki/paulbartrum/jurassic/Safely-executing-user-provided-scripts.md - isolation, `RecursionDepthLimit`.
- https://raw.githubusercontent.com/wiki/paulbartrum/jurassic/Supported-types.md - supported .NET types table.

**NiL.JS**
- https://github.com/nilproject/NiL.JS - README, licence, targets, stars, commits.
- https://raw.githubusercontent.com/nilproject/NiL.JS/develop/README.md - "ECMAScript 6.0 (ES2015)", "AI Free" note, `Context.Eval` example.
- https://raw.githubusercontent.com/nilproject/NiL.JS/develop/changelog.md - changelog entries (modules, dynamic import, interop features, top entry 2021).
- https://www.nuget.org/packages/NiL.JS - 2.6.1725 published 2026-10-31, targets, BSD-3-Clause, 718K downloads.
- https://github.com/nilproject/NiL.JS/commits/develop.atom - last commit 2026-11-22.
- https://github.com/nilproject/NiL.JS/releases.atom - release 2.6.1725 dated 2026-10-31.
- https://github.com/nilproject/NiL.JS/tree/develop - repository layout.
- https://github.com/nilproject/NiL.JS/tree/develop/Examples - example titles.

**YantraJS**
- https://github.com/yantrajs/yantra - README, features, roadmap, stars, commits.
- https://raw.githubusercontent.com/yantrajs/yantra/main/README.md - raw README (feature list, packages, special thanks).
- https://raw.githubusercontent.com/yantrajs/yantra/main/UNSUPPORTED.md - unsupported features list (Intl.DateTimeFormat, generators statement, precision, finally).
- https://raw.githubusercontent.com/wiki/yantrajs/yantra/Expression-Compiler.md - `YExpression` IL compilation.
- https://raw.githubusercontent.com/wiki/yantrajs/yantra/JavaScript-Engine-Example.md - `JSContext`, `JSFunctionDelegate`, `Arguments`, `ClrProxy`, `clr` module, type mapping, async/SynchronizationContext.
- https://www.nuget.org/packages/YantraJS.Core - 1.2.515 published 2026-12-01, targets, Apache-2.0, 436.9K downloads.
- https://github.com/yantrajs/yantra/commits/main.atom - last commit 2026-12-01 ("async in progress").
- https://github.com/yantrajs/yantra/releases.atom - v1.2.515.
- https://github.com/yantrajs/yantra/tree/main/YantraJS.Core - folder listing (Parser, FastParser, Emit, CodeGen, LambdaGen, LinqExpressions).

**Okojo**
- https://github.com/akeit0/okojo - README, architecture, test262 claim, interop, limitations, stars/commits.
- https://www.nuget.org/packages/Okojo - 0.1.2-preview.1 published 2026-04-18, history, .NET 10, MIT, 20.1K downloads.
- https://github.com/akeit0/okojo/commits/main.atom - last commit 2026-11-19.

**JROC (js2il)**
- https://github.com/tomacox74/js2il - repository page and README; stars, commits, Apache-2.0.
- https://raw.githubusercontent.com/tomacox74/js2il/master/README.md - JROC README, usage, CLI options, packages, compatibility.
- https://raw.githubusercontent.com/tomacox74/js2il/master/CHANGELOG.md - v0.12.41 (2026-12-02) release notes.
- https://raw.githubusercontent.com/tomacox74/js2il/master/docs/compiler/Index.md - compiler design documents list.
- https://raw.githubusercontent.com/tomacox74/js2il/master/docs/compiler/TwoPhaseCompilationPipeline.md - AST→HIR→LIR→IL pipeline, legacy generator removal.
- https://raw.githubusercontent.com/tomacox74/js2il/master/docs/compiler/JavaScriptToDotNetTypeMapping.md - emitted .NET shapes, scope-as-class, runtime value representation (`object` boxing, `JsNull`, `double`).
- https://raw.githubusercontent.com/tomacox74/js2il/master/docs/compiler/EvalSupportDesign.md - general `eval` rejected at compile time.
- https://raw.githubusercontent.com/tomacox74/js2il/master/docs/compiler/PrototypeChainSupport.md - early-bound vs late-bound prototype strategy.
- https://raw.githubusercontent.com/tomacox74/js2il/master/docs/ECMA262/Index.md - ECMA-262 coverage status, test262 summary (96.82%).
- https://raw.githubusercontent.com/tomacox74/js2il/master/docs/ECMA262/Test262Conformance.md - per-area and per-feature test262 table.
- https://raw.githubusercontent.com/tomacox74/js2il/master/docs/runtime/Index.md - runtime design documents list.
- https://raw.githubusercontent.com/tomacox74/js2il/master/src/Jroc.Core/Jroc.Core.csproj - `net10.0`, `Acornima` reference.
- https://raw.githubusercontent.com/tomacox74/js2il/master/src/JavaScriptRuntime/JavaScriptRuntime.csproj - runtime project references.
- https://www.nuget.org/packages/jroc - 0.12.41 published 2026-12-02, net10.0, Apache-2.0, 12.8K downloads.
- https://www.nuget.org/packages/js2il - 0.9.27 published 2026-06-05, prototype note, .NET 10.0.
- https://github.com/tomacox74/js2il/commits/master.atom - last commit 2026-12-16.
- https://github.com/tomacox74/js2il/releases.atom - v0.12.41 dated 2026-12-02.

**ClearScript**
- https://github.com/ClearFoundry/ClearScript - README, engines (V8, JScript, VBScript), host API, packaging, targets, platforms, MIT, stars, commits; confirms no code blocks in README.
- https://www.nuget.org/packages/Microsoft.ClearScript.V8 - 7.5.1.1 published 2026-09-04, version history, targets, 26.5M downloads.
- https://github.com/ClearFoundry/ClearScript/releases.atom - 7.5.1.1 and 7.5.1 release dates.
- https://github.com/ClearFoundry/ClearScript/commits/main.atom - last commit 2026-11-11.

**Microsoft.JavaScript.NodeApi**
- https://github.com/microsoft/node-api-dotnet - repository page, Public Preview status, 282 commits, MIT.
- https://raw.githubusercontent.com/microsoft/node-api-dotnet/main/docs/overview.md - two directions, Node-API basis, minimal examples, feature list.
- https://www.nuget.org/packages/Microsoft.JavaScript.NodeApi - 0.9.47 published 2026-12-03, target frameworks, 1.0M downloads.
- https://github.com/microsoft/node-api-dotnet/commits/main.atom - last commit 2026-12-10.

**JavaScriptEngineSwitcher**
- https://github.com/Taritsyn/JavaScriptEngineSwitcher - repository page, adapters, target frameworks, Apache-2.0, 984 commits.
- https://raw.githubusercontent.com/Taritsyn/JavaScriptEngineSwitcher/master/README.md - adapter list, unified types, users list.
- https://www.nuget.org/packages/JavaScriptEngineSwitcher.Core - 3.31.0 published 2026-02-23, 21.1M downloads.
- https://github.com/Taritsyn/JavaScriptEngineSwitcher/commits/master.atom - last commit 2026-12-01.

**ScriptBox, QuickJSharp, QuickJS.NET**
- https://github.com/Frederik91/ScriptBox - README (QuickJS-WASM, attribute registration, limits, JSON boundary, MIT, 121 commits).
- https://github.com/Frederik91/ScriptBox/commits/main.atom - last commit 2026-10-29.
- https://github.com/the-byte-bender/QuickJSharp - README, MPL-2.0, 22 commits, 5 stars.
- https://github.com/the-byte-bender/QuickJSharp/commits/master.atom - last commit 2026-03-28.
- https://www.nuget.org/packages/QuickJS.NET - 0.0.3 published 2021-05-24, QuickJS 2021-03-27, MIT, targets.

**Javascript.Net, V8.NET, Edge.js, Jering.Javascript.NodeJS**
- https://github.com/JavascriptNet/Javascript.Net - C++/CLI V8 binding, V8 9.8.177.4, .NET 8, BSD-2-Clause, 830 stars.
- https://github.com/JavascriptNet/Javascript.Net/commits/master.atom - last commit 2026-03-13.
- https://www.nuget.org/packages/Noesis.Javascript - 0.7.1 published 2012-07-08.
- https://github.com/rjamesnw/v8dotnet - README, LGPL-2.1, 157 stars.
- https://github.com/rjamesnw/v8dotnet/commits/master.atom - last commit 2019-09-11 ("v1.1.4").
- https://www.nuget.org/packages/V8.Net - 1.1.8 published 2019-09-11.
- https://github.com/agracio/edge-js - README, MIT, 840 stars.
- https://github.com/agracio/edge-js/commits/master.atom - last commit 2026-12-12.
- https://www.nuget.org/packages/EdgeJs - 22.12.0 published 2024-12-27.
- https://github.com/tjanczuk/edge/commits/master.atom - last commit 2024-11-14.
- https://github.com/JeringTech/Javascript.NodeJS - README, Apache-2.0, 482 stars.
- https://github.com/JeringTech/Javascript.NodeJS/commits/master.atom - last commit 2024-02-08.
- https://www.nuget.org/packages/Jering.Javascript.NodeJS - 7.0.0 published 2023-09-16.

**Legacy managed engines**
- https://github.com/fholm/IronJS - README, ECMAScript 3.0 on DLR, archived 2025-01-27, Apache-2.0, 681 stars.
- https://github.com/fholm/IronJS/commits/master.atom - last commit 2013-12-31.
- https://www.nuget.org/packages/IronJS.Runtime - 1.16.1, page date 2023-11-08.
- https://www.nuget.org/packages/EcmaScript.Net - 2.0.0 published 2018-07-21, description.
- https://github.com/remobjects/script - README (ECMAScript 1.5 engine for .NET and Mono, BSD-3-Clause, 44 stars).
- https://github.com/remobjects/script/commits/master.atom - last commit 2022-07-28.
- https://en.wikipedia.org/wiki/JScript - JScript .NET history and status.

**Source-to-source converters and discovery lists**
- https://github.com/Unity-Technologies/unityscript2csharp - repo page, MIT, 150 stars, 232 commits.
- https://github.com/Unity-Technologies/unityscript2csharp/commits/master.atom - last commit 2022-01-17.
- https://discussions.unity.com/t/unityscript-2-csharp-conversion-tool/673905 - announcement 2017-08-11 and limitations.
- https://github.com/ccxt/ast-transpiler - README, archived 2026-12-15, MIT, 79 stars.
- https://github.com/ccxt/ast-transpiler/commits/master.atom - last commit 2026-12-13.
- https://github.com/rollrat/typescript-to-csharp-transpiler - README, 28 commits, 5 stars.
- https://github.com/rollrat/typescript-to-csharp-transpiler/commits/main.atom - last commit 2022-08-27.
- https://github.com/Box-Of-Hats/vscode-ts-to-cs - README, 25 commits, 12 stars.
- https://github.com/kthompson/sharpify - README, 6 commits, 4 stars, MIT.
- https://github.com/kthompson/sharpify/commits/main.atom - last commit 2015-06-16.
- https://github.com/ChristmasCatt/JS-to-CSharp-Converter - repo page.
- https://www.codeconvert.ai/javascript-to-csharp-converter - AI-based converter landing page.
- https://github.com/jarble/list-of-transpilers - discovery list (Sharpify entry).
- https://raw.githubusercontent.com/milahu/awesome-transpilers/master/README.md - discovery list (OneLang, Haxe, multi-target compilers).

**Reverse direction and bridges**
- https://github.com/cshtml5/Bridge - C# to JavaScript compiler fork, Apache-2.0, 5,539 commits.
- https://github.com/cshtml5/Bridge/commits/master.atom - last commit 2019-06-17.
- https://github.com/curiosity-ai/h5 - README, archived 2026-07-30, Apache-2.0, 292 stars.
- https://github.com/curiosity-ai/h5/commits/main.atom - last commit 2026-07-30.
- https://github.com/SharpKit/SharpKit - repo page, MIT, 197 stars.
- https://github.com/SharpKit/SharpKit/commits/master.atom - last commit 2024-11-14.
- https://github.com/nikhilk/scriptsharp - repo page, Apache-2.0, 681 stars.
- https://github.com/nikhilk/scriptsharp/commits/cc.atom - last commit 2013-11-18.
- https://github.com/sq/JSIL - repo page, MIT, archived 2022-08-24, 1.7k stars.
- https://github.com/sq/JSIL/commits/master.atom - last commit 2017-03-09.
- https://github.com/TiLied/CSharpToJavaScript/commits/master.atom - last commit 2026-11-27 (description from search results).
- https://github.com/fable-compiler/Fable/commits/main.atom - last commit 2026-12-17.
- https://github.com/HaxeFoundation/haxe/commits/development.atom - last commit 2026-12-19.
- https://learn.microsoft.com/en-us/aspnet/core/blazor/javascript-interoperability/ - Blazor JS interop description, `[JSImport]`/`[JSExport]`, `System.Text.Json` serialization.

---

## 6. Unverified / could not confirm

- **YantraJS generator and async support.** The README lists "Generators, iterators, for..of" and "Async/Await"; `UNSUPPORTED.md` says single-threaded generators are not possible with the current CLR expression-tree approach and that Intl.DateTimeFormat is unsupported; the latest commit is "async in progress". Which is true today was not determined. Proxy, Reflect, private class fields, typed arrays, `eval` and regex support are not documented on the fetched README page.
- **Okojo's "100% of test262 baseline" claim.** The README page fetched contains no numeric pass table; the exact pass count and the definition of "baseline" skips could not be checked. Its NuGet packages were last published 2026-04-18 even though commits continue to 2026-11-19; whether newer builds are distributed elsewhere was not verified.
- **NiL.JS coverage.** Only the "ES2015" claim, a 2021-era changelog and example titles were available; specific support for Proxy, Reflect, private fields, BigInt, typed arrays, `Intl`, generators, async/await and `eval`, and the concrete interop API names, could not be confirmed.
- **Jurassic coverage beyond the v3.1 table.** Async/await, modules, BigInt and `eval` are not addressed in the README table; whether v3.2.x improved any ES6 rows was not verified. No test262 figures exist in the fetched sources.
- **Conformance of native bindings.** ClearScript's README states no V8 version, ECMAScript edition or test262 result; the bundled V8 version was not verified. node-api-dotnet publishes no conformance figures of its own.
- **Jint's 99.9% figure scope.** The README explicitly includes `staging` proposals and `annexB` in the test262 corpus, with 107 skipped cases; it is not a pure ECMA-262 result and was not independently re-run. The individual feature list (Proxy, Reflect, private fields, BigInt, typed arrays, regex) is not enumerated in the README and was not checked one by one.
- **Jint 4.16 vs 4.18.2.** The README on `main` says "The `4.x` branch is the maintenance lane for Jint 4.16" while NuGet lists 4.18.2 (2026-11-30) as latest; the branch/version relationship was not resolved. The target frameworks listed on NuGet for 4.18.2 (net462, net8.0, netstandard2.0) differ from those in the `main` project file (net472, netstandard2.0/2.1, net10.0, net11.0); presumably different branches, not verified further.
- **Javascript.Net V8 version.** The README says "V8 version 9.8.177.4 via NuGet packages" while the latest commit title in the Atom feed (2026-03-13) reads "Update V8 to 9.3.345.3"; which version the current master builds against was not resolved.
- **V8.NET version mismatch.** NuGet `V8.Net` is 1.1.8 (2019-09-11) while the last commit (also 2019-09-11) is titled "v1.1.4"; not reconciled.
- **IronJS NuGet `IronJS.Runtime` 1.16.1** shows a 2023-11-08 page date although the repository was archived (2025-01-27) after a last commit in 2013; who published the 2023 package and what it contains was not verified.
- **EcmaScript.Net.** Only NuGet metadata was verified (2.0.0, 2018-07-21, description "a custom modified version of the EcmaScript code, mainly created for YUICompressor.NET"). Its source repository, licence, ECMAScript coverage and the often-repeated "C# port of Rhino" description were not confirmed from a primary source.
- **vscode-ts-to-cs.** Licence and last-commit date were not shown on the fetched repository page.
- **CodingFleet and FavTutor** AI converters appeared only in search results; their pages were not fetched and their capabilities are unverified.
- **Reverse-direction projects.** CSharpToJavaScript/CSTOJS_CLI and Fable were verified only via commit Atom feeds and search-result descriptions; their pages were not fetched. The "Transpose" successor to h5 was mentioned in the h5 README summary but its repository was not verified. The canonical Bridge.NET repository URL (`bridgedotnet/Bridge`) returned HTTP 404; only the `cshtml5/Bridge` fork was fetched.
- **Progsbase and universal-transpiler** (multi-language conversion services/tools mentioned in the awesome-transpilers list) were not verified and are not counted.
- **Duktape on .NET.** Searches found no verifiable .NET binding for Duktape; nothing is listed for it.
- **Blazor/.NET interop specifics** (for example synchronous interop limits, serialization details beyond the fetched page) were taken only from the fetched Microsoft Learn overview page.
- **JScript .NET.** The historical claims come from Wikipedia's JScript article; Microsoft's own documentation was not fetched.