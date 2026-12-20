---
title: JavaScript to C#
type: source
summary: 26 implementations on .NET; no maintained ECMAScript-to-C# source transpiler exists, and engines and bindings dominate.
tags: [converters, csharp, engine, aot]
sources: [raw/converters/js-to-csharp.md]
updated: 2026-12-20
---

# JavaScript to C#

Covers implementations that take JavaScript to C# source or .NET assemblies, and implementations that run JavaScript inside a .NET process. The raw document has six sections.

## What was found

| Category | Count | Projects |
|---|---|---|
| Source-to-source or JS-derived-to-C# emitters | 6 | UnityScript2CSharp, ccxt/ast-transpiler, rollrat/typescript-to-csharp-transpiler, vscode-ts-to-cs, sharpify, JS-to-CSharp-Converter |
| JavaScript (or JS-dialect)-to-.NET-IL compilers | 5 | JROC (formerly js2il), YantraJS, Jurassic, IronJS, JScript .NET |
| Managed interpreters, bytecode VMs and .NET/Mono engines | 5 | Jint, NiL.JS, Okojo, EcmaScript.Net, RemObjects Script |
| Native engine bindings and Node.js bridges | 9 | ClearScript, Microsoft.JavaScript.NodeApi, Javascript.Net, V8.NET, QuickJS.NET, QuickJSharp, ScriptBox, Edge.js, Jering.Javascript.NodeJS |
| Engine-switcher facade | 1 | JavaScriptEngineSwitcher |

Eight reverse-direction tools are listed separately.

## The state of the art

- **No maintained, general-purpose ECMAScript-to-C# source transpiler exists.** The only production-grade tool in that family, UnityScript2CSharp, converted UnityScript (a statically typed dialect) and has had no commits since January 2022. Everything that "compiles JavaScript to .NET" emits IL assemblies and ships a JavaScript runtime library alongside.
- **Most complete managed option: Jint.** A pure-.NET interpreter with no native dependencies. Its README reports 99.9% (102,585 / 102,692) on a pinned test262 + ECMA-402 corpus generated from `annexB`, `built-ins`, `intl402`, `language` and `staging`, with 107 cases skipped. It implements `Intl` and `Temporal`. NuGet 4.18.2 was published 2026-11-30.
- **V8 semantics with a native dependency: ClearScript** (NuGet 7.5.1.1, 2026-09-04) and **Microsoft.JavaScript.NodeApi** (Public Preview, 0.9.47, 2026-12-03).
- **Managed compilers to IL**: JROC reports 96.82% (46,708 / 48,241) of its pinned test262 corpus, with `eval` deliberately unsupported (0/347 `eval-code` tests) and Annex B at 56.63%; YantraJS is active; Jurassic is complete for ES3/ES5 with partial ES6.
- **Sandboxing**: no managed engine is an operating-system security boundary. ScriptBox is the most restrictive design (QuickJS-WASM, JSON-only boundary) but forbids functions, BigInt, symbols and class instances from crossing.

## What a new converter would have to solve

The raw document's §4.3 lists it in detail: IEEE-754 doubles with 32-bit bitwise coercions and UTF-16 strings with lone surrogates; prototype chains, property descriptors and proxies; `var` hoisting, temporal dead zone, `this` binding; generators and `async`/`await` lowered to state machines with a runtime event loop; ES modules with live bindings; ECMAScript regular expressions (not `System.Text.RegularExpressions`); `eval` and `Function`; typed arrays; exceptions, garbage collection and realms; and interop ergonomics. Only Jint and JROC publish checkable test262 numbers.

## Practical guidance (from the raw document)

| Need | Option |
|---|---|
| Run existing JS in .NET, managed and simple | Jint |
| V8 or Node semantics | ClearScript or Microsoft.JavaScript.NodeApi |
| JS compiled ahead of time to .NET IL | JROC (most transparent); YantraJS (docs conflict); Jurassic (ES5 level) |
| Several engines behind one API | JavaScriptEngineSwitcher |
| In-process sandbox for untrusted JS | ScriptBox, with its restrictions |
| JavaScript translated to C# source | No maintained tool; manual porting or LLM-assisted translation with review |

The pipelines of these tools, stage by stage, are in [JavaScript to C++ and C#: the conversion path](../analyses/js-to-cpp-csharp-path.md).

## Related pages

- [JavaScript to C++ and C#: the conversion path](../analyses/js-to-cpp-csharp-path.md) — the six routes, stage by stage.
- [Converter landscape](../analyses/converter-landscape.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)
- [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [AOT compilers](../concepts/aot-compilers.md) · [Embedded engines](../concepts/embedded-engines.md)
- [JavaScript engines](../entities/javascript-engines.md) · [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md)
- [C# specification](csharp-spec.md)
- [Formal verification for a JavaScript-to-C++/C# converter](../analyses/formal-verification-for-js-converters.md) · [Verified source-to-source transformation](source-to-source-verification.md) · [JavaScript formal semantics](javascript-formal-semantics.md)

## Sources

- [raw/converters/js-to-csharp.md](../../raw/converters/js-to-csharp.md) — §1 summary, §2 landscape table, §3 detail, §4 gaps and guidance, §6 unverified.

## Unverified

- **Jint's 99.9% figure** includes `staging` and `annexB` and was not re-run; its feature list is not enumerated in the README.
- **Jint versions**: the `main` README calls 4.16 the maintenance lane while NuGet lists 4.18.2 as latest; the relationship was not resolved.
- **Okojo's "100% of test262 baseline"** has no visible numeric table.
- **YantraJS**: its README lists generators and `async`/`await` while its `UNSUPPORTED.md` says generators are not possible.
- **ClearScript** states no V8 version, ECMAScript edition or test262 result.
- **Javascript.Net**: README says V8 9.8.177.4, latest commit title says 9.3.345.3.
- **V8.NET**: NuGet 1.1.8 vs a commit titled v1.1.4.
