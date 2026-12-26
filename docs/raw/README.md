# Research: language specifications and JavaScript converters

Research snapshot: **20 December 2026**. Everything here was gathered from live sources fetched on that date, except the lifetime-management series, which was gathered on **26 December 2026**.

## What is in this directory

| Document | Subject | One-line finding |
|---|---|---|
| [javascript.md](javascript.md) | The ECMAScript specification (ECMA-262) | Latest published edition is the 17th (June 2026, ECMAScript 2026); the living draft is the 2027 edition. |
| [cpp.md](cpp.md) | The C++ standard (ISO/IEC 14882) | Latest published edition is C++23 (ISO/IEC 14882:2024). **C++26 is not published**: its first ISO ballot failed in October 2026 and a second ballot is pending. |
| [csharp.md](csharp.md) | The C# specification (ECMA-334) | The shipped language is C# 15 (November 2026), but the latest published standard is the 7th edition (C# 7, December 2023) and the public draft is a C# 14 alpha. |
| [comparison.md](comparison.md) | The three specifications side by side | How they differ in currency, governance, writing style, type and memory models, and library boundary. |
| [converters/](converters/) | JavaScript-to-other-language converters | Seven documents covering C/C++, C#, Java, Python and Ruby, Go and Rust, PHP and Lua, and WebAssembly. |
| [formal-verification/](formal-verification/) | Formal verification of compilers, runtimes, semantics, and Rattle | Eighteen documents: six first-pass surveys, eight 2026 deep dives, and four Rattle + `babel` lane investigations. |
| [lifetime-management/](lifetime-management/) | JavaScript lifetime management, for a compiler design (snapshot of 26 December 2026) | Six documents: [one report](lifetime-management/javascript-lifetime-management.md) and its five research notes. ECMA-262 requires no garbage collection and makes collection observable only through `WeakRef` and `FinalizationRegistry`; every JavaScript system on .NET that was examined leaves objects to the CLR collector; native back ends split between tracing, counting, never freeing and ownership inference. |

## The specification documents

Each one covers the same ground: what the specification is, where to find it, its clause-by-clause structure, how it is written (grammar notation, normative language, how semantics are expressed), how it evolves, related specifications, a glossary, sources, and an "Unverified" section.

- **[javascript.md](javascript.md)** — ECMA-262, 17th edition, June 2026. Structure: clauses 1–29 plus Annexes A–F. The TC39 staged process (0, 1, 2, 2.7, 3, 4). Features of the 2025 and 2026 editions, and what is in the 2027 draft (Temporal, Explicit Resource Management). Where the language ends: ECMA-402 (`Intl`), ECMA-404 (JSON), the WHATWG standards, Node.js.
- **[cpp.md](cpp.md)** — ISO/IEC 14882. Structure of the current draft: clauses 1–15 (core language), 16–33 (library), Annexes A–G. Stable names and how to cite them. The C++26 timeline: technical work completed March 2026, DIS ballot disapproved 23 October 2026, re-completed at Búzios on 21 November 2026 (111–9–8), second DIS ballot pending. The claim that the library was split into ISO/IEC 14882-1/-2 was searched for and **no evidence was found**.
- **[csharp.md](csharp.md)** — ECMA-334 and its Microsoft-maintained draft. The three artefacts (the Ecma standard, the `dotnet/csharpstandard` draft on Microsoft Learn, and the `dotnet/csharplang` design records) and how a feature moves through them. Chapter numbering across editions. Version history 1.0 to 15. Why the standard lags the language.
- **[comparison.md](comparison.md)** — Read this first if you want the differences rather than the details: at-a-glance table, governance, document structure, normative style, type systems and memory models, library boundaries, conformance, and related standards.

## The converter documents

Scope: implementations that take JavaScript as input and target another language or runtime, by translating it (source-to-source transpilers, AOT compilers, bytecode compilers) or by running it (embedded engines, bindings, bridges). JavaScript-to-JavaScript tools (Babel, SWC, esbuild, TypeScript, Terser) are out of scope. The reverse direction is listed briefly in each document because it dominates search results.

| Document | Targets | Entries | Best source-to-source option | What dominates in practice |
|---|---|---|---|---|
| [js-to-c-cpp.md](converters/js-to-c-cpp.md) | C, C++, native code | 41 | `ts2c` (about 70% of ES3 → C89), `jspp`, `JS-CMP` (subsets) | Embedding V8, SpiderMonkey, JavaScriptCore, QuickJS, Duktape; full-language AOT via Static Hermes or Porffor, which ship a runtime |
| [js-to-csharp.md](converters/js-to-csharp.md) | C#, .NET IL | 26 (+8 reverse) | None maintained for general ECMAScript | Engines and bindings: Jint (99.9% of its pinned test262 corpus), ClearScript (V8), JROC (JS → IL, 96.82%) |
| [js-to-java.md](converters/js-to-java.md) | Java source, JVM bytecode | 19 (+10 reverse) | GaltaJS (JS → Java source, but the output is a thin layer over its own runtime) | Engines and bindings: GraalJS, Javet (V8), Nashorn, Rhino, QuickJS bindings |
| [js-to-python-ruby.md](converters/js-to-python-ruby.md) | Python, Ruby | 18 Python, 9 Ruby (+10 reverse) | Js2Py (ES5.1, unmaintained, CVE-2024-28397 unpatched); no JS → Ruby transpiler | Embedding V8 (mini-racer, mini_racer), SpiderMonkey (PythonMonkey), QuickJS |
| [js-to-go-rust.md](converters/js-to-go-rust.md) | Go, Rust | 19 Go, 14 Rust (+reverse) | None maintained (Godzilla dormant since 2017; a Rust stub) | Pure-language engines (Ekuma, go-quickjs, goant, Boa, Brimstone) and native bindings (v8go, rusty_v8, rquickjs) |
| [js-to-php-lua.md](converters/js-to-php-lua.md) | PHP, Lua | 14 PHP, 9 Lua transpilers + 6 Lua embeddings (+12 reverse) | `endel/js2php` (ES5-era, "do not use it"), CASTL for Lua (ES5, last release 2017) | Embedding V8 (`v8js`) or QuickJS in PHP; nothing mature for Lua |
| [js-to-wasm.md](converters/js-to-wasm.md) | WebAssembly | 17 (+runtimes) | JS² (88.1% of test262, research prototype) | An engine compiled to Wasm: Javy (QuickJS), ComponentizeJS + StarlingMonkey (SpiderMonkey) |

### The finding common to all seven

**No maintained, general-purpose tool translates modern JavaScript into idiomatic source in any of the surveyed target languages.** What exists instead falls into three groups:

1. **Embedded engines and bindings.** The production answer everywhere. You get real ECMAScript semantics; you do not get source in the target language.
2. **AOT compilers that ship a runtime** — Static Hermes, Porffor, JROC, Rhino's `jsc`, GaltaJS. They produce IL, bytecode, or source that is a thin layer over a JavaScript runtime, not code a person would maintain.
3. **Subset transpilers** — ts2c, NectarJS/Nerd, js2php, CASTL, Godzilla. They cover ES3/ES5-era subsets and are mostly dormant; apart from CASTL (which implements `eval()`/`Function()` by bundling a Lua-compiled copy of itself plus Esprima and offers basic `--node` `require`), none handles Node.js APIs, `eval`, `Proxy` or dynamic `require`.

The reasons are the same in every document: JavaScript's value model (doubles with `-0`/`NaN`, UTF-16 strings with lone surrogates, `BigInt`), prototype chains and property descriptors, closures over mutable bindings, exceptions that can be any value, the job queue and microtask ordering, garbage collection with cycles, and regular expressions that are not the target language's. A converter must either restrict the input to a typed subset or ship most of a JavaScript engine.

## How to read these documents

- **Sources.** Every primary research document (except `comparison.md`, which synthesises `javascript.md`, `cpp.md`, and `csharp.md`) lists the URLs or local repositories it was built from. Dates, versions, licences and status were read on 20 December 2026.
- **Project claims.** Conformance figures (test262 percentages, benchmark tables) are the projects' own reports unless stated otherwise. No test suite or benchmark was run for this research.
- **Unverified items.** Each document ends with an "Unverified / could not confirm" section listing what could not be checked and where sources disagree.
- **Corrections applied during review.** Three points were corrected after the first draft: QuickJS is described as supporting ES2025 (per bellard.org/quickjs), not ES2020; C++26 is not published and its ballot history is recorded; and the ISO/IEC 14882-1/-2 library split is marked unverified.

## Notes on scope when gathered

- At the time these raw research documents were originally gathered, no implementation had yet been built; see the repository root (`sources/`, `docs/verification-plan/`) for the verified compiler implementation added afterward.
- The 30 files of the 20 December 2026 snapshot are tracked in git on `main`. The six files of `lifetime-management/` were added on 26 December 2026.
- The lifetime-management series has its own date: its statements about the web are as of 26 December 2026, and the report carries the citations.
- ISO catalogue pages (iso.org) refuse automated fetches; C++ edition facts come from isocpp.org, open-std.org, cppreference and the official ISO/IEC preview PDF.
