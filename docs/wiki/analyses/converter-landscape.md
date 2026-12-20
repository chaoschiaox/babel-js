---
title: Converter landscape
type: analysis
summary: All seven converter targets in one table — what exists, the best source-to-source option, what dominates in practice, and the one finding they share.
tags: [converters, engine, aot, transpiler, wasm]
sources: [raw/converters/js-to-c-cpp.md, raw/converters/js-to-csharp.md, raw/converters/js-to-java.md, raw/converters/js-to-python-ruby.md, raw/converters/js-to-go-rust.md, raw/converters/js-to-php-lua.md, raw/converters/js-to-wasm.md]
updated: 2026-12-20
---

# Converter landscape

The seven converter documents, in one place. Scope: implementations that take JavaScript as input and target another language or runtime, by translating it or by running it. JavaScript-to-JavaScript tools are out of scope. The reverse direction is listed briefly in each raw document.

## The shared finding

**No maintained, general-purpose tool translates modern JavaScript into idiomatic source in any of the surveyed target languages.** What exists falls into three groups:

1. **Embedded engines and bindings.** The production answer everywhere. Real ECMAScript semantics; no source in the target language.
2. **AOT compilers that ship a runtime** — Static Hermes, Porffor, JROC, Rhino's `jsc`, GaltaJS, JS². They produce native code, IL, bytecode, or source that is a thin layer over a JavaScript runtime, not code a person would maintain.
3. **Subset transpilers** — ts2c, NectarJS/Nerd, js2php, CASTL, Godzilla. ES3/ES5-era subsets, mostly dormant; apart from CASTL (which bundles a Lua-compiled copy of itself plus Esprima for `eval()`/`Function()` and basic `--node` `require`), none handles Node.js APIs, `eval`, `Proxy` or dynamic `require`.

The reason is the same in every document and is set out in [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md).

## The seven targets

| Target | Entries | Best source-to-source option | What dominates in practice | Source page |
|---|---|---|---|---|
| C, C++, native | 41 | ts2c (about 70% of ES3 → C89), jspp, JS-CMP (subsets) | Embedding V8, SpiderMonkey, JavaScriptCore, QuickJS, Duktape; full-language AOT via Static Hermes or Porffor, which ship a runtime | [C/C++](../sources/js-to-c-cpp.md) |
| C#, .NET | 26 (+8 reverse) | None maintained for general ECMAScript | Engines and bindings: Jint (99.9% of its pinned corpus), ClearScript (V8), JROC (JS → IL, 96.82%) | [C#](../sources/js-to-csharp.md) |
| Java, JVM | 19 (+10 reverse) | GaltaJS (JS → Java source, a thin layer over its own runtime) | Engines and bindings: GraalJS, Javet (V8), Nashorn, Rhino, QuickJS bindings | [Java](../sources/js-to-java.md) |
| Python, Ruby | 18 Python, 9 Ruby (+10 reverse) | Js2Py (ES5.1, unmaintained, CVE-2024-28397 unpatched); no JS → Ruby transpiler | Embedding V8 (mini-racer, mini_racer), SpiderMonkey (PythonMonkey), QuickJS | [Python/Ruby](../sources/js-to-python-ruby.md) |
| Go, Rust | 19 Go, 14 Rust (+reverse) | None maintained (Godzilla dormant since 2017; a Rust stub) | Native bindings in production (rusty_v8, rquickjs, mozjs, v8go); pure-language engines are the fastest-growing category (Ekuma, go-quickjs, goant, Boa, Brimstone) | [Go/Rust](../sources/js-to-go-rust.md) |
| PHP, Lua | 14 PHP, 9 Lua transpilers + 6 Lua embeddings (+12 reverse) | endel/js2php (ES5-era, "do not use it"), CASTL for Lua (ES5, last release 2017) | Embedding V8 (v8js) or QuickJS in PHP; nothing mature for Lua | [PHP/Lua](../sources/js-to-php-lua.md) |
| WebAssembly | 17 (+runtimes) | JS² (88.1% of Test262, research prototype) | An engine compiled to Wasm: Javy (QuickJS), ComponentizeJS + StarlingMonkey (SpiderMonkey) | [WebAssembly](../sources/js-to-wasm.md) |

Conformance figures in this table are project claims on different revisions and scopes; see [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md).

## The best source-to-source option, target by target

| Target | Project | What it covers | Status (2026-12-20) |
|---|---|---|---|
| C | ts2c | About 70% of ES3; 16-bit integer numbers | Work in progress; npm 3.0.0; commit 2026-12-10 |
| C++ | jspp | JS/TS → C++23 with NaN-boxing and C++20 coroutines | Experimental; 2 stars; commit 2026-03-21 |
| C++ | JS-CMP | JS → C++; ES5 syntax claimed by its lexer submodule | Low activity; 27 stars |
| C++ | jsxx | A "minuscule" JavaScript subset | Archived 2026-12-18; author calls the approach "a dead end" |
| C++ | NectarJS / Nerd | "More than 80% of ES3" | Dormant since 2022 |
| Java | GaltaJS | JavaScript tracked against test262; no ECMA-402 | Active; "prototyping library" |
| Python | Js2Py | ES5.1; ES6 only via Babel output | Unmaintained since 2022 |
| Ruby | — | No transpiler gem exists | — |
| Go | Godzilla | "Only very few language features" | Dormant since 2017 |
| Rust | jarble/javascript-to-rust | A grammar file | Ten commits |
| PHP | endel/js2php | ES5 plus a listed ES6 syntax subset | Frozen since 2018 |
| Lua | CASTL | ES5; ES6 via a Babel pre-pass | Last release 2017 |
| Wasm | JS² | 88.1% of Test262 (standard + Annex B) | Research prototype |

None of these is a path from modern JavaScript to maintainable target-language source.

## Where the active work is

| Approach | Active projects (2026-12-20) |
|---|---|
| Typed-subset AOT to native or Wasm | scriptc (Vercel Labs), Perry, tslang, TypeScript2Cxx, geatsc |
| Full-language AOT (with a runtime or WasmGC) | Static Hermes (Meta), Porffor, oseo, JROC; JS² (standalone WasmGC, separate interpreter only for runtime `eval`) |
| Pure-language engines with high claimed conformance | Ekuma, go-quickjs, goant (Go); Brimstone, Zipp (Rust); Monflabs Nashorn, GaltaJS (JVM) |
| Engine-on-Wasm | Javy, ComponentizeJS + StarlingMonkey |
| Bindings | Javet, ClearScript, rquickjs, rusty_v8, mozjs, QuickJS bindings |

## What is dormant, archived or superseded

- **Archived**: jsxx (2026-12-18), Roblox/js-to-lua (2026-10-29), STPyV8 (2026-06-18), ccxt/ast-transpiler (2026-12-15), go-duktape (2021), babel-lua (2020), IronJS (2025).
- **Dormant or stale**: NectarJS/Nerd (2022), Godzilla (2017), endel/js2php (2018), CASTL (2017), v8go (2023), quick-js (2021), rusty_jsc (2023), DynJS (2016), Nodyn (2015), Jawsm (2025-04), Wasmnizer-ts (2024-04).
- **Dead, superseded or end-of-life**: PyV8, v8-cffi, py-mini-racer (Sqreen), PyExecJS, therubyracer, V7.

The Python/Ruby document's advice applies to all of them: "Any recommendation that pre-dates 2025 should be re-checked."

## Related pages

- [Choosing a JavaScript converter](choosing-a-js-converter.md) — a decision guide.
- [JavaScript to C++ and C#: the conversion path](js-to-cpp-csharp-path.md) — the two most detailed targets, stage by stage.
- [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [AOT compilers](../concepts/aot-compilers.md) · [Embedded engines](../concepts/embedded-engines.md) · [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md)
- [JavaScript engines](../entities/javascript-engines.md)
- [Overview](../overview.md)
- [Formal verification for a JavaScript-to-C++/C# converter](formal-verification-for-js-converters.md) — the assurance question for every target. · [Formal assurance levels](../concepts/formal-assurance-levels.md)

## Sources

- [raw/converters/js-to-c-cpp.md](../../raw/converters/js-to-c-cpp.md) · [raw/converters/js-to-csharp.md](../../raw/converters/js-to-csharp.md) · [raw/converters/js-to-java.md](../../raw/converters/js-to-java.md) · [raw/converters/js-to-python-ruby.md](../../raw/converters/js-to-python-ruby.md) · [raw/converters/js-to-go-rust.md](../../raw/converters/js-to-go-rust.md) · [raw/converters/js-to-php-lua.md](../../raw/converters/js-to-php-lua.md) · [raw/converters/js-to-wasm.md](../../raw/converters/js-to-wasm.md) — §1 summaries, §2 landscape tables, §4 gaps.
- [raw/README.md](../../raw/README.md) — the original summary table.

## Unverified

- Every conformance figure is a project claim; nothing was built or run.
- Star counts, commit dates and "active" labels are as of 2026-12-20 and go stale quickly.
- Per-project caveats are on the source pages.
