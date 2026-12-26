---
title: Embedded engines
type: concept
summary: Embedding a JavaScript engine is the production answer in every surveyed target language; the choices differ in engine, binding style, binary size, threading and sandboxing.
tags: [converters, engine, javascript, wasm]
sources: [raw/converters/js-to-c-cpp.md, raw/converters/js-to-csharp.md, raw/converters/js-to-java.md, raw/converters/js-to-python-ruby.md, raw/converters/js-to-go-rust.md, raw/converters/js-to-php-lua.md, raw/converters/js-to-wasm.md, raw/lifetime-management/javascript-lifetime-management.md, raw/lifetime-management/aot-compilers-and-dotnet-bridges.md]
updated: 2026-12-26
---

# Embedded engines

All seven converter documents reach the same conclusion: to run real-world JavaScript in another language, embed a JavaScript engine. It is the only approach that gives ECMAScript semantics without re-implementing them. What varies is which engine, how it is bound, and what it costs.

## The kinds of embedding

| Kind | What it is | Examples | Trade-off |
|---|---|---|---|
| **Native binding** | A C/C++ engine linked into the host process (JNI, cgo, C extension, CFFI, Node-API) | V8 via Javet, J2V8, ClearScript, v8go, rusty_v8, mini-racer, mini_racer, v8js; QuickJS via rquickjs, quickjs-go, quickjs.rb, php-quickjs; SpiderMonkey via mozjs, PythonMonkey | Real engine semantics and speed; native binaries limit platforms; two heaps and two threading models; explicit handle lifetimes |
| **Pure-host-language engine** | An interpreter or bytecode compiler written in the target language | Jint (.NET), GraalJS, Nashorn, Rhino (JVM), goja, Sobek, Ekuma, go-quickjs, goant (Go), Boa, Brimstone, Nova (Rust), phasis (PHP) | No native C/C++ FFI, simple deployment; conformance and speed vary widely (GraalJS uses the Graal JIT on GraalVM JDK and Nashorn emits JVM bytecode, whereas the pure Go/Rust/PHP/.NET interpreters have no JIT in their default build, with optional JITs in go-quickjs, goant, moejs and Zipp) |
| **Engine compiled to Wasm** | An engine built for Wasm and run on a Wasm runtime | Javy (QuickJS), ComponentizeJS + StarlingMonkey (SpiderMonkey), quickjs-emscripten, wasm-jseval, Extism JS PDK | A hard sandbox and portability to WASI hosts; no JIT in Wasm; multi-hundred-KB to multi-MB payload |
| **C engine translated to the host language** | C compiled or transpiled so that no cgo or native build is needed | modernc.org/quickjs (ccgo), beastjs (LLVM to Go assembly), go-spidermonkey (Wasm to Go), quickjs4j (Wasm to Java bytecode) | No native toolchain; the engine's semantics with the host's build and GC model |
| **Process bridge** | JavaScript in a separate Node.js process, with proxies across the boundary | JSPyBridge, ExecJS with Node, PyExecJS, exejs | Full Node.js and npm; process overhead; values that cross must be marshalled |
| **Browser engine** | A WebView or Chromium embedded in the host | JavaFX WebView, JCEF, JxBrowser, Android `JavaScriptEngine` | A whole browser; page JavaScript rather than a scriptable engine |

## What every embedding has to decide

- **Value marshalling.** JSON-only bridges (dukpy, ExecJS) lose live objects and functions. Richer bridges expose live views but do not preserve prototype chains, symbols, property descriptors or object identity in host types.
- **`undefined` vs `null`.** Mapped differently everywhere: a sentinel in PyMiniRacer and GaltaJS, Java `null` for both in quickjs-java, `nil` in Ruby.
- **Numbers.** No implementation represents JavaScript numbers uniformly as the host's float type; 64-bit host integers lose precision beyond the 52-bit mantissa.
- **Garbage collection across the boundary.** Cross-language cycles are the classic leak hazard; none of the Python or Ruby bindings documents a cycle collector.
- **Async and the event loop.** The JavaScript job queue does not run by itself. PythonMonkey needs a running `asyncio` loop; quickjs.rb needs explicit `drain_jobs!`; QuickJS does not drain promise jobs after synchronous evaluation.
- **Threading.** Engines are single-threaded per isolate or context; mini_racer releases the Ruby GVL while JavaScript runs; Javet warns that virtual threads and Kotlin coroutines are incompatible with V8's threading model.
- **Sandboxing.** No binding reviewed is an operating-system security boundary. Engine limits (timeouts, memory caps) reduce accidental exhaustion; they are not isolation. Js2Py has an unpatched sandbox-escape advisory (CVE-2024-28397).
- **`Intl`.** Depends on how the engine was built: Javet ships i18n and non-i18n variants; Monflabs Nashorn and GaltaJS exclude ECMA-402.

## The usual choice per target (as of 2026-12-20)

| Target | Usual choice | Alternatives |
|---|---|---|
| C / C++ | QuickJS or QuickJS-NG for a small footprint; V8, SpiderMonkey, JavaScriptCore, Hermes for full engines | Duktape (ES5.1), JerryScript, MuJS, Moddable XS, Espruino |
| C# / .NET | Jint (managed, no native dependencies) or ClearScript (V8) | Microsoft.JavaScript.NodeApi (Node), YantraJS, NiL.JS, ScriptBox (QuickJS-WASM sandbox) |
| Java | GraalJS (most complete pure-Java) or Javet (V8) | J2V8, Nashorn Monflabs, OpenJDK Nashorn, Rhino, QuickJS bindings |
| Python | mini-racer (V8), PythonMonkey (SpiderMonkey), quickjs-ng | dukpy, quickjs-runtime, JSPyBridge (Node.js process) |
| Ruby | mini_racer (V8), usually through ExecJS | quickjs.rb, mquickjs-ruby, duktape.rb |
| Go | goja or Sobek (stable, ES5.1 plus most of ES6); Ekuma, go-quickjs, goant (higher claimed conformance) | modernc.org/quickjs (no cgo); buke/quickjs-go; v8go (stale since 2023) |
| Rust | `v8` / rusty_v8 (Deno), rquickjs (QuickJS-NG), mozjs (SpiderMonkey, Servo) | Boa, Brimstone, Nova (pure Rust) |
| PHP | v8js (V8 via PECL) | eddmann/php-quickjs, wasm-php/quickjs; phasis (pure PHP) |
| Lua | Skydimo-Team/Lua-QuickJS (7 commits, Lua 5.4 only) | Nothing mature |
| WebAssembly | Javy (QuickJS) or ComponentizeJS + StarlingMonkey (SpiderMonkey) | quickjs-emscripten, Extism JS PDK |

The engines themselves are listed in [JavaScript engines](../entities/javascript-engines.md).

## Update (2026-12-26): handles and cycles across the boundary

The lifetime series looked at the boundary from the memory side, as of 2026-12-26.

- **Handle APIs follow the engine's collector.** Engines with precise moving collectors expose scoped stack handles plus persistent handles that must be released explicitly (V8, Node-API, SpiderMonkey). JavaScriptCore, which scans the native stack conservatively, lets native code hold raw values on the stack and asks for a protect count on values stored elsewhere. QuickJS exposes ownership conventions: arguments are borrowed, results are owned, and a kept value is duplicated and later freed.
- **Finalizers are best-effort in every engine read.** V8 gives no guarantee that a weak callback runs at all, JavaScriptCore may finalize on any thread, Node-API and JSI may defer the finalizer, and V8 and QuickJS forbid running JavaScript from it. The report's conclusion is that a host object should release memory in its finalizer and everything else explicitly.
- **The .NET bridges share one construction.** A handle table holds a strong root on the side that owns the object, and the other side holds a proxy whose disposal or finalization releases it (Blazor interop, `[JSImport]`/`[JSExport]`, ClearScript, node-api-dotnet). None traces across the two heaps, so a cycle through both is not reclaimed until someone breaks it. That conclusion is the series' inference; no vendor states it.

See [JavaScript lifetime management for compilers](../sources/javascript-lifetime-management.md).

## Related pages

- [JavaScript lifetime management for compilers](../sources/javascript-lifetime-management.md) — engine handle APIs, finalizers and cross-heap cycles.
- [Why JavaScript-to-X is hard](why-js-to-x-is-hard.md) · [AOT compilers](aot-compilers.md) · [Test262 and conformance claims](test262-and-conformance-claims.md)
- [Converter landscape](../analyses/converter-landscape.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)
- [JavaScript engines](../entities/javascript-engines.md)

## Sources

- [raw/converters/js-to-c-cpp.md §2.2, §4](../../raw/converters/js-to-c-cpp.md) · [raw/converters/js-to-csharp.md §4.1–4.4](../../raw/converters/js-to-csharp.md) · [raw/converters/js-to-java.md §1, §4.2–4.3](../../raw/converters/js-to-java.md) · [raw/converters/js-to-python-ruby.md §1, §4.1–4.3](../../raw/converters/js-to-python-ruby.md) · [raw/converters/js-to-go-rust.md §1, §4.1–4.2](../../raw/converters/js-to-go-rust.md) · [raw/converters/js-to-php-lua.md §1, §4.1–4.2](../../raw/converters/js-to-php-lua.md) · [raw/converters/js-to-wasm.md §1, §5–6](../../raw/converters/js-to-wasm.md).
- [raw/lifetime-management/javascript-lifetime-management.md](../../raw/lifetime-management/javascript-lifetime-management.md) — sections "Handle APIs follow the collector, and finalizers are best-effort everywhere" and "Every .NET bridge leaks cross-heap cycles unless someone disposes"; [raw/lifetime-management/aot-compilers-and-dotnet-bridges.md](../../raw/lifetime-management/aot-compilers-and-dotnet-bridges.md) — key question 3 (the 2026-12-26 update).

## Unverified

- Conformance claims for the engines (GraalJS's ECMAScript 2026, Monflabs Nashorn's "none fail", Ekuma's 99.98%, and so on) are project claims.
- PythonMonkey's cross-language GC and ECMAScript edition are undocumented.
- J2V8's bundled V8 version was not verified.
- The engine identity behind Android's `JavaScriptEngine` is not stated by the project.
- In the 2026-12-26 update, that a cycle crossing a JavaScript heap and the CLR heap is never reclaimed is the lifetime series' inference from sources and general statements; no bridge vendor states it.
