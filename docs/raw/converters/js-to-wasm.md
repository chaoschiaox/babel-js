# JavaScript to WebAssembly: converters, engines-on-WASM, TS-like languages, and runtimes

*Research date: 2026-12-20. Every URL cited here was fetched on that date unless explicitly marked otherwise. "Latest release" dates come from GitHub Releases pages; "last commit" dates come from GitHub commit Atom feeds (`/commits/<branch>.atom`); npm versions come from the npm registry `latest` document. Where a claim is the project's own claim, it is labelled as such; where it is my inference, it is labelled **[inference]**.*

---

## 1. Summary

This survey found **17 implementations** that either take JavaScript (or a JavaScript/TypeScript-like language) to WebAssembly or run JavaScript on a WebAssembly runtime (Section 2), plus 3 supporting tools and a set of embeddable runtimes (Section 5). They fall into three working approaches, and one approach dominates in production.

**The dominant approach: ship a real JS engine inside Wasm.** Two production toolchains package an existing interpreter that has been compiled to WebAssembly:

- **Javy** (Bytecode Alliance, originally Shopify) embeds **QuickJS** (via `rquickjs`), pre-compiles the user script to QuickJS bytecode, and links either statically (module size "at least 869 KB" per its README) or dynamically (generated module "in the 1 to 16 KB range"). It is used for Shopify Functions and has been a Bytecode Alliance project since 2023.
- **ComponentizeJS + StarlingMonkey** (Bytecode Alliance) embeds **SpiderMonkey** compiled to Wasm (StarlingMonkey), snapshots the initialized engine and top-level evaluation with **Wizer**, and emits a WASI 0.2 WebAssembly component. Each component carries its own engine ("around 8MB" embedding, per the ComponentizeJS README). StarlingMonkey's README claims production use by Fastly's JS Compute platform and Fermyon's Spin JS SDK.

A third variant of the same idea is the library/sandbox ecosystem: **quickjs-emscripten** (QuickJS compiled with Emscripten, TypeScript bindings), **wasm-jseval** (Duktape/QuickJS), **wasmedge-quickjs**, and **Extism's JS PDK** (QuickJS-ng + Wizer snapshot). A JS engine compiled to Wasm runs in interpreter mode because Wasm has no just-in-time code generation today (Igalia's 2026 retrospective calls this out explicitly), so these systems trade speed and binary size for *correct* JavaScript and a hard sandbox boundary.

**The minority approach: ahead-of-time compile JavaScript directly to Wasm.** These projects map JS values, objects and control flow onto Wasm instructions, usually leaning on the now-standard **Wasm GC**, **exception handling** and **tail-call** proposals:

- **JS² / js2wasm** (Loopdive) is the most complete true-JS AOT compiler found: it compiles JS/TS to **WasmGC**, runs standalone with no host imports by default, and publishes **42,488 / 48,232 = 88.1%** on Test262's ECMAScript standard + Annex B tests for its standalone, host-free path (its README says the figure auto-updates on merges to `main`). It still calls itself "an early-stage research prototype and technical demo, not a production-ready compiler", and lists runtime `eval`/dynamic `Function`, `Proxy`/`Reflect`, `Temporal`, `SharedArrayBuffer`/`Atomics` and `WeakRef`/`FinalizationRegistry` as gaps.
- **Jawsm (Jaws)** maps JS directly to Wasm GC + exception handling + tail calls, with a handwritten WAT runtime. Its README reports about **25% of Test262**; the last commit was **2025-04-06**, so it is dormant.
- **Static Hermes** (Meta) compiles JS/TS/Flow to C (`shermes`), which Emscripten then compiles to Wasm, with an **embedded interpreter fallback** for `eval()` and `new Function()`. Meta's December 2024 walkthrough produced a 2.6 MB `.wasm` plus 73 KB of JS glue for a small demo. It is experimental, but a self-hosted Convex experiment (October 2026) used it to AOT-compile TypeScript Convex functions to Wasm and reported roughly 2x lower mean latency than V8.
- **Porffor**, long the best-known "AOT JavaScript compiler", now documents its pipeline as **JS → IR → C** and its output targets as **native executables and C source**. Its documentation lists `WebAssembly` among *missing* Web APIs and does not document a Wasm output target; the project site lists "WebAssembly support" only among future ambitions. A working Wasm output path from the current release was **not** verified (see Section 8).
- **Wasmnizer-ts** (TypeScript subset → WasmGC) is the most interesting of the TS-like compilers but has been dormant since **2024-04-26**.

**TypeScript-like and JS-subset languages are not JavaScript.** **AssemblyScript** (the mature one, still "0.x", 0.28.21 released 2026-11-29), **Wasmnizer-ts**, and **Walt** require static types, and AssemblyScript explicitly has no `any`, no closures capturing locals, no exceptions, no Promises/async-await, no iterators and no standard `RegExp`/`JSON`/`Date`. They compile JavaScript-*looking* code with different semantics and a linear-memory runtime, not ECMAScript.

**Is JS → Wasm a solved problem? No.** The honest state of the art:

- If you need **arbitrary real-world JavaScript**, the only production-grade route is **engine-on-Wasm** (Javy, ComponentizeJS/StarlingMonkey, quickjs-emscripten). You get a real engine's language coverage (QuickJS's own site now claims the ES2025 specification; SpiderMonkey is a browser engine) at the cost of an interpreter (no JIT in Wasm), a multi-hundred-KB to multi-MB engine payload unless dynamically linked/snapshotted, and host APIs that are deliberately small (WASI/component model or a custom binary I/O interface).
- If you need **small, engine-free, standalone Wasm from real JS**, no project is production-ready. The best conformance figure found is JS²'s 88.1% on Test262, and Test262 "does not cover Web APIs, Node.js behaviour, or arbitrary npm packages" (JS² README). Porffor, the most conformant AOT JS compiler by its own per-feature Test262 tables, does not currently document a Wasm target.
- **When it is useful:** isolating untrusted JavaScript (sandboxes, plugins), running JS on non-JS or WASI hosts (Shopify Functions, edge/component platforms), deterministic execution (disabling clocks/random, as ComponentizeJS allows), and memory-density or cold-start goals on servers (Porffor claims ~0.9 MB/app; the Convex experiment measured 12 MB per Wasm environment vs 35 MB per V8 context). It is **not** mainly a speed play: browsers already run JS natively, Javy's modules were reported "around 3× slower than equivalent Rust Wasm modules" in 2023, and Jaws' author said he did not expect it to beat JIT-enabled V8 or SpiderMonkey.

---

## 2. Landscape table

Approach key: **AOT** = ahead-of-time compiler from JS/TS-like source to Wasm; **Engine** = JS engine or interpreter packaged in / compiled to Wasm; **TS-like** = statically typed language resembling TypeScript/JS that compiles to Wasm but is not JavaScript. Supporting tools are listed separately after the table and are not counted in the 17.

| Name | Approach | Input | Output | Licence | Status (source of date) | URL |
|---|---|---|---|---|---|---|
| **Javy** | Engine (QuickJS bytecode + QuickJS engine via rquickjs; static or dynamic linking) | JavaScript (QuickJS: ES2020 at the time of Shopify's 2023 write-up; QuickJS itself now claims ES2025) | Wasm module (`wasm32-wasip1`/`wasip2`); 1–16 KB dynamic, "at least 869 KB" static | Apache-2.0 | v9.1.0, 2026-07-30 (GitHub Releases); last commit 2026-12-09 (commit feed) — active | https://github.com/bytecodealliance/javy |
| **ComponentizeJS + StarlingMonkey** | Engine (SpiderMonkey compiled to Wasm; Wizer snapshot; optional Weval/NightMonkey AOT) | ES module + WIT world | Wasm component (WASI 0.2); "around 8MB" embedding | Apache-2.0 WITH LLVM-exception | npm 0.25.1 (registry); StarlingMonkey 0.5.2 released 2026-11-23, last commit 2026-12-02 (commit feed); experimental | https://github.com/bytecodealliance/ComponentizeJS , https://github.com/bytecodealliance/StarlingMonkey |
| **JS² (js2wasm)** | AOT compiler → WasmGC | JS/TS; ES3–ES2026 subsets; strict mode only | `.wasm` (+ `.wat`, `.d.ts`); default `standalone` target with no host imports; `linear` backend in development | Apache-2.0 WITH LLVM-exception | npm `@loopdive/js2` 0.71.0 (registry); repo updated 2026-12-20 (org page); research prototype | https://github.com/loopdive/js2 , https://js2.loopdive.com/ |
| **Jawsm (Jaws)** | AOT compiler → Wasm GC + exception handling + tail calls | JavaScript subset | Standalone Wasm (few KB) | Apache-2.0 | Last commit 2025-04-06 (commit feed); ~25% Test262 per README; dormant | https://github.com/drogus/jaws |
| **Static Hermes** | AOT compiler via C → Emscripten/Wasm, with embedded interpreter fallback | JS/TS/Flow | Wasm module + JS glue (Emscripten); WASI possible through Emscripten build | MIT | `static_h` is now the main development line ("Hermes V1"); static typing "under active development and not ready for use" (repo page); Wasm blog 2024-12-23 | https://github.com/facebook/hermes/tree/static_h |
| **Porffor** | AOT compiler JS → IR → C → native/C source. WebAssembly is listed as a future ambition, not a documented target | JavaScript + TypeScript (no type checking) | Native executables; C source | MIT | alpha 28, 2026-12-16 (GitHub Releases); active | https://github.com/CanadaHonk/porffor , https://porffor.dev/ |
| **Perry** | AOT compiler (SWC → Perry IR → LLVM) to native and Web/WASM | TypeScript and JavaScript (Node subset) | Native executables; WebAssembly via `--target web`; optional embedded V8 fallback | MIT | Pre-1.0, v0.5 line (perryts.com benchmark dated 2026-09-23); last commit 2026-12-20 (commit feed); active | https://github.com/PerryTS/perry , https://www.perryts.com/ |
| **Speedy.js** | AOT compiler (JS subset → LLVM IR → Wasm) | Typed JavaScript subset (`int`, `"use speedyjs"`) | Wasm + JS wrapper | MIT | Archived by owner 2023-04-22; last commit 2017-10-23 (commit feed) | https://github.com/MichaReiser/speedy.js |
| **AssemblyScript** | TS-like language → Wasm (Binaryen backend) | Statically typed TypeScript variant (`i32`, `f64`, …) | Wasm module (+ JS glue) | Apache-2.0 | v0.28.21, 2026-11-29 (GitHub Releases); active | https://github.com/AssemblyScript/assemblyscript |
| **Wasmnizer-ts** | TS-like (TypeScript subset → WasmGC) | Strict subset of TypeScript; `any` via host APIs | WasmGC module + host imports (`libdyntype`, `libstruct-indirect`, `libstd`) | Apache-2.0 WITH LLVM-exception | Last commit 2024-04-26 (commit feed); "highly experimental", dormant | https://github.com/web-devkits/Wasmnizer-ts |
| **Walt** | TS-like (JavaScript-like syntax for WebAssembly text format) | Typed JS-like syntax (`i32` etc.) | Wasm binary | MIT | Alpha; last commit 2023-01-02 (commit feed), substantive work ended 2019 | https://github.com/ballercat/walt |
| **quickjs-emscripten** | Engine (QuickJS / QuickJS-ng compiled with Emscripten) | JavaScript; README claims "most of ES2023" | Wasm module + TypeScript/JS bindings | MIT | npm 0.32.0 (registry); last commit 2026-07-23 (commit feed); active | https://github.com/justjake/quickjs-emscripten |
| **QuickJS-ng** | Engine payload (C library; used by Extism JS PDK and available as a quickjs-emscripten variant) | Latest ECMAScript (project goal) | C library / `qjs`; repo contains `qjs-wasi-reactor.c` | MIT | Last commit 2026-12-18 (commit feed); active | https://github.com/quickjs-ng/quickjs |
| **wasm-jseval** | Engine (Duktape or QuickJS compiled to Wasm) | Duktape: ES5 + some ES6/ES7; QuickJS: "almost complete ES10" per README | Wasm + async `getInstance()` eval API | MIT | Last commit 2020-01-04 (commit feed); dormant | https://github.com/maple3142/wasm-jseval |
| **wasmedge-quickjs** | Engine (QuickJS-based runtime built for WasmEdge with `wasm32-wasi`) | JavaScript | `wasmedge_quickjs.wasm` + user script | Apache-2.0 | Last commit 2024-10-15 (commit feed); dormant | https://github.com/second-state/wasmedge-quickjs |
| **Extism JS PDK** | Engine (QuickJS-ng via rquickjs, snapshotted with Wizer) | JS/TS, bundled to CommonJS, "ES2020" syntax max | Self-contained Wasm plugin module | BSD-3-Clause | Last commit 2026-08-17 (commit feed); active | https://github.com/extism/js-pdk |
| **Boa** | Engine (JS engine in Rust; builds for `wasm32-unknown-unknown`/WASI/Emscripten) | ECMAScript; README claims "more than 90% of the latest ECMAScript specification" | Wasm module embedding the engine | MIT OR Unlicense | Last commit 2026-12-17 (commit feed); README references v0.21.0; active | https://github.com/boa-dev/boa |

**Supporting tools (not counted above):**

| Tool | Role | Status | URL |
|---|---|---|---|
| **jco** | JS toolchain for components: `componentize-js`, `componentize-qjs`, an experimental Perry backend for WASI P2 commands, component → ES-module transpilation, run/scaffold | npm 1.44.0 (registry); Apache-2.0 WITH LLVM-exception | https://github.com/bytecodealliance/jco |
| **Wizer** | Wasm pre-initializer: runs `wizer.initialize` under Wasmtime, snapshots globals/memory into a new module. Used by Javy (2023 design), ComponentizeJS, Extism JS PDK | Development moved into the Wasmtime repository (`wasmtime wizer`); Apache-2.0 | https://github.com/bytecodealliance/wizer |
| **Weval / NightMonkey** | Optional AOT steps used by ComponentizeJS: Weval pre-compiles inline caches; NightMonkey compiles snapshot JS functions to Wasm after the Wizer snapshot (mutually exclusive) | Described in ComponentizeJS README; NightMonkey integrated into StarlingMonkey on 2026-11-24 (commit feed) | https://github.com/bytecodealliance/ComponentizeJS |

---

## 3. Per-implementation detail

### 3.1 Javy (Bytecode Alliance; originated at Shopify)

**What it is.** A "JS to WebAssembly toolchain" whose CLI compiles a JavaScript file into a Wasm module that runs "in a WebAssembly embedded JavaScript runtime" (README). Saúl Cabrera wrote the first version at Shopify; the Shopify engineering post (2023-02-09) says it was intended as "a general-purpose tool for anyone who wants to work with JavaScript in Wasm" with no Shopify-specific code. It moved to Bytecode Alliance hosting in 2023 (Igalia retrospective). It is the most production-proven item in this survey: Shopify Functions and (per StarlingMonkey's README) Fermyon's Spin JS SDK story both trace back to it.

**How it works.** Javy is *not* a JS-to-Wasm AOT compiler; it is an engine packager.

- The embedded engine is **QuickJS**, used through **rquickjs**. The v9.1.0 release notes mention "QuickJS is used through RQuickJS. The default plugin emits QuickJS bytecode", and that RQuickJS updates made earlier bytecode incompatible (hence a changed default-plugin import namespace).
- The 2023 architecture (Shopify post): QuickJS C source is compiled to Wasm with `quickjs-wasm-sys` / `quickjs-wasm-rs`; Wizer runs initialization, QuickJS compiles the user script to bytecode, and the initialized state is snapshotted into a new Wasm module. `wasmtime` then executes the bytecode in the QuickJS VM.
- **Static vs dynamic linking.** README: dynamic linking yields "very small Wasm modules in the 1 to 16 KB range"; the default static linking is "at least 869 KB in size". In the 2023 dynamic design, the generated module imports a provider (`javy_quickjs_provider_v1`) exposing `realloc` and `eval_bytecode`, so the engine can be shared, precompiled and updated independently of user functions. The 2026 release notes describe a plugin-based CLI that can target WASI preview 1 or preview 2 (plugin API v6.0.0); `javy build` is the command (the old `compile` command was removed in v7.0.0); v9.1.0 enables bytecode stripping by default "to reduce bytecode".

**Coverage.** The engine is QuickJS, so the language surface is QuickJS's. Shopify's 2023 post described QuickJS as "fully ES2020 compliant" (strings, arrays, objects, ES modules, JSON, regular expressions, ArrayBuffers/views). QuickJS's own page (fetched 2026-12-20) now states that it implements the **ES2025** specification. What the *host* provides is much narrower than a browser or Node: the 2023 article states `async`/`await`, Promises and `setTimeout` parse but the event loop is disabled so callbacks never run; I/O is `Uint8Array`-based; text encoding/decoding helpers were UTF-8 only; the `Javy` global provides low-level binary I/O (README example uses `Javy.IO.readSync` / `Javy.IO.writeSync`), and the npm `javy` package adds helpers. I did not find a current (2026) Javy document restating the event-loop limitation; treat that detail as documented in the 2023 post.

**Semantics and host boundary.** Dynamic typing, garbage collection (QuickJS uses reference counting with cycle removal, per bellard.org/quickjs), strings and exceptions are all the engine's own. The host boundary is the module's Wasm imports: WASI stdin/stdout or the Javy plugin API (`javy::Runtime`, `javy::Config`, `invoke` export, per the architecture doc). Wizer-style snapshotting removes most startup cost.

**Build and usage** (from the README):

```sh
javy build index.js -o destination/index.wasm
echo '{ "n": 2, "bar": "baz" }' | wasmtime index.wasm
```

The README's sample reads stdin via `Javy.IO.readSync` and writes stdout via `Javy.IO.writeSync`, turning `{ "n": 2, "bar": "baz" }` into `{"foo":3,"newBar":"baz!"}`.

**Limitations and performance.** No JIT (Wasm constraint). Engine payload unless dynamically linked. Minimal host API (by design). Shopify's article: JS Shopify Functions were limited to 256 KB modules and 5 ms execution, and early tests found Javy modules "around 3× slower than equivalent Rust Wasm modules". The Igalia 2026 retrospective describes ongoing work to compile QuickJS bytecode to Wasm (`jac` proof-of-concept, using Wasm GC for closures) — early numbers: ~1.2x from optimizing function calls and ~1.5x–3.5x from optimizing closure creation, explicitly "very early days".

**Status and licence.** Apache-2.0. Latest release v9.1.0 on 2026-07-30 (GitHub Releases page; asset timestamps 2026-07-30); last commit 2026-12-09 (commit Atom feed). Active.

**Sources.** https://github.com/bytecodealliance/javy ; https://github.com/bytecodealliance/javy/releases ; https://github.com/bytecodealliance/javy/commits/main.atom ; https://github.com/bytecodealliance/javy/blob/ee538fed56e408eb69db9be1f9967071014eaaf5/docs/docs-contributing-architecture.md ; https://shopify.engineering/javascript-in-webassembly-for-shopify-functions ; https://blogs.igalia.com/compilers/2026/05/25/five-years-of-javascript-on-webassembly/ ; https://bellard.org/quickjs/

---

### 3.2 ComponentizeJS + StarlingMonkey + jco (Bytecode Alliance)

**What they are.** Three layers of one stack: **StarlingMonkey** is "a SpiderMonkey-based JS runtime on WebAssembly" targeting Wasm Components and WASI 0.2.0; **ComponentizeJS** ("ESM -> WebAssembly Component creator, via a SpiderMonkey JS engine embedding", npm description) turns an ES module plus a WIT world into a Wasm component; **jco** is the JavaScript-side multi-tool (`jco componentize`, transpiling components to ES modules, running components). All are Bytecode Alliance projects. StarlingMonkey's README says it is used in production by Fastly's JS Compute platform and Fermyon's Spin JS SDK (project claim; not independently verified here).

**How it works.**

- SpiderMonkey is compiled to Wasm as StarlingMonkey. It produces `starling.wasm` (componentized runtime for component-aware hosts such as Wasmtime; evaluates JS at runtime) and `starling-raw.wasm` (raw core module for app-specific specialization), plus `componentize.sh`.
- ComponentizeJS embeds the engine ("The total embedding size is around 8MB") and uses **Wizer** to pre-initialize a snapshot covering engine setup, globals, parsing/compilation and top-level module evaluation, so "at runtime, only bytecode executes". Optional **Weval** AOT (`enableAot: true` / `--aot`) pre-compiles JS inline caches; optional **NightMonkey** AOT compiles snapshot JS functions to Wasm after Wizer (cannot be combined with Weval).
- Every component embeds its own engine for isolation; sharing the engine as a shared library is "a planned optimization".
- jco lists `componentize-js`, `componentize-qjs` (QuickJS-based) and "an experimental Perry backend for WASI P2 commands" as componentization routes; `jco` npm version 1.44.0.

**Coverage.** Being SpiderMonkey, the language is a full browser-class engine, but the *host* surface is the interesting part. ComponentizeJS README lists built-ins/APIs: legacy encoding, Streams, URL, console, Performance, timers and microtasks, location, TextEncoder/TextDecoder, CompressionStream/DecompressionStream, `structuredClone`, Fetch, FormData/File/Blob, crypto, and Abort APIs. Features can be disabled individually (`stdio`, `random`, `clocks`, `http`, `fetch-event`): disabling `random` "produces deterministic numbers"; disabling `clocks` makes timer use panic; pure components avoid WASI dependencies but "will not report errors and will instead trap". The README says the project is experimental with "no guarantees ... for stability or support".

**Semantics and host boundary.** Exported functions may be sync or async — returned promises are resolved by running the component's event loop, and exports become *synchronous* component exports. Imported functions must remain synchronous "pending component-model async support". Locale, Intl and full Node compatibility are not claimed. The host boundary is WIT / the component model / WASI 0.2 (with `wasi:http/incoming-handler@0.2.0` auto-attaching to the `fetch-event` feature). Strings, GC and exceptions are SpiderMonkey's.

**Build and usage** (StarlingMonkey README):

```sh
cmake -S . -B cmake-build-release -DCMAKE_BUILD_TYPE=Release
cmake --build cmake-build-release -t starling-raw.wasm --parallel $(nproc)
cd cmake-build-release && ./componentize.sh index.js -o index.wasm
wasmtime serve -S cli --dir . index.wasm
```

with `index.js`:

```js
addEventListener('fetch', event => {
  event.respondWith(new Response('Hello, world!'));
});
```

ComponentizeJS CLI: `componentize-js --wit wit -o component.wasm source.js` or `jco componentize source.js --wit wit -o component.wasm`. Current StarlingMonkey README limitation: the specialization path "only supports HTTP server components and requires a registered `fetch` handler".

**Next generation.** `bytecodealliance/starlingmonkey-ng` is "the upcoming new version": "A JavaScript runtime for WASI and native platforms, built on SpiderMonkey", with Rust proc-macro built-ins, `starling-componentize`, and targets for **WASI 0.2 (`wasm32-wasip2`) and WASI 0.3 (`wasm32-wasip3`, enabling component-model async functions, streams and futures)**. Its README lists many current WASIp2 limitations (no concurrent reuse; async WIT functions, `stream` and `future` unsupported under p2; synchronous exports have no event loop so timers throw and `fetch` returns rejected promises).

**Status and licence.** Apache-2.0 (StarlingMonkey, starlingmonkey-ng); Apache-2.0 WITH LLVM-exception (ComponentizeJS, jco). ComponentizeJS npm 0.25.1 (registry; unpacked size ~77.7 MB as published metadata, which includes engine/adapter artifacts and is not the component size). StarlingMonkey released 0.5.2 on 2026-11-23 and last committed 2026-12-02 (commit feed). starlingmonkey-ng last committed 2026-11-23. jco npm 1.44.0. All active.

**Sources.** https://github.com/bytecodealliance/StarlingMonkey ; https://github.com/bytecodealliance/StarlingMonkey/commits/main.atom ; https://github.com/bytecodealliance/ComponentizeJS ; https://cdn.jsdelivr.net/npm/@bytecodealliance/componentize-js@0.23.0/README.md ; https://registry.npmjs.org/@bytecodealliance/componentize-js/latest ; https://github.com/bytecodealliance/starlingmonkey-ng ; https://github.com/bytecodealliance/jco ; https://registry.npmjs.org/@bytecodealliance/jco/latest ; https://github.com/bytecodealliance/wizer

---

### 3.3 JS² (js2wasm), Loopdive

**What it is.** `loopdive/js2` — "JavaScript (ECMAScript) ahead-of-time compiler" by Loopdive GmbH, npm package `@loopdive/js2` ("Direct AOT compilation from JavaScript and TypeScript to WebAssembly GC", version 0.71.0). Its website describes it as "an early-stage research prototype and technical demo, not a production-ready compiler". Of the true-JS AOT compilers, this one has the highest publicly stated conformance and the most active development (repo updated 2026-12-20; 51,076 commits per the repo page).

**How it works.**

- Compiles JS/TS ahead of time "directly to WasmGC" — the default `standalone` target produces machine code with **no bundled JS engine, no interpreter, and no host imports** (WASI is also WasmGC). A `linear` (linear-memory) backend is "in development". The old JS-host `gc` target was moved to the `js-host-mode` branch; naming `gc` on `main` is a compile error.
- Objects, closures and arrays "lower to host-managed GC structs, arrays, and references". Where dynamic behaviour prevents static resolution, the compiler uses guards, boxed representations or host fallbacks. TypeScript annotations are used where provable.
- Output: `.wasm`, `.wat`, `.d.ts`, and (for JS-environment builds) an `input.imports.js` helper; the API exposes `binary`, `imports` and `stringPool`. Web API adapters are generated from TypeScript definitions; host APIs become typed imports and can be swapped for WASI. The compiler is written in TypeScript and needs Node.js ≥ 20; Binaryen/`wasm-opt` is optional.
- Runtime `eval` / `new Function`: compile-time-constant source is parsed and spliced at compile time; runtime-only source falls back to "a small interpreter delivered as a separate zero-import provider module" (site FAQ) — i.e. the dynamic path is not pure AOT.
- All modules run in **strict mode** (site FAQ), which excludes `with`, `arguments.callee`, `__proto__`, legacy octal literals and `Function.prototype.caller`.

**Coverage (project-published).** README/website: Test262 **42,488 / 48,232 = 88.1%** on the standalone host-free path (47,146 ECMAScript standard tests + 1,086 Annex B; 503 proposal-stage tests excluded); the figure auto-updates on merges to `main`; the JS-host Test262 lane was retired on 2026-10-12.

- Working/full (some with caveats): primitives and coercion, numbers/`Math`/`parseInt`, `try`/`catch`/`finally` and `throw`, `delete`, comma operator, labelled `break`/`continue`, destructuring, spread/rest, default parameters, nullish coalescing, `globalThis`, optional catch binding, `Error.cause`, `var` hoisting, RegExp `v` flag and duplicate named groups, basic getters/setters and regex.
- Partial: `let`/`const`/`var`, functions and closures, objects, strings, arrays, JSON, error types, classes, modules, `Map`/`Set`, `Symbol`, TypedArray, `Promise`, `async`/`await`, arrow functions, template literals, `for-of`, generators, computed properties, optional chaining, class fields, top-level `await`, Set methods, iterator helpers, `Array.fromAsync`.
- Missing or not working: runtime `eval`/dynamic `Function`, `Proxy`/`Reflect` (trap dispatch), `Temporal`, `SharedArrayBuffer`/`Atomics`, `WeakRef`/`FinalizationRegistry`, resizable `ArrayBuffer`, `Array.prototype.toSorted`/`toReversed`/`toSpliced`, `Math.sumPrecise`, `Uint8Array` Base64 codecs, decorators, pattern matching, dynamic `import()`, and incomplete built-in coverage.

**Semantics and host interface.** GC is the host's Wasm GC (structs/arrays/refs); exceptions (when thrown through Wasm) rely on Wasm exception handling; strings are handled through a string pool and the compiler's own representation (the FAQ calls "string build-and-hash" the current worst case for AOT). Required runtime features per README: Wasm GC, typed function references, exception handling and tail calls — Wasmtime 46+ with explicit flags (it warns that `-W all-proposals=y` fails to load because of stack switching); WAMR and WasmEdge "support is still maturing"; Chrome 119+, Firefox 120+ and Node 22+ can run the `gc` target without extra flags (project claim).

**Build and usage** (README):

```sh
npx js2wasm input.ts -o dist
```

```js
import { compile } from "@loopdive/js2";
const result = await compile(
  `export function add(a: number, b: number): number { return a + b; }`,
  { target: "standalone" },
);
if (result.success) {
  const { instance } = await WebAssembly.instantiate(result.binary, {});
  console.log(instance.exports.add(2, 3)); // 5
}
```

**Limitations.** As above: a research prototype, incomplete built-ins, strict-mode-only, no Proxy/Reflect, no runtime-only eval in pure Wasm, Test262 does not measure Web APIs/Node/npm compatibility. The FAQ says the goal is full ECMAScript compatibility and that AOT Wasm can win on compute-heavy microbenchmarks but "is not always faster than a warmed-up JS JIT"; it cites roughly 100 bytes as a starting AOT footprint versus ~700 kB for QuickJS and ~14 MB for a bundled engine (project claims).

**Status and licence.** Apache-2.0 WITH LLVM-exception. npm 0.71.0 (registry); repository active, last updated 2026-12-20 (Loopdive org page). The website links a `loopdive/js2wasm` repo name, but the org listing shows the repository as `loopdive/js2`; I used the latter.

**Sources.** https://github.com/loopdive/js2 ; https://js2.loopdive.com/ ; https://github.com/loopdive ; https://registry.npmjs.org/@loopdive/js2/latest

---

### 3.4 Static Hermes (Meta)

**What it is.** Hermes is Meta's JavaScript engine for React Native. **Static Hermes** is "a historical code name for an umbrella project on `static_h` adding static typing and optional native compilation"; the repo says "It is not a separate engine; it is Hermes." The `static_h` branch "became the main development line" (called Hermes V1 by React Native), with `main` now the "legacy line". Status on the repo: static typing is "under active development and not ready for use"; TypeScript can also run in untyped mode with annotations stripped. Licence MIT.

**How it works.** Meta's blog post "Compiling JavaScript to Wasm" (2024-12-23, tmikov) describes the pipeline: `shermes` compiles JS source to C; Emscripten (`emcc`) compiles the C to an object and links `demo-wasm.js` + `demo-wasm.wasm`, with Hermes using Clang/LLVM and treating Wasm as "just another compiler target". The output "bundles compiled JS, standard built-ins, and an embedded interpreter used for dynamic features such as `eval()` and `new Function()`, activated only when required". Running the Hermes VM itself in Wasm mode (an interpreter-based path) is a separate thing from compiling an app to standalone Wasm. Typing is not mandatory: the sample "would work without that, but would be slower and much more verbose"; explicit coercions such as `to = +to` let the compiler emit direct `f64` operations instead of runtime type checks.

**Coverage (project-published).** The blog post says it compiles "the complete ES6 language" and demonstrates closures, generators, default parameters, shorthand object literals, tagged templates, `for-of`, TDZ errors with `let`, prototype chains, dynamic getters, `__proto__`, ES6 classes with `super()`/inheritance, and dynamic `eval()`/`new Function()` through the embedded interpreter. It does not enumerate unsupported features; dynamic behaviour can pull in the interpreter, so those paths are not purely static Wasm.

**Semantics and host interface.** Dynamic typing, objects, prototypes, exceptions and GC are handled by the Hermes runtime linked into the Wasm (the Convex report below names Hermes' Hades GC). The blog's demo produced a 73 KB `demo-wasm.js` JS host glue file plus a 2.6 MB `demo-wasm.wasm`; the JS host (Node/browser) runs a small amount of glue under Emscripten. WASI is not mentioned in the blog; a third-party gist cited in search results explored WASI, but I did not verify it.

**Real-world use (self-hosted, not an official product).** A Convex production-engineering post by Roman Leventov (2026-10-26) describes `convex-wasm-compiler`: TypeScript Convex functions bundled with esbuild, analyzed with Oxc, compiled by Static Hermes `shermes` to C, compiled with Emscripten Clang/LLVM against the Hermes runtime and Convex's native adapter, linked with `wasm-ld`, optimized with Binaryen, and run under Wasmtime (Cranelift-precompiled `.cwasm`), with Wasmtime fibers for async. Reported results: mean latency 38.53 ms → 19.61 ms, p99 329 ms → 139 ms; 12 MB private memory per Wasm environment vs 35 MB per V8 context; only the hottest ~20% of modules were moved to Wasm; deployment artifacts about 3× larger; cold build ~6 minutes; the project took about three months. This is evidence that the Static Hermes → C → Wasm path works for a typed TypeScript subset, with substantial engineering around it.

**Build and usage.** The blog's commands, after following `doc/Emscripten.md`: `utils/wasm-compile.sh build-host build-wasm demo.js`, then `node ./demo-wasm.js`.

**Limitations.** Experimental; an embedded interpreter is needed for dynamic code; large output in the published example (2.6 MB Wasm for a demo); the Hermes project itself says static typing is not ready for use; no per-feature unsupported list found.

**Status and licence.** MIT (repo sidebar: "MIT license"). `static_h` is the main development line; the Wasm blog is dated 2024-12-23; the Convex experiment is dated 2026-10-26. I did not fetch a release date for Hermes itself.

**Sources.** https://github.com/facebook/hermes ; https://github.com/facebook/hermes/tree/static_h ; https://github.com/facebook/hermes/blob/static_h/doc/blog/2024-12-23-compiling-javascript-to-wasm.md ; https://convex-in-prod.dev/posts/convex-wasm-compiler/

---

### 3.5 Porffor

**What it is.** `CanadaHonk/porffor` — "An ahead-of-time JavaScript compiler" and "a 100% AOT compiled JS engine/runtime. There is nothing interpreted or compiled just-in-time" (README). It is MIT-licensed, developed by CanadaHonk, and very active. It is included here because it is the best-known AOT JavaScript compiler and was widely described as a JS-to-Wasm compiler; **its current documented WebAssembly status is the important caveat** (below).

**How it works.** README: "Porffor compiles JS to C (with an IR inbetween)" because C is portable, easy to emit and avoids a direct dependency on LLVM or Cranelift. The `compiler/` directory on `main` contains `parser/`, `ir.js`, `codegen.js`, `render.js`, `builtins/`, `intl/` and no Wasm backend directory; the published docs list only two output targets: **native executable** (`porf app.js -o app`) and **C source** (`porf c app.js -o app.c`, for cross-compilation with e.g. Zig). Building requires a C compiler. Porffor self-hosts (search results surfaced a CanadaHonk post saying it now "targets only C (emscripten/etc for Wasm)"; the post itself was not fetched — see Section 8). The docs say WebAssembly is not a documented target, list **WebAssembly among the four missing Web APIs** (with URLPattern, WebSocket, BroadcastChannel), and list `node:wasi` as missing; porffor.dev's ambition list still includes "WebAssembly support".

**Coverage (project-published, on the C/native path).** The docs call Porffor "alpha and still has gaps, but a lot of JavaScript and Node code already works". Per-feature Test262 percentages listed: "Nearly all of ES2015 through ES2027 works", with examples — classes 99.1%, template literals 100%, destructuring 99.9%, generators 99.0%, async iteration 99.2%, BigInt 93.5%, Temporal 99.8%, decorators 96.3%; weaker areas: tagged templates 55.6%, direct `eval`/`new Function` 86.7%, `Proxy` 85.2%, `SharedArrayBuffer`/`Atomics` 70.7%, Annex B 78.0%, `String.prototype.normalize` missing. Node core modules: 28 of 50 work, 10 partial, 12 missing (missing include `cluster`, `http2`, `sqlite`, `repl`, `domain`, `wasi`). Web APIs: 18 of 22 work. The project site claims 76.8% of 1,295 popular npm packages compile with output matching Node and 96.8% of Effect's suite passes; those are project claims.

**Semantics and runtime.** No runtime code generation: `eval`, `new Function` and `node:vm` "can only run strings known at build time". "No stack frames": `Error.stack` contains only the message. Infinite recursion crashes instead of throwing `RangeError`. `Function.prototype.toString` returns `[native code]`. alpha 28 release notes mention a "conservative GC scanning of absolute arena pointers" and "cap heap at 2GiB", so the runtime has its own garbage collector over a linear heap. TypeScript is accepted directly (enums, namespaces, parameter properties, decorators) without type checking. ESM/CommonJS, `node_modules`, dynamic imports and a default-export `fetch` handler (creating a native HTTP server via `node:http`/`https`/`net`) are documented. `--safe` rejects escape hatches (inline C, native linking, Node builtins).

**Build and usage** (README):

```sh
curl -fsSL https://porffor.dev/install.sh | sh
porf hello.js            # prints: hello world!
porf hello.js -o hello   # [1.1s] compiled hello.js -> hello (84.0KB)
```

**Performance and size claims (project).** porffor.dev: ~0.9 MB/app versus 23 MB/app for self-hosted workerd and 37 MB/app for Node containers; a React SSR demo at 2.6 MB versus Node 137 MB, Deno 79 MB, Bun 59 MB. These are the project's own charts; not independently verified.

**Limitations.** Alpha; no runtime codegen; no stack traces; workers run only the program's own file; limited locale data (month/day names English-only); native/C targets only (Wasm not verified); Node module and Web API gaps above.

**Status and licence.** MIT. Latest release **alpha 28**, tag `alpha-28`, commit `728a70c`, released **2026-12-16** (GitHub Releases page). Releases are published automatically after each push once CI passes (README). Active.

**Sources.** https://github.com/CanadaHonk/porffor ; https://raw.githubusercontent.com/CanadaHonk/porffor/main/README.md ; https://github.com/CanadaHonk/porffor/releases ; https://github.com/CanadaHonk/porffor/releases/tag/alpha-28 ; https://porffor.dev/ ; https://porffor.dev/docs ; https://github.com/CanadaHonk/porffor/tree/main/compiler

---

### 3.6 The QuickJS-in-Wasm family

**QuickJS (Fabrice Bellard) and QuickJS-ng.** QuickJS is a small C interpreter; its page (fetched 2026-12-20) states it implements the **ES2025** specification, supports modules, async generators and full Annex B, has "near-complete test262 conformance", uses reference counting with cycle removal for GC, and compiles to "367 KiB of x86 code for a simple hello world program"; latest release 2026-06-04; MIT. **QuickJS-ng** (`quickjs-ng/quickjs`) is a fork started after the original "became dormant", aiming at the latest ECMAScript; MIT; commits through 2026-12-18; it is the engine inside Extism's JS PDK and is offered as a quickjs-emscripten variant. Because QuickJS is ordinary C, it is the payload in nearly every "JS on Wasm" build: Javy, quickjs-emscripten, wasm-jseval, wasmedge-quickjs, Extism JS PDK, and quickjs-ng's own `qjs-wasi-reactor.c`.

**quickjs-emscripten (justjake).** TypeScript/JS bindings to QuickJS "compiled to WebAssembly". The C library is wrapped by a C shim whose `QTS_` functions are exported through a generated header and a TypeScript FFI class, compiled with Emscripten. Four variants: `RELEASE_SYNC` (default, fastest/smallest), `RELEASE_ASYNC` (Asyncify transform so the Wasm module can pause while the host performs async work), and DEBUG variants. Separate packages: `quickjs-emscripten-core` plus a wasmfile package such as `@jitl/quickjs-wasmfile-release-sync` (~1.3 MB); the main package with four variants is ~9.04 MB installed. README claims "most of ES2023" and hosts: browsers, Node.js, Deno, Bun, Cloudflare Workers, and QuickJS itself. Semantics: most values are handles into the Wasm heap and must be disposed; no host functionality is exposed by default; runtime controls include `setMemoryLimit`, `setMaxStackSize`, `setInterruptHandler`; promises need `runtime.executePendingJobs()`; ES modules via `{ type: "module" }`. Limitations: Asyncify allows only one suspended async call per Wasm module (re-entrant suspension can crash) and is larger/slower (~1 MB vs 500 KB); handles must be disposed; the project "has not been audited" for security. Status: MIT (LICENSE file); npm 0.32.0; last commit 2026-07-23; active. `@sebastianwessel/quickjs` (npm 3.1.0, "execute JavaScript and TypeScript code in a WebAssembly QuickJS sandbox") is a higher-level sandbox built on this approach.

**wasm-jseval (maple3142).** An early (2020) "safe eval library based on WebAssembly and Duktape/QuickJS" exposing `duktapeEval` and `quickjsEval` with an async `getInstance()`; Duktape build ~348 kB (~154 kB gzipped), QuickJS build ~484 kB (~225 kB gzipped); only JSON-serializable values cross the boundary; Duktape handles ES5 plus some ES6/ES7, QuickJS "almost complete feature set of ES10" (README). MIT; last commit 2020-01-04; dormant. Historically important as an early demonstration of the sandbox pattern; not a current choice.

**wasmedge-quickjs (Second State).** "A high-performance, secure, extensible, and OCI-complaint JavaScript runtime for WasmEdge." Built with `cargo build --target wasm32-wasi --release`, producing `wasmedge_quickjs.wasm`, then run as `wasmedge --dir .:. target/.../wasmedge_quickjs.wasm example_js/hello.js`. Apache-2.0 (plus a QuickJS licence file); last commit 2024-10-15; dormant.

**Extism JS PDK.** Extism is a plugin framework (BSD-3-Clause) with host SDKs for many languages and guest PDKs including JavaScript. `extism-js` compiles JS/TS into a self-contained Wasm module: load the engine module containing QuickJS-ng, initialize a QuickJS context and load the source, generate Wasm proxy functions for exports, snapshot with Wizer; `--wasi` is currently required. README limitations: no OS/I/O, event loop or background work; `async`/`await` works only over already-resolved values (a `fetch()` Promise is synchronous under the hood); no Node APIs (`Buffer` is a polyfill), no DOM/`setTimeout`/streams/dynamic `import()`; supports "up to ES2020 syntax", output must be CommonJS bundled for `es2020` or lower; complex types cross via JSON; host functions accept at most five `I64` arguments. Latest commit 2026-08-17; active.

**Boa (boa-dev).** An embeddable JavaScript engine "written in Rust"; README claims support for "more than 90% of the latest ECMAScript specification" and links Test262 results. It is not a turnkey JS-to-Wasm compiler, but it builds for Wasm: `wasm32-unknown-unknown` (enable the `js` feature and set the `getrandom` backend) with "WASI and Emscripten target variants handled automatically", and there is a Wasm playground. README references `boa_engine = "0.21.0"`; dual-licensed MIT or Unlicense; last commit 2026-12-17; active.

**Sources.** https://bellard.org/quickjs/ ; https://github.com/quickjs-ng/quickjs ; https://github.com/quickjs-ng/quickjs/commits/master.atom ; https://github.com/justjake/quickjs-emscripten ; https://raw.githubusercontent.com/justjake/quickjs-emscripten/main/LICENSE ; https://github.com/justjake/quickjs-emscripten/commits/main.atom ; https://registry.npmjs.org/quickjs-emscripten/latest ; https://registry.npmjs.org/@sebastianwessel/quickjs/latest ; https://github.com/maple3142/wasm-jseval ; https://github.com/maple3142/wasm-jseval/commits/master.atom ; https://github.com/second-state/wasmedge-quickjs ; https://github.com/second-state/wasmedge-quickjs/commits/main.atom ; https://github.com/extism/js-pdk ; https://github.com/extism/js-pdk/commits/main.atom ; https://github.com/extism/extism ; https://github.com/boa-dev/boa ; https://github.com/boa-dev/boa/commits/main.atom

---

### 3.7 Jawsm (Jaws)

**What it is.** `drogus/jaws`, shown on Hacker News as "Show HN: Jaws – a JavaScript to WASM ahead-of-time compiler" (2024-11-09). README: "A JavaScript to WASM compiler" written in Rust, producing a standalone Wasm binary, "similar in goal to porffor but with a different implementation". Apache-2.0.

**How it works.** It translates JavaScript syntax into Wasm instructions using **Wasm GC, exception handling and tail calls**, with runtime types/functions implementing JS semantics (much of the runtime is handwritten WAT — "a few thousand lines" at launch) and code generated through the `tarnik` macro; scopes and closures are simulated with explicit scope chains and function objects. The author's stated purpose was **server-side WebAssembly sandboxing**, not faster browser JavaScript, and he expected generated binaries to stay small ("a few KB" at launch, "under roughly 50 KB" hoped) compared with multi-MB embedded engines.

**Coverage.** README: implemented priorities are closures/scopes, `try`/`catch`, `async`/`await` and generators; also `var`/`let`/`const`, loops (`do..while`, `while`, `for`, `for..in`, `for..of`), `switch`, limited `break`/`continue`, string and number literals and basic operators, booleans, arrays and most Array functions, object literals, `new`, limited Promise APIs, and "very basic BigInt". Notable gaps: most builtins and methods, `RegExp`, BigInt arithmetic. **About 25% of Test262** (README; the launch post two weeks in said ~12%). `eval` was intended to require custom host functions and be off by default. The SHA-256 string encoding is not documented on the pages fetched.

**Semantics and host boundary.** Values live in Wasm GC structs; exceptions use Wasm EH; the author noted on HN that numbers were then boxed in structs and that TypeScript types could later drive optimization. The launch post said it aims to depend only on WASI preview 2, with some host glue needed at the time.

**Build and usage.** `./execute.sh --cargo-run path/to/script.js`; requires Cargo, a recent `wasm-tools` and Node.js v23.0.0+.

**Limitations.** Experimental, incomplete standard library, no RegExp, ~25% Test262. Most importantly, it is dormant: the last commit is **2025-04-06** ("Update README"; preceding commits implement Array.prototype methods), so the project appears abandoned after roughly six months of work.

**Status and licence.** Apache-2.0; last commit 2025-04-06 (commit feed).

**Sources.** https://github.com/drogus/jaws ; https://github.com/drogus/jaws/commits/main.atom ; https://news.ycombinator.com/item?id=42095879

---

### 3.8 AssemblyScript

**What it is.** "A TypeScript-like language for WebAssembly": "compiles a variant of TypeScript" ("basically JavaScript with types") to WebAssembly "with the help of Binaryen" (README). Apache-2.0. Latest release **v0.28.21 on 2026-11-29** (GitHub Releases; npm 0.28.21). It is the most widely used TS-like Wasm language, and the rest of this section stresses that **it is not JavaScript**.

**How it works.** Strictly typed, ahead-of-time compilation from source to Wasm ("not an interpreter or a 'VM in a VM'", FAQ); `asc fib.ts --outFile fib.wasm --optimize`. Binaryen is the backend. The standard library (`Math`, `Array<T>`, `String`, `Map<K,V>`, typed arrays) is "largely implemented in linear memory" and some WebAssembly-specific builtins map to instructions (`load<i32>`, `i32.ctz`, etc.).

**Coverage (from the project's implementation-status page).**

- Implemented: classes/OOP (mostly linear memory; access modifiers not enforced; basic interfaces), generics (monomorphized), GC "through linear memory, independently of the host GC", strings/arrays via the standard library, host bindings, object literals for bare classes, symbols in the standard library, debug info/source maps.
- Partial/limited: union types only for nullable class types, and "There is no `any` type"; no `RegExp`, `JSON` or `Date` in the standard library (community libraries exist; Date has initial UTC support); no iterators or `for..of` (APIs return arrays); no rest parameters; **closures capturing local variables are unsupported**; no Promises/async-await ("no event loop exists yet"); BigInt not supported (Wasm 64-bit integers instead).
- Not supported: exceptions ("throwing aborts execution"), dynamic JavaScript features (arbitrary property assignment, implicit string conversion, undeclared properties, prototypes, `arguments`, runtime reflection), and `eval` by design.
- In progress on the status page: Wasm-backed exception handling, GC, threads, memory64, stringref.

**Semantics and differences from JavaScript.** Static types from the WebAssembly type set (`i32`, `f64`, ...), linear-memory management, no `any`, no dynamic prototype chain, no boxed closures, no JS standard library semantics (`String`, `Array` are the AssemblyScript runtime's). The FAQ: TypeScript targets a "dynamic just-in-time compiled language" while AssemblyScript emits a "static WebAssembly binary"; full TypeScript compatibility is unlikely, though "sufficiently strict TypeScript code" is often adaptable with modest effort; whether npm libraries work "depends" (packages need AssemblyScript-compatible sources or host bindings).

**Build and usage** (introduction page):

```ts
export function fib(n: i32): i32 {
  var a = 0, b = 1
  if (n > 0) {
    while (--n) {
      let t = a + b
      a = b
      b = t
    }
    return b
  }
  return a
}
```

```sh
asc fib.ts --outFile fib.wasm --optimize
```

**Limitations.** A separate language, not JS; linear-memory GC; no exceptions/async/iterators/capturing closures; 0.x version; toolchain still requires TypeScript-aware authoring (linting is limited; TypeScript tooling is reused).

**Sources.** https://github.com/AssemblyScript/assemblyscript ; https://github.com/AssemblyScript/assemblyscript/releases ; https://www.assemblyscript.org/ ; https://www.assemblyscript.org/introduction.html ; https://www.assemblyscript.org/status.html ; https://registry.npmjs.org/assemblyscript/latest

---

### 3.9 Remaining implementations (short entries)

**Wasmnizer-ts (web-devkits).** "Toolchain for compiling TypeScript to WasmGC." TypeScript's static types become WasmGC types; `any` and dynamic types are handled through host APIs (`libdyntype` for dynamic objects, `libstruct-indirect` for runtime-indexed field access, `libstd` for native stdlib functions such as `console.log`), with Binaryen as the optimizer. Components: `ts2wasm-compiler`, `ts2wasm-stdlib`, `ts2wasm-runtime-library`. Static data structures need no internal allocator or GC. README: a "strict subset of TypeScript", "highly experimental and under active development, DO NOT use in production"; mandatory WasmGC, EH for try-catch, optional stringref. Hosts: WAMR's `gc_refactor` branch implements all three API families; Chrome and Node.js 20.6.1+ implement part of `libdyntype` in JavaScript. Apache-2.0 WITH LLVM-exception; **last commit 2024-04-26**, so dormant for over two and a half years. URL: https://github.com/web-devkits/Wasmnizer-ts (commit dates from https://github.com/web-devkits/Wasmnizer-ts/commits/main.atom).

**Walt (ballercat).** "A JavaScript-like syntax for WebAssembly text format"; "It's JavaScript with rules": a thin layer of syntax sugar over `.wat`, with explicit Wasm types (`export function fibonacci(n: i32): i32`), implemented in JS with zero dependencies and no LLVM; `.walt` files compile directly to Wasm binary. It has no dynamic JS semantics at all. MIT; alpha; 4.6k stars; last commit **2023-01-02** (a spelling fix; substantive work ended in 2019). Dormant. URL: https://github.com/ballercat/walt

**Speedy.js (MichaReiser).** A historical (2016–2017) compiler for "a well considered, performance pitfalls free subset of JavaScript targeting WebAssembly": a custom TypeScript fork with an `int` type, `"use speedyjs"` directives, an LLVM installation with the experimental WebAssembly backend, and `async function fib(value: int): Promise<int>`. MIT; **archived by the owner on 2023-04-22**; last commit 2017-10-23. Predecessor in spirit to AssemblyScript. URL: https://github.com/MichaReiser/speedy.js

**Perry (PerryTS).** A native TypeScript/JavaScript compiler written in Rust: SWC parses, a Perry IR resolves types and lowers, LLVM emits ARM64/x86-64/WASM, and the Perry runtime and GC are statically linked; an optional embedded V8 fallback exists for packages needing engine semantics. Targets include macOS, Windows, Linux, iOS, Android, watchOS/tvOS/visionOS, "Web/WASM" ("Web and WASM are aliases", `--target web`), and UI backends. Pre-1.0 (v0.5 line; benchmark snapshot dated 2026-09-23); MIT; very active (commits 2026-12-20). Project claims: 53 tracked `node:*` modules, 3,371 of 4,340 Node 26 tests passing, target 97%; named gaps include `Proxy`, decorators, weak refs; packages with native addons or engine-specific semantics may need the V8 fallback; the site publishes benchmarks where Perry loses to Node/Bun. **WASI is not mentioned on perryts.com**; the jco README lists "an experimental Perry backend for WASI P2 commands", and a search snippet attributed to a jco 1.7.0 note (not fetched) says published Perry releases do not include the WASI target. Treat Perry's WASI status as unverified. It is primarily a native compiler; its relevance here is the WebAssembly web target and the jco integration. URLs: https://github.com/PerryTS/perry , https://www.perryts.com/ , https://github.com/PerryTS/perry/commits/main.atom

**TranspileJS (research, not verified).** A search result listed "TranspileJS, an Intelligent Framework for Transpiling JavaScript to WebAssembly", SLE 2025 (DOI 10.1145/3732771.3742714), motivated by code security. The ACM page returned HTTP 403 and no public tool/repository was verified; it is therefore not in the landscape table.

---

## 4. WebAssembly specifications that matter to a converter

All statuses below are quoted from the pages fetched on 2026-12-20.

### 4.1 Core WebAssembly specification

| Version | Status (as fetched) | Source |
|---|---|---|
| WebAssembly Core Specification 1.0 | "W3C Recommendation, 5 December 2019" | https://webassembly.org/specs/ |
| WebAssembly Core Specification 2.0 | "W3C Candidate Recommendation Draft, 16 June 2025" | https://webassembly.org/specs/ |
| Living specification / 3.0 | The spec at `webassembly.github.io/spec/core/` labels itself "Release 3.0 (2026-12-11)". The W3C TR index lists "WebAssembly Core Specification" (shortname `wasm-core-2`) as "Candidate Standard, 11 December 2026" (latest CR snapshot 17 December 2024) and "WebAssembly JavaScript Interface" (`wasm-js-api-2`) as "Candidate Standard, 11 December 2026". WebAssembly 1.0 remains the only W3C "Standard" (Recommendation) in that index; the 3.0 text is on the Recommendation track as a Candidate Recommendation Draft, not a final Recommendation. | https://webassembly.github.io/spec/core/ ; https://www.w3.org/TR/?title=webassembly ; https://www.w3.org/TR/wasm-js-api-2/ |

**Features in the 3.0 spec** (from the "Finished Proposals" list, all Phase 4, with spec version "3.0"): Tail call, Extended Constant Expressions, Typed Function References, **Garbage collection**, Multiple memories, Relaxed SIMD, Custom Annotation Syntax in the Text Format, Branch Hinting, **Exception handling**, **JS String Builtins**, Memory64. Spec 2.0 finished proposals: Non-trapping float-to-int conversions, Sign-extension operators, Multi-value, JavaScript BigInt to WebAssembly i64 integration, Reference Types, Bulk memory operations, Fixed-width SIMD. Spec 1.0: MVP, Import/Export of Mutable Globals. (https://raw.githubusercontent.com/WebAssembly/proposals/main/finished-proposals.md)

### 4.2 Active proposals (status tracker)

The proposals README (https://raw.githubusercontent.com/WebAssembly/proposals/main/README.md) lists active proposals in these phases:

- **Phase 5 – The Feature is Standardized (WG):** JS Promise Integration; Web Content Security Policy. (Phase 5 entries "have not yet been merged to the spec".)
- **Phase 4 – Standardize the Feature (WG):** Threads; Compact Import Section; Wide Arithmetic.
- **Phase 3 – Implementation Phase (CG + WG):** ESM Integration; Stack Switching; Extended Name Section; Custom Page Sizes; Custom Descriptors and JS Interop.
- **Phase 2 – Proposed Spec Text Available (CG + WG):** Relaxed dead code validation; Numeric Values in WAT Data Segments; Rounding Variants; Compilation Hints; JS Primitive Builtins; Acquire-Release Atomics; Multibyte Array Access; FP16.
- **Phase 1 – Feature Proposal (CG):** Type Imports; **Component Model**; WebAssembly C and C++ API; Flexible Vectors; Memory control; Reference-Typed Strings; Profiles; Shared-Everything Threads; Frozen Values; More Array Constructors; JIT Interface; Type Reflection for WebAssembly JavaScript API; JS Text Encoding Builtins.

What this means for a JS-to-Wasm converter: Wasm GC, exception handling, tail calls, typed function references, memory64 and JS String Builtins are finished and in the 3.0 spec; stack switching and JSPI (both relevant to async/await across the host boundary) are not finished (Phase 3 and Phase 5 respectively as listed above); Component Model is still listed as a Phase 1 active proposal even though WASI previews ship on top of it (see 4.4).

### 4.3 JavaScript API

The **WebAssembly JavaScript Interface** is a W3C Candidate Recommendation Draft dated 11 December 2026 (`wasm-js-api-2`), covering module construction/instantiation, imports/exports, memory, tables, globals, functions, tags, exceptions, error objects and string builtins. The JS API pieces that matter most to JS converters: **JS String Builtins** (finished, in Spec 3.0), **JS Promise Integration** (Phase 5 active), **ESM Integration** (Phase 3), **Custom Descriptors and JS Interop** (Phase 3), **Type Reflection for WebAssembly JavaScript API** (Phase 1). Sources: https://www.w3.org/TR/wasm-js-api-2/ ; proposal list above.

### 4.4 WASI and the Component Model

- **WASI** (https://github.com/WebAssembly/WASI) is "a set of APIs being developed for eventual standardization by the WASI Subgroup of the WebAssembly Community Group". It is not a W3C Recommendation. Three previews:
  - **WASI 0.1 / Preview 1** — original revision using the witx IDL, POSIX/CloudABI-influenced, widely used (`wasi_snapshot_preview1`).
  - **WASI 0.2 / Preview 2** — modular API collection defined with WIT, based on the Component Model. The component-model repo says 0.2.0 was "the first release based on the Component Model" (shared-nothing/shared-everything linking, high-level value types, resources with handles, WIT).
  - **WASI 0.3 / Preview 3** — "the current preview"; replaces explicit streams and polling with the Component Model's composable async features (`future` and `stream` types).
- **WASI releases** (https://github.com/WebAssembly/WASI/releases): **v0.3.0 — 11 Jun** (2026): "WASI 0.3 is official, and async is now native to WebAssembly Components", rebased on Component Model async primitives with substantial `wasi:cli`, `sockets`, `http`, `filesystem`, `clocks` changes; **v0.3.1 — 11 Aug** (2026): `map<K, V>` and `implements` WIT features; **v0.3.2 — 13 Oct** (2026): process/docs; **v0.3.3 — 08 Dec** (2026, latest): adopts Component Model cooperative threading, "enabling pthreads/C++/Python threading without guest emulation". Release-candidate dates on the page carry the year 2026; the final-release entries show day and month only, so the 2026 year for v0.3.0–v0.3.3 is inferred from ordering.
- **Component Model** (https://github.com/WebAssembly/component-model): WIT IDL, Canonical ABI, text/binary formats, linking modes, resource handles, async/concurrency. Its status: "currently being developed incrementally as part of" WASI "Developer Preview" releases; the repo says a formal spec and reference interpreter are future work; the proposals tracker lists Component Model under "Phase 1 – Feature Proposal (CG)". 0.3.1 added `map<K,V>` plus `implements` and `external-id` attributes; 0.3.3 added cooperative threads.

For converters, the component model is the host boundary used by ComponentizeJS/StarlingMonkey and jco (`WASI 0.2` today, `WASI 0.3` in starlingmonkey-ng); Javy targets WASI preview 1 or preview 2 via its plugin API; the older AOT compilers (JS², Jawsm) rely only on finished core Wasm proposals and either no host imports (JS² standalone) or a minimal host interface.

---

## 5. WASM runtimes and the reverse direction

### 5.1 Runtimes that host the above

| Runtime | Form | Host-language bindings (as verified on the fetched page) | Notes | Source |
|---|---|---|---|---|
| **Wasmtime** | Standalone + embeddable | Rust, C, C++, Python, .NET, Go, Ruby (Bytecode Alliance); community: Elixir (`wasmex`), Perl (`Wasm::Wasmtime`). No official JS bindings listed | Apache-2.0; runs components (`wasmtime run` / `wasmtime serve`); v51.0.2 released 2026-12-17 (releases feed) | https://github.com/bytecodealliance/wasmtime |
| **Wasmer** | Standalone + embeddable | JS/TS SDK (Node.js 20+ and browser), Rust SDK, Python SDK, Swift SDK, Rust API, C API | MIT; v7.6.0 released 2026-12-04 (releases feed) | https://github.com/wasmerio/wasmer |
| **WasmEdge** | Standalone + embeddable SDKs | Go, Rust, C SDKs; can run programs from C/C++, Rust, Swift, AssemblyScript, Kotlin, JavaScript | Apache-2.0; 0.19.0 released 2026-12-18 (releases feed); JS via the separate wasmedge-quickjs runtime | https://github.com/WasmEdge/WasmEdge |
| **WAMR** (WebAssembly Micro Runtime) | Embeddable (small footprint) | Go, Python, Rust (plus C core) | Apache-2.0 with LLVM exception; interpreter, AOT and JIT; supports Wasm GC and exception handling per README | https://github.com/bytecodealliance/wasm-micro-runtime |
| **wasm3** | Embeddable interpreter | Python3, Rust, C/C++, D, Go, Zig, Perl, Swift, .NET, Nim, Arduino/PlatformIO/Particle, QuickJS; runs itself | MIT; "minimal-maintenance phase"; passes `wg-3.0/test/core`; **no Wasm GC**; tail calls supported; SIMD N/A | https://github.com/wasm3/wasm3 |
| **wazero** | Embeddable (Go) | Go only ("zero dependency WebAssembly runtime for Go developers") | Apache-2.0; Core 1.0 and 2.0 compliant; AOT compiler (default) plus interpreter; no Wasm GC/threads/EH mention on the fetched page | https://github.com/tetratelabs/wazero |
| **Chicory** | JVM runtime (pure Java, no JNI) | Java (JVM) | Apache-2.0; interpreter/compiler engines, AOT compiler, WASIp1; Wasm GC and multi-memory are on the roadmap for 2026 | https://github.com/dylibso/chicory |
| **Extism** | Plugin framework on top of Wasm runtimes | Host SDKs: Rust, JavaScript (Web, Node, Deno, Bun), Elixir, Go, Haskell, Java, .NET, OCaml, Perl, PHP, Python, Ruby, Zig, C, C++; guest PDKs include JS, Rust, Python, Go, AssemblyScript, .NET, C, C++, Zig | BSD-3-Clause; adds persistent module state, host-controlled HTTP, limiters/timers | https://github.com/extism/extism |
| **Browser / Node.js / Deno / Bun engines** | Native Wasm hosts with built-in JS | n/a (the host itself is a JS engine) | V8, SpiderMonkey and JavaScriptCore ship Wasm engines; browsers already run JS natively, so "JS to Wasm" in the browser only makes sense for isolation or shipping components | — |

### 5.2 The reverse direction, briefly

- **C/C++/LLVM → Wasm: Emscripten.** "A complete compiler toolchain to WebAssembly, using LLVM, with a special focus on speed, size, and the Web platform" (https://emscripten.org/); it compiles C/C++ and any LLVM-targeting language and is itself the back end Static Hermes uses for its C output.
- **Rust → Wasm: wasm-bindgen** (and wasm-pack). wasm-bindgen "facilitat[es] high-level interactions between Wasm modules and JavaScript" (https://github.com/rustwasm/wasm-bindgen; Apache-2.0/MIT; MSRV table lists 0.2.131, with 0.2.129 dated 2026-09-23).
- Other ecosystems have their own Wasm toolchains (for example TinyGo, Blazor for C#, Kotlin/Wasm, Dart); they were not surveyed here.
- **Why compile JS to Wasm at all when browsers run JS natively?** Not for speed. The reasons given by the projects and practitioners are: isolation/sandboxing untrusted JS (wasm-jseval, quickjs-emscripten, Extism plugins, Jawsm's stated motivation); portability to non-JS hosts and WASI/cloud platforms (Javy for Shopify Functions, ComponentizeJS/StarlingMonkey for components); deterministic execution (ComponentizeJS can disable clocks and random); memory density and cold start on servers (Porffor's density claims, Convex's 12 MB vs 35 MB per environment); and Wasm's lack of a JIT means engine-on-Wasm runs interpretively (Igalia 2026; Shopify 2023: ~3x slower than Rust Wasm; JS² FAQ: AOT Wasm can win on compute-heavy cases but is not always faster than a warmed-up JS JIT).

---

## 6. Gaps and observations

**No implementation does everything well.** The landscape splits cleanly: engine-on-Wasm systems have the language, the AOT compilers have the size/independence.

1. **Real JS needs an engine, and engines in Wasm cannot JIT.** Wasm does not allow JIT code generation today (Igalia), so Javy/ComponentizeJS/quickjs-emscripten run an interpreter. JS²'s FAQ states JIT-disabled engines are roughly an order of magnitude or more slower; the Convex experiment only moved the hottest ~20% of modules to Wasm and left the rest on V8. The AOT workaround is to compile speculatively with type feedback and emit Wasm GC code (JS², Jawsm, the Igalia `jac` experiment), but none is complete.

2. **Conformance stops at Test262.** Even JS²'s 88.1% on Test262 does not cover Web APIs, Node.js behaviour, or npm packages (JS² README). Gaps cluster in the same places across the AOT compilers:
   - **Dynamic code:** runtime `eval` / `new Function` / `import()` — JS² falls back to a separate interpreter provider for runtime-only source; Porffor restricts `eval` to build-time-known strings; Static Hermes links an embedded interpreter; Jawsm planned host functions and off-by-default; AssemblyScript excludes it.
   - **Meta-programming objects:** `Proxy`/`Reflect` — missing in JS² (trap dispatch), a named gap in Perry, partial in Porffor (85.2% Test262).
   - **Weak references/finalization:** `WeakRef`/`FinalizationRegistry` missing in JS²; weak refs a named gap in Perry.
   - **Shared memory/threads:** `SharedArrayBuffer`/`Atomics` missing in JS²; Porffor 70.7%.
   - **`Temporal` and Intl:** missing in JS²; Porffor has Temporal at 99.8% but only partial locale data; AssemblyScript has none.
   - **Regex:** missing in Jawsm and AssemblyScript; partial in JS² and Porffor.
   - **Sloppy mode:** JS² supports strict mode only (no `with`, `arguments.callee`, `__proto__`, legacy octals).
   - **Async/event loop:** missing in AssemblyScript (no Promises/async-await), constrained in Extism's JS PDK (async only over resolved values; no timers), constrained in ComponentizeJS (imports must be synchronous; pending component-model async), disabled in the 2023 Javy design; Javy and ComponentizeJS only resolve exported promises by running an event loop to completion.
   - **Node/npm compatibility:** Porffor is the outlier that targets Node compatibility directly (28/50 core modules, project's own count); JS², Jawsm, Wasmizer-ts and the TS-like languages have essentially no Node library story.

3. **The host boundary is where most projects spend their design effort.** Choices seen: a custom `Javy.IO` binary I/O global (Javy), WIT + component model + WASI 0.2/0.3 (ComponentizeJS/StarlingMonkey/jco), host-API imports generated from Web IDL/TypeScript definitions (JS²), `libdyntype`/`libstruct-indirect` host libraries (Wasmnizer-ts), a minimal WASI preview 2 target (Jawsm), or a Wasm plugin ABI (Extism). Strings are the recurring pain point: JS strings are UTF-16 code units with different semantics from UTF-8 bytes; quickjs-emscripten, Javy (2023: UTF-8-only helpers) and ComponentizeJS's TextEncoder/TextDecoder all deal with this at the boundary, JS² calls "string build-and-hash" its worst case, and Wasm's JS String Builtins / reference-typed strings / JS text-encoding proposals (Phase 1) are efforts to standardize pieces of it.

4. **Garbage collection has three different answers.** (a) Wasm GC: JS², Jawsm, Wasmnizer-ts; (b) the engine's own GC inside Wasm: QuickJS's reference counting + cycle removal, SpiderMonkey's GC, Boa's GC; (c) a runtime's own GC over linear memory: Porffor (conservative scanning, 2 GiB heap cap), AssemblyScript (linear-memory GC). Only (a) lets the host collect JS objects, but every AOT compiler using it needs Wasm GC + typed function references + EH (and often tail calls) from the runtime — JS² requires Wasmtime 46+ with explicit flags, warns that `-W all-proposals=y` fails because of stack switching, and says WAMR/WasmEdge support "is still maturing"; wasm3 has no Wasm GC at all and wazero's page does not claim it.

5. **Size and startup.** Engine-on-Wasm: Javy static "at least 869 KB" vs dynamic 1–16 KB (with a shared provider); ComponentizeJS "around 8MB" embedding per component; quickjs-emscripten ~1.3 MB (core + release-sync wasmfile) to ~9 MB (all variants); wasm-jseval 348/484 kB; Javy's static output was "at least 800 KB" in 2023 and Wizer snapshots cut startup. AOT: JS² cites ~100 bytes as a starting AOT footprint; Jawsm aimed for under ~50 KB; Static Hermes' demo was 2.6 MB; Porffor's `hello` was 84 KB native. No engine-free AOT compiler yet combines small output with full language coverage.

6. **What a new JS → Wasm converter would have to solve that existing ones do not:**
   - A Wasm GC object model for all JS values with an escape hatch to boxed/dynamic representation, plus a way to do speculative optimization without a JIT (guards + deopt/fallback) — JS² and Jawsm show the shape, not the full solution.
   - Correct UTF-16 string semantics on top of Wasm GC arrays / `stringref` / JS String Builtins, without a host helper for every operation.
   - Exceptions with JS stack traces (Porffor's "no stack frames" is a warning), `try`/`finally` interactions with async and generators, and proper `async`/`await` once host calls are involved — which today needs either the component model's async (WASI 0.3 / starlingmonkey-ng), JSPI (Phase 5, not merged), or stack switching (Phase 3), none of which is a finished core-spec feature.
   - `Proxy`/`Reflect`, `WeakRef`/`FinalizationRegistry`, `SharedArrayBuffer`/`Atomics`, `Temporal`, full Intl, dynamic `import()` and runtime `eval` — every existing AOT compiler skips at least several of these.
   - A real host story: either the component model/WIT world of WASI 0.2/0.3 or a well-specified JS-host adapter layer, plus a clear security/sandbox model and deterministic mode.
   - Ecosystem compatibility beyond Test262 (npm packages, Node built-ins), which is the gap between "passes conformance tests" and "runs real JavaScript".
   - Startup and size budget: snapshotting (Wizer) or precompiled bytecode for the engine route; module-size analysis for the AOT route.

**Bottom line.** As of 2026-12-20, "JavaScript to WebAssembly" in production means *packaging a real engine*, and the ecosystem is standardizing that packaging around WASI/component model (ComponentizeJS/StarlingMonkey), Wizer snapshots, and dynamic linking (Javy). Direct AOT compilation of JavaScript to Wasm is an active research frontier — JS² is the most conformant and most active, Porffor is the most conformant AOT JS compiler but currently targets C/native rather than Wasm, Static Hermes shows a C-routed path used in one production-like experiment, and the rest are dormant, archived, or different languages altogether.

---

## 7. Sources

All fetched 2026-12-20.

**Implementations**

- https://github.com/bytecodealliance/javy — Javy description, build/run example, dynamic (1–16 KB) vs static (≥869 KB) sizes, Apache-2.0.
- https://github.com/bytecodealliance/javy/releases — v9.1.0, 30 Jul 2026; QuickJS via RQuickJS, bytecode, plugin API, bytecode stripping.
- https://github.com/bytecodealliance/javy/commits/main.atom — last commit 2026-12-09.
- https://github.com/bytecodealliance/javy/blob/ee538fed56e408eb69db9be1f9967071014eaaf5/docs/docs-contributing-architecture.md — crates (`javy-cli`, `javy-codegen`, `javy`, `rquickjs`, `javy-plugin`, `javy-plugin-api`).
- https://shopify.engineering/javascript-in-webassembly-for-shopify-functions — 2023-02-09 architecture, QuickJS ES2020 claim, Wizer, dynamic linking provider, event-loop limitation, UTF-8 helpers, sizes, ~3x slower than Rust, 256 KB/5 ms limits.
- https://blogs.igalia.com/compilers/2026/05/25/five-years-of-javascript-on-webassembly/ — Igalia's 2026 retrospective; Javy timeline; no JIT in Wasm; `jac` experiment numbers.
- https://github.com/bytecodealliance/StarlingMonkey — description, WASI 0.2.0, `starling.wasm`/`starling-raw.wasm`, build/run, fetch example, production-use claim, Apache-2.0.
- https://github.com/bytecodealliance/StarlingMonkey/commits/main.atom — release 0.5.2 (2026-11-23), last commit 2026-12-02, NightMonkey integration.
- https://github.com/bytecodealliance/ComponentizeJS — current README: StarlingMonkey embedding (~8 MB), Wizer, Weval, NightMonkey, usage, limitations, Apache-2.0 WITH LLVM-exception.
- https://cdn.jsdelivr.net/npm/@bytecodealliance/componentize-js@0.23.0/README.md — supported APIs, feature toggles (stdio/random/clocks/http/fetch-event), sync/async exports, sync imports.
- https://registry.npmjs.org/@bytecodealliance/componentize-js/latest — version 0.25.1.
- https://github.com/bytecodealliance/starlingmonkey-ng — upcoming runtime, WASI 0.2/0.3 targets, limitations.
- https://github.com/bytecodealliance/starlingmonkey-ng/commits/main.atom — last commit 2026-11-23.
- https://github.com/bytecodealliance/jco — jco features (componentize-js, componentize-qjs, Perry backend), usage, Apache-2.0 WITH LLVM-exception.
- https://registry.npmjs.org/@bytecodealliance/jco/latest — version 1.44.0.
- https://github.com/bytecodealliance/wizer — Wizer description, moved to Wasmtime repo, Apache-2.0.
- https://github.com/loopdive/js2 — JS² description, WasmGC lowering, targets, Test262 88.1%, limitations, usage, Apache-2.0 WITH LLVM-exception.
- https://js2.loopdive.com/ — feature checklist, FAQ (strict mode, eval policy, footprint numbers, benchmarks caveats).
- https://github.com/loopdive — org listing: `js2` updated 2026-12-20, `js2wasm-baselines`, archived failed refactor.
- https://registry.npmjs.org/@loopdive/js2/latest — version 0.71.0.
- https://github.com/drogus/jaws — Jawsm description, features, ~25% Test262, gaps, licence, usage.
- https://github.com/drogus/jaws/commits/main.atom — last commit 2025-04-06.
- https://news.ycombinator.com/item?id=42095879 — Nov 2024 launch, motivation, ~12% Test262 then, sizes, author's comments on speed and design.
- https://github.com/facebook/hermes — Hermes description, MIT licence.
- https://github.com/facebook/hermes/tree/static_h — `static_h` is main development line, static typing status, TypeScript untyped support.
- https://github.com/facebook/hermes/blob/static_h/doc/blog/2024-12-23-compiling-javascript-to-wasm.md — pipeline, commands, 73K/2.6M outputs, ES6 features demonstrated, embedded interpreter.
- https://convex-in-prod.dev/posts/convex-wasm-compiler/ — 2026-10-26 self-hosted Convex experiment using Static Hermes → C → Emscripten → Wasmtime; results and limitations.
- https://github.com/CanadaHonk/porffor — Porffor description, JS → IR → C, MIT, install/usage examples.
- https://raw.githubusercontent.com/CanadaHonk/porffor/main/README.md — full README details (pipeline rationale, releases).
- https://github.com/CanadaHonk/porffor/releases — latest release page (alpha 28 is latest).
- https://github.com/CanadaHonk/porffor/releases/tag/alpha-28 — alpha 28, commit `728a70c`, 2026-12-16, release notes (2 GiB heap cap, conservative GC scanning, Node modules, etc.).
- https://porffor.dev/ — ambitions (including WebAssembly), alpha status, npm-package/Effect/density claims.
- https://porffor.dev/docs — output targets (native, C), no Wasm target documented, WebAssembly listed missing, per-feature Test262 percentages, Node modules, limitations, `--safe`.
- https://github.com/CanadaHonk/porffor/tree/main/compiler — compiler file listing (no wasm directory).
- https://bellard.org/quickjs/ — QuickJS ES2025 claim, features, GC design, 367 KiB hello world, 2026-06-04 release, MIT.
- https://github.com/quickjs-ng/quickjs — QuickJS-ng description, MIT, fork history.
- https://github.com/quickjs-ng/quickjs/commits/master.atom — last commit 2026-12-18.
- https://github.com/justjake/quickjs-emscripten — quickjs-emscripten description, ES2023 claim, Emscripten build, variants, limitations, usage.
- https://raw.githubusercontent.com/justjake/quickjs-emscripten/main/LICENSE — MIT licence text.
- https://github.com/justjake/quickjs-emscripten/commits/main.atom — last commit 2026-07-23.
- https://registry.npmjs.org/quickjs-emscripten/latest — version 0.32.0.
- https://registry.npmjs.org/@sebastianwessel/quickjs/latest — version 3.1.0, description.
- https://github.com/maple3142/wasm-jseval — wasm-jseval description, engines, sizes, JSON-only boundary, ES level claims, MIT.
- https://github.com/maple3142/wasm-jseval/commits/master.atom — last commit 2020-01-04.
- https://github.com/second-state/wasmedge-quickjs — description, build/run, Apache-2.0.
- https://github.com/second-state/wasmedge-quickjs/commits/main.atom — last commit 2024-10-15.
- https://github.com/extism/js-pdk — pipeline (QuickJS-ng, rquickjs, Wizer), usage, limitations, BSD-3-Clause.
- https://github.com/extism/js-pdk/commits/main.atom — last commit 2026-08-17.
- https://github.com/extism/extism — host SDKs, guest PDKs, BSD-3-Clause.
- https://github.com/boa-dev/boa — Boa description, >90% ECMAScript claim, Wasm build notes, licence.
- https://github.com/boa-dev/boa/commits/main.atom — last commit 2026-12-17.
- https://github.com/AssemblyScript/assemblyscript — description, Binaryen, Apache-2.0.
- https://github.com/AssemblyScript/assemblyscript/releases — v0.28.21, 29 Nov.
- https://registry.npmjs.org/assemblyscript/latest — version 0.28.21.
- https://www.assemblyscript.org/ — doc links, positioning.
- https://www.assemblyscript.org/introduction.html — strictly typed variant, AOT, FAQ on TypeScript/npm.
- https://www.assemblyscript.org/status.html — supported/partial/unsupported features (no any, closures, exceptions, async, iterators, BigInt, etc.).
- https://github.com/web-devkits/Wasmnizer-ts — description, WasmGC, host APIs, status, licence.
- https://github.com/web-devkits/Wasmnizer-ts/commits/main.atom — last commit 2024-04-26.
- https://github.com/ballercat/walt — Walt description, example, MIT, alpha.
- https://github.com/ballercat/walt/commits/master.atom — last commit 2023-01-02.
- https://github.com/MichaReiser/speedy.js — Speedy.js description, LLVM backend, example, MIT, archived 2023-04-22.
- https://github.com/MichaReiser/speedy.js/commits/master.atom — last commit 2017-10-23.
- https://github.com/PerryTS/perry — Perry description, SWC + LLVM, targets, Web/WASM, claims, MIT.
- https://www.perryts.com/ — pipeline, targets (Web/WASM), v0.5, benchmark snapshot 2026-09-23, gaps (Proxy, decorators, weak refs), compatibility claims.
- https://github.com/PerryTS/perry/commits/main.atom — last commit 2026-12-20.

**Specifications and proposals**

- https://webassembly.org/specs/ — Wasm 1.0 Recommendation 5 Dec 2019, Wasm 2.0 CR Draft 16 June 2025, 3.0 spec link, JS API/WASI entries.
- https://webassembly.github.io/spec/core/ — living spec "Release 3.0 (2026-12-11)".
- https://www.w3.org/TR/?title=webassembly — W3C TR index: wasm-core-1 Standard 5 Dec 2019; wasm-core-2 Candidate Standard 11 Dec 2026; wasm-js-api-2 Candidate Standard 11 Dec 2026.
- https://www.w3.org/TR/wasm-js-api-2/ — "WebAssembly JavaScript Interface", W3C Candidate Recommendation Draft, 11 December 2026.
- https://raw.githubusercontent.com/WebAssembly/proposals/main/README.md — active proposals and phases (Phase 5/4/3/2/1 lists).
- https://raw.githubusercontent.com/WebAssembly/proposals/main/finished-proposals.md — finished proposals and their spec versions (1.0, 2.0, 3.0).
- https://github.com/WebAssembly/component-model — component model status (developed via WASI Developer Preview releases), 0.2.0/0.3.0/0.3.1/0.3.3 notes, WIT/Canonical ABI, "formal spec ... future work".
- https://github.com/WebAssembly/WASI — WASI previews 0.1/0.2/0.3 descriptions, prospective standardization by the WASI Subgroup of the W3C WebAssembly CG.
- https://github.com/WebAssembly/WASI/releases — v0.3.0 (11 Jun), v0.3.1 (11 Aug), v0.3.2 (13 Oct), v0.3.3 (08 Dec), v0.2.12, RC dates.

**Runtimes and reverse direction**

- https://github.com/bytecodealliance/wasmtime — description, bindings list, Apache-2.0, component/WASI examples.
- https://github.com/bytecodealliance/wasmtime/releases.atom — v51.0.2 on 2026-12-17 (latest stable in feed), v52.0.0-rc.1 on 2026-12-05.
- https://github.com/wasmerio/wasmer — description, SDK list, MIT.
- https://github.com/wasmerio/wasmer/releases.atom — v7.6.0 on 2026-12-04.
- https://github.com/WasmEdge/WasmEdge — description, SDKs, Apache-2.0.
- https://github.com/WasmEdge/WasmEdge/releases.atom — WasmEdge 0.19.0 on 2026-12-18.
- https://github.com/bytecodealliance/wasm-micro-runtime — description, bindings, GC/EH/WASI support, interpreter/AOT/JIT, licence.
- https://github.com/wasm3/wasm3 — description, bindings, feature table, minimal-maintenance phase.
- https://github.com/tetratelabs/wazero — description, Core 1.0/2.0, AOT compiler/interpreter, Apache-2.0.
- https://github.com/dylibso/chicory — pure-Java runtime, features/roadmap, Apache-2.0.
- https://github.com/extism/extism — framework description, SDKs/PDKs, BSD-3-Clause.
- https://emscripten.org/ — Emscripten description, LLVM-based C/C++ → Wasm toolchain.
- https://github.com/rustwasm/wasm-bindgen — wasm-bindgen description, licence, version table.

---

## 8. Unverified / could not confirm

- **Porffor's WebAssembly output.** The fetched docs (porffor.dev/docs, 2026-12-20) do not document a Wasm target and list WebAssembly among missing Web APIs; the project site lists WebAssembly support only as an ambition. A search snippet of a CanadaHonk X/Twitter post says the project now "targets only C (emscripten/etc for Wasm)", but the post itself was not fetched and the claim is unverified. Any Wasm path via compiling Porffor's generated C with an external toolchain was not tested.
- **Porffor's overall Test262 pass rate.** The docs give per-feature percentages but no overall figure; test262.fyi's data table did not render in the fetched page, so third-party pass-rate numbers could not be verified.
- **JS² repository naming.** The JS² website refers to `github.com/loopdive/js2wasm`, while the Loopdive org page lists `loopdive/js2` (the repo actually fetched). The npm package `@loopdive/js2` and the test262 numbers are from that repo.
- **StarlingMonkey production-use claim.** "Used in production by Fastly's JS Compute platform and Fermyon's Spin JS SDK" is the StarlingMonkey README's own statement; not independently verified.
- **Perry's WASI support.** perryts.com documents a Web/WASM target (`--target web`) but does not mention WASI; the jco README mentions an experimental Perry backend for WASI P2 commands; a search-engine snippet attributed to a jco 1.7.0 note says published Perry releases lack the WASI target. The note itself could not be fetched. Unverified.
- **Static Hermes releases/dates.** No release date or version was fetched for Hermes/Static Hermes; the Wasm capability is documented by the 2024-12-23 blog and the 2026-10-26 Convex post only.
- **Wasm 3.0 W3C status.** The W3C TR page for `wasm-core-2` was too large to fetch directly (>10 MB). The W3C TR index lists it as "Candidate Standard, 11 December 2026" and the living spec says "Release 3.0 (2026-12-11)"; whether 3.0 is a formal W3C Recommendation was not confirmed — the TR index lists only 1.0 documents as "Standard".
- **Component Model phase vs WASI releases.** The proposals README lists Component Model under "Phase 1 – Feature Proposal (CG)" while WASI previews 0.2/0.3 ship on it. Both facts are from fetched primary pages; the apparent discrepancy is reported as-is.
- **WASI 0.2.0 release date.** Not fetched (the releases page lists only recent releases); only the existence of WASI 0.2.0 as the first Component-Model-based release is verified from the component-model repo page.
- **QuickJS 2023 "ES2020" vs 2026 "ES2025".** The Shopify 2023 article says QuickJS is "fully ES2020 compliant"; bellard.org/quickjs currently says ES2025. Both are reported with their dates.
- **Javy's current event-loop behaviour.** The "event loop is disabled" statement is from the 2023 Shopify article; no 2026 Javy page fetched restates it.
- **Boa 0.21.0 release date.** The README references `boa_engine = "0.21.0"`, but the Releases section was empty in the fetch and no release date was verified; activity is verified only by commits to 2026-12-17.
- **npm publish dates.** The npm registry `latest` documents expose version numbers but not explicit publish dates; dates in this document come from GitHub or from the `_npmOperationalInternal.tmp` timestamp only where stated, and none of the "latest release" claims rely on npm timestamps.
- **TranspileJS (SLE 2025, DOI 10.1145/3732771.3742714).** Found only via search results; the ACM page returned HTTP 403 and no public tool repository was verified. Not included in the landscape table.
- **Browser support versions** for Wasm GC/exception handling/tail calls were not verified from browser vendors; only JS²'s own README claim (Chrome 119+, Firefox 120+, Node 22+ for its `gc` target) is reported.
- **Third-party Test262 pass rates** for Boa, QuickJS, Porffor, etc. (test262.fyi) could not be read because the page's data did not render in the fetched content.
- **Walt maintenance status.** No archive flag is shown; dormancy is inferred from the commit feed (last commit 2023-01-02; substantive work ended 2019).