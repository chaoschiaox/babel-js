# JavaScript → C/C++ and Native-Code Converters: Landscape and Analysis

*Research current as of 2026-12-20 (UTC). All release dates, commit dates, star counts and licence values were read from the pages cited in §5 on that date. Where a claim comes from the project itself it is attributed as a project claim; where it is my inference it is labelled **[inference]**.*

**Scope.** Implementations that take JavaScript (or TypeScript, which is a typed superset of JavaScript) as input and produce C, C++ or native code; and the embeddable JavaScript engines written in C/C++ that C/C++ hosts use to run JavaScript. JavaScript-to-WebAssembly-only compilers are covered in the sibling file `js-to-wasm.md`; they appear here only where the pipeline goes through C (Porffor) or as context.

---

## 1. Summary

**What was found.** This review covers **41 entries**:

- **20 JavaScript/TypeScript → C, C++ or native-code compiler/transpiler tools.** One of them, QuickJS's `qjsc`, ships with the QuickJS engine and emits C containing compiled bytecode rather than translated code.
- **17 embeddable JavaScript engines written in C or C++** — the practical way most C/C++ programs run JavaScript.
- **4 bindings/wrappers** that expose a C/C++ engine to another host language or show how to embed one (brief mention only, as requested).

**Which approaches dominate.**

1. **Typed-subset AOT compilers.** The most active 2026 projects take TypeScript/JavaScript and use static types to generate native code: `scriptc` (Vercel Labs), `Perry`, `TypeScriptCompiler` (`tslang`), `TypeScript2Cxx`, `geatsc`, plus the older `ts2c` and `NectarJS/Nerd`. Most compile a *subset*: code whose types are statically known, or that fits a documented feature list; unsupported constructs are rejected at build time, sometimes with a boxed/"dynamic" fallback tier.
2. **Full-language AOT compilers that emit C (or LLVM IR) and link a runtime.** `Static Hermes` (Meta) compiles the full JavaScript language through C to native code or Wasm with clang/LLVM, but keeps an embedded interpreter for `eval`/`new Function` and labels native compilation experimental. `Porffor` compiles JavaScript through an IR to C and then with the host C compiler (or Zig for musl/cross builds); it is alpha. `oseo` compiles every function ahead of time to native code using type annotations as guarded hints.
3. **Readable source-to-source transpilers to C/C++.** These trade ECMAScript fidelity for readable, dependency-light output: `ts2c` (ES3 subset → C89, integer-only numbers), `JS-CMP` (JS → C++), `jspp` (JS/TS → C++23, NaN-boxing, C++20 coroutines), `jsxx` (JS → C++ with a `std::variant` value type; archived by its author), and `NectarJS/Nerd` (ES3 subset → C++ templates + runtime → GCC/Clang). These cover the smallest part of the language.
4. **Embedding an engine.** This is the dominant and only production-grade approach for running arbitrary JavaScript inside a C/C++ host. V8 (C++ API), SpiderMonkey (C++ JSAPI), JavaScriptCore (C API), Hermes (C++ JSI API), QuickJS/QuickJS-NG (C API), Duktape, JerryScript, MuJS, Moddable XS, Espruino, mJS, Elk, V7 and tiny-js all belong here.
5. **Bytecode serialized into C.** QuickJS and QuickJS-NG's `qjsc` compile JavaScript to QuickJS bytecode and write it into a C file (with an optional `main()`), which the system C compiler turns into a native executable. This is not JavaScript-to-C translation, but it is the most widely deployed "JavaScript → C → native binary" pipeline that exists today.

**Is JavaScript → C/C++ a solved problem? No.** The honest state of the art:

- **General, semantics-preserving JavaScript → readable C/C++ does not exist.** Every project that emits *human-readable* C or C++ covers a subset. `ts2c` says it supports "about 70% of ES3" (statements/expressions 95%, built-in objects 17%) and its numbers are 16-bit integers. `Nerd`'s README claims "more than 80% of ES3". `jsxx`'s author says it is "in no way compliant to any ECMAScript standard" and calls the approach "a dead end". `JS-CMP` and `jspp` publish no feature matrix at all (`jspp` publishes a partial roadmap).
- **Full-language AOT JavaScript compilation exists only as compiler-engineering projects that ship a runtime.** Static Hermes compiles "the full JavaScript language to native code" via generated C and clang/LLVM, but the native-compilation feature is "still considered experimental", `eval` is handled by an embedded interpreter, and the C output is compiler IR that depends on Hermes's runtime libraries — not standalone source a human would read. Porffor calls itself "alpha" and documents real gaps (no runtime code generation, `Error.stack` has no frames, infinite recursion crashes, partial `Proxy`/async). `scriptc` is explicitly "experimental" and compiles a subset.
- **What fraction of real-world JavaScript can these handle?** No independent measurement exists. The only numbers are project claims: Porffor's site says it compiles "76.8% of 1,295 popular npm packages" with output matching Node and passes "96.8% of Effect's test suite" (alpha project claim); `ts2c`'s and `Nerd`'s percentages are shares of the ES3 *language surface*, not of real programs. Real-world JavaScript depends on Node.js APIs, npm packages, dynamic `require`, `eval`, `Proxy`, dynamic property access and host objects — none of the source-to-source converters handle those, and the typed-subset compilers succeed only on the portion of a program whose types are statically known (scriptc ships a `coverage` command precisely because that fraction varies per program).
- **Where the state of the art is strong:** (a) embedding a mature engine from C/C++ (V8, JavaScriptCore, SpiderMonkey, QuickJS, Duktape and friends); (b) compiling *typed* TypeScript/JavaScript subsets to native code with LLVM (Static Hermes native mode, scriptc, Perry, tslang); (c) compiling small ES3/ES5-style scripts to compact C for microcontrollers (ts2c, Nerd, Porffor, qjsc bytecode).

---

## 2. Landscape table

Dates: "release" is the newest release/tag I could verify; "commit" is the newest commit date I could verify from the repository's commit feed. Where a project shows no GitHub Releases, that is stated. Rows are grouped by approach.

### 2.1 JavaScript/TypeScript → C, C++ or native code

| Name | Approach | Input | Output | Licence | Status (verified 2026-12-20) | URL |
|---|---|---|---|---|---|---|
| Static Hermes (`shermes`) | AOT compiler, JS → **C** → native/Wasm via clang/LLVM | Full JavaScript (ES2015+ language features; partial Flow/TS typing) | Generated C, object files, native executables, Wasm | MIT | Active. Newest tag `hermes-v260318099.0.9` (2026-11-25); legacy GitHub "Latest release" v0.13.0 (2024-08-16); default branch `static_h` | https://github.com/facebook/hermes |
| Porffor | AOT compiler, JS → IR → **C** → native (clang/cc/tcc; Zig for musl/cross) or Wasm | JavaScript (ES2015–ES2027 per docs), TypeScript | C source (`porf c`), native executables, Wasm | MIT | Active, self-described alpha. Rolling releases per push after CI; latest commit 2026-12-15; 5.5k stars | https://github.com/CanadaHonk/porffor |
| scriptc (Vercel Labs) | AOT compiler, TS/JS → typed IR → LLVM IR → native/Wasm; runtime packs with precompiled C runtime | Subset of JavaScript, TypeScript, Node.js APIs | Native executables, static archives, wasm32-wasi; IR/LLVM/asm/obj artifacts | Apache-2.0 | Active, experimental. Releases v0.6.0 (2026-12-15), `green-main` (2026-12-18), `green-canary` (2026-12-20); commit 2026-12-18; 6.9k stars | https://github.com/vercel-labs/scriptc |
| Perry (PerryTS) | AOT compiler, TS/JS → LLVM → native | TypeScript and plain JavaScript, ES modules, npm packages | Native executables; `--target web` Wasm page | MIT | Active. No GitHub Releases listed; latest commit 2026-12-20; 5.3k stars; 19,871 commits | https://github.com/PerryTS/perry |
| oseo | AOT engine, JS/TS → native code (no interpreter/JIT/deoptimization) | JS/TS "ECMAScript 2026 with Annex B" language profile | Native executables (Linux/AMD64, macOS/AArch64) | GPL-3.0-or-later (compiler), MIT (runtime) | Active, early. No releases listed; latest commit 2026-12-18; 33 stars | https://github.com/dahlia/oseo |
| TypeScriptCompiler (`tslang`) | AOT + JIT compiler, TS → LLVM/MLIR → native/Wasm | TypeScript (with C/C++ interop) | Native executables, shared libraries, Wasm | MIT | Active. No release dates shown; latest commit 2026-12-20; 784 stars | https://github.com/ASDAlexander77/TypeScriptCompiler |
| ts2c | Transpiler, JS/TS → readable **C89** | JavaScript/TypeScript; "about 70% of ES3" per README | C89 source | ISC | Active-ish, work in progress. No GitHub Releases; npm `ts2c` 3.0.0; latest commit 2026-12-10; ~1.4k stars | https://github.com/andrei-markeev/ts2c |
| JS-CMP | Transpiler, JS → **C++** → native binary | JavaScript (own lexer submodule claims ES5 syntax; no feature matrix published) | C++ source, native binary | GPL-3.0 | Low activity. No releases listed; latest commit 2026-02-02; 27 stars; Linux/macOS only | https://github.com/JS-CMP/JS-CMP |
| jspp | Transpiler, JS/TS → **C++23** (NaN-boxing, C++20 coroutines, static runtime `libjspp.a`) | JavaScript and TypeScript (feature list and unchecked roadmap items in README) | C++23 source, native binary | MIT | Experimental, low activity. No releases listed; latest commit 2026-03-21; 2 stars | https://github.com/ugo-studio/jspp |
| jsxx | Transpiler, JS → **C++** (swc parser → single AST pass) → clang++ | Small JavaScript subset (author: "minuscule") | C++ source, native binary, Wasm via WASI-SDK | Apache-2.0 | **Archived 2026-12-18**; last commit 2022-10-03; 189 stars | https://github.com/surma/jsxx |
| NectarJS / Nerd (NerdLang) | Transpiler/AOT, JS subset → **C++** templates + `nerdcore` runtime → GCC/Clang | "More than 80% of ES3" per README; NerdLang subset | Native binaries (Windows, Linux, FreeBSD, iOS, Android, Arduino, STM32, wasm targets) | MIT (Nerd); the earlier `InDIOS/nectarjs` fork is GPL-3.0 | Dormant since 2022: latest commit 2022-12-30 despite README "in active development"; 3.6k stars | https://github.com/NerdLang/nerd |
| TypeScript2Cxx | Transpiler, TS → readable **C++20** with header-only `cpplib` runtime | TypeScript | `.h`/`.cpp` pairs per module | MIT (per README; no LICENSE file found at repo root) | Active. Latest commit 2026-09-15; 713 stars | https://github.com/ASDAlexander77/TypeScript2Cxx |
| geatsc (geastack/compiler) | AOT transpiler, TS → **C++** via typed IR | Statically typed TypeScript; optional `--dynamic-fallback` | C++ source (no JS engine/interpreter in output) | Apache-2.0 (compiler/runtime); GPL-3.0-only embedded targets; commercial for Xbox/closed firmware | Active. No releases; latest commit 2026-12-20; 64 stars | https://github.com/geastack/compiler |
| tscc | Transpiler, TS subset → **C** | Tiny TypeScript subset (functions, types, arrays "sort of", if/else/while, classes with methods) | C source | Not verified (no LICENSE file found) | Dormant; last commit 2019-05-21 | https://github.com/sebbekarlsson/tscc |
| tplusplus | Toy transpiler, TS-like → **C++** | 7 AST node kinds (literals, identifiers, functions, binary expressions, return) | C++ source | Not stated | Dormant/small; last commit 2025-04-04; 2 stars; 12 commits | https://github.com/RickaPrincy/tplusplus |
| ts-llvm | AOT compiler, TS → LLVM IR | TypeScript | LLVM IR | MIT (per GitHub API search result) | Abandoned; last commit 2019-08-05 | https://github.com/emillaine/ts-llvm |
| QuickJS `qjsc` | Compiler, JS → bytecode serialized in **C source** → system C compiler | JavaScript (ES2025 per QuickJS), scripts or modules | C file containing bytecode (optionally with `main()`) | MIT | Ships with QuickJS release 2026-06-04 and QuickJS-NG v0.18.0 (2026-11-01) | https://bellard.org/quickjs/quickjs.html |
| fabiosantoscode/js2cpp | Toy transpiler, JS → **C++14** (escodegen + tern) | Tiny JS subset | C++ source | WTFPL (per README) | Dormant; last commit 2019-01-06; 113 stars | https://github.com/fabiosantoscode/js2cpp |
| raphamorim/js2c | Transpiler, JS → ANSI **C** | "[WIP]" | C source | None stated | Dormant; last push 2017-01-11; 14 stars | https://github.com/raphamorim/js2c |
| ammer/js2c | Transpiler, JS → **C** | Not documented | C source | None stated | Dormant; last push 2016-04-18; 5 stars | https://github.com/ammer/js2c |

### 2.2 Embeddable JavaScript engines written in C/C++

| Name | Approach | Input | Output | Licence | Status (verified 2026-12-20) | URL |
|---|---|---|---|---|---|---|
| V8 | Embedded engine (C++ API, JIT tiers) | JavaScript, WebAssembly | Executes JS in-process | BSD-style | Active. Chrome 159 stable (2026-12-17); `main` at 16.2.0 candidate (2026-12-20) | https://v8.dev/docs/embed |
| SpiderMonkey | Embedded engine (C++ JSAPI; Rust use too) | JavaScript, WebAssembly | Executes JS in-process | MPL 2.0 | Active. Ships in Firefox 162.0.1 (released 2026-12-08) | https://spidermonkey.dev/ |
| JavaScriptCore | Embedded engine (C API in WebKit) | JavaScript | Executes JS in-process | LGPL (`Source/JavaScriptCore/COPYING.LIB`) | Active. WebKit `main` commit 2026-12-20 | https://github.com/WebKit/WebKit |
| Hermes | Embedded engine (C++ JSI API; AOT bytecode, optional baseline JIT, `shermes` native) | JavaScript | Bytecode/native execution in-process | MIT | Active. Newest tag 2026-11-25; default branch `static_h` | https://github.com/facebook/hermes |
| ChakraCore | Embedded engine (C API, JSRT) | JavaScript | Executes JS in-process | MIT | Community-run. Latest release v1.11.24 (2020-12-09); latest commit 2026-02-19; 13,091 commits | https://github.com/chakra-core/ChakraCore |
| QuickJS | Embedded engine (C API, interpreter) | ES2025 JavaScript (modules, async generators, Annex B) | Executes JS in-process; `qjsc` emits C bytecode | MIT | Active. Release `quickjs-2026-06-04` (page); GitHub mirror commit 2026-12-16 | https://bellard.org/quickjs/ |
| QuickJS-NG | Embedded engine (C API, fork of QuickJS) | "Latest ECMAScript specification" per README | Executes JS in-process; `qjs`/`qjsc` | MIT | Active. v0.18.0 (2026-11-01); commit 2026-12-18; 4.3k stars | https://github.com/quickjs-ng/quickjs |
| Duktape | Embedded engine (C API, stack-based) | ES5.1 + partial ES2015/ES2016 | Executes JS in-process; bytecode dump/load | MIT | Stable, slow cadence. Release v2.7.0 (2022-02-18); commit 2026-09-04 | https://duktape.org/ |
| JerryScript | Embedded engine (C99, C API) | Full ES5.1; "ECMAScript 2025 standard compliance is 70%" per README | Executes JS in-process; snapshot (bytecode) support | Apache-2.0 | Low activity. Release v3.0.0 (2024-12-18); last commit 2025-10-08; 7.4k stars | https://github.com/jerryscript-project/jerryscript |
| MuJS | Embedded engine (C API, ES5 bytecode interpreter) | ES5 ("MuJS implements ES5") | Executes JS in-process | ISC | Active. Codeberg tag 1.3.11 (2026-10-19); commit 2026-11-23; repo migrated from GitHub to Codeberg | https://codeberg.org/ccxvii/mujs |
| mJS (Cesanta) | Embedded engine (C, bytecode VM, strict ES6 subset) | Strict-mode ES6 subset (no closures, no stdlib) | Executes JS in-process | GPLv2 or commercial | Active. Latest commit 2026-11-30; 613 commits | https://github.com/cesanta/mjs |
| Elk (Cesanta) | Embedded engine (C, direct interpreter, no malloc) | Small ES6 subset | Executes JS in-process | AGPLv3 or commercial | Low activity. Latest commit 2026-03-18; 1.9k stars | https://github.com/cesanta/elk |
| V7 (Cesanta) | Embedded engine (C, ES5.1) | ES5.1 | Executes JS in-process | GPLv2 or commercial | Deprecated in favour of mJS; last commit 2020-11-30; ~1.4k stars | https://github.com/cesanta/v7 |
| Espruino | Embedded interpreter (C, MPLv2) for microcontrollers | ES5 "with parts of the ES6 spec" (Feature List) | Executes JS in-process (REPL + interpreter) | MPLv2 | Active. Latest release `RELEASE_2V29` (2026-02-24) | https://github.com/espruino/Espruino |
| Moddable XS | Embedded engine (C API, compiler + linker + test262 shell) | "2026 JavaScript language standard", "better than 99% conformance" per README | Executes JS in-process; XS bytecode | SDK: combination of GPL 3.0, LGPL 3.0, Apache 2.0, CC-BY 4.0; commercial option | Active. Moddable SDK 10.5.0 (2026-12-10) | https://github.com/Moddable-OpenSource/moddable |
| LibJS (SerenityOS / Ladybird) | Embedded engine (C++ library inside browser projects) | JavaScript (no edition claim verified) | Executes JS in-process | BSD-2-Clause (SerenityOS LICENSE) | Active. SerenityOS `main` commit 2026-12-19; Ladybird carries `Libraries/LibJS` | https://github.com/SerenityOS/serenity/tree/master/Userland/Libraries/LibJS |
| tiny-js | Embedded interpreter (C++, recursive-descent, executes from source) | Simple JS-like scripting (no ECMAScript compliance guarantee) | Executes JS in-process | MIT | Maintained occasionally. Latest commit 2026-02-24; 585 stars | https://github.com/gfwilliams/tiny-js |

### 2.3 Bindings and wrappers (brief mention only)

| Name | Approach | Input | Output | Licence | Status (verified 2026-12-20) | URL |
|---|---|---|---|---|---|---|
| rusty_v8 | Binding: Rust ↔ V8 (used by Deno; prebuilt static libs) | Rust calls into V8 | Rust crate | MIT | Active. Latest commit 2026-12-08; 4.1k stars | https://github.com/denoland/rusty_v8 |
| rquickjs | Binding: Rust ↔ QuickJS-NG | Rust calls into QuickJS-NG | Rust crate | MIT | Active. Latest commit 2026-12-14; ~1.1k stars | https://github.com/DelSkayn/rquickjs |
| PythonMonkey | Binding: Python ↔ SpiderMonkey | Python embeds SpiderMonkey | Python package | Not identified on the page fetched | Active. Latest commit 2026-12-08; 976 stars; MVP September 2024 | https://github.com/Distributive-Network/PythonMonkey |
| jescx | Embedding recipe: bundle JS with esbuild, embed in a C/C++ binary via QuickJS + `ld -r -b binary` | Node-style JS libraries | JS object linked into a C/C++ binary | MIT | Demo; last commit 2022-11-29; 16 stars; Linux only | https://github.com/ijustlovemath/jescx |

---

## 3. Per-implementation detail

The first eight subsections (3.1–3.8) are the deepest. The remaining converter subsections (3.9–3.16) and the engine subsections (3.17–3.29) each cover the same categories more compactly. Every "latest release"/"latest commit" date was verified from the source named in the "Status and licence" or "Sources" line.

### 3.1 Static Hermes (`shermes`) — Meta

**What it is and who maintains it.** Static Hermes is Meta's ahead-of-time JavaScript compiler and the current development line of the Hermes engine used by React Native. The repository is `facebook/hermes`; its default branch is now `static_h`. The `static_h` README says Static Hermes "was originally a codename for adding static typing and optional native compilation" and stresses "It is not a separate engine; it is Hermes." The branch became the primary development line, adding a JIT and modern ECMAScript features; "React Native calls this line Hermes V1, as opposed to legacy `main`". The Hermes engineering blog post cited below is by Tzvetan Mikov (`tmikov`).

**How it works (pipeline).**
- Front end: Hermes's own JavaScript parser and compiler (not a third-party parser). The compiler builds Hermes IR (an SSA-based IR; `doc/IR.md`, `doc/Optimizer.md` exist in the repo) and performs type inference. Flow type syntax is accepted with `-typed`; TypeScript type syntax is "partially supported" and converted to Flow by an AST pass with `-parse-ts` ("an Amazon-contributed AST pass", per the README).
- Code generation for native: `shermes` lowers the program to **C** (`-emit-c`), which is then compiled by clang/LLVM (or Emscripten for Wasm). The Hermes blog post shows the output "Using shermes to compile demo.js... to demo.c / Using emcc to compile demo.c to demo.o". Devon Govett's December 2025 walkthrough notes: "To inspect generated C: replace the `-c` compiler flag with `-emit-c`" and uses `shermes -O -c -exported-unit=less dist/less.js` to produce a native object file for linking into a larger program.
- The generated code links against Hermes runtime libraries: "The C output uses some helper functions provided by Hermes, which are statically linked inside the binary" (Govett).
- Runtime modes: source execution with lazy function-by-function compilation; memory-mapped precompiled bytecode (`hermes -emit-binary`); an optional "deliberately simple baseline JIT for hot functions"; and native code via `shermes`, "which can compile with no interpreter involved".
- Dynamic code: "`eval()` and `new Function()` work for small snippets, but `eval` only sees globals; access to enclosing locals is deliberately omitted" (README); the Wasm blog post describes an "Embedded Interpreter" for "Dynamic features like `eval()` and `new Function()` ... activated only when required".

**Coverage.** `doc/Features.md` states Hermes "aims to support the latest ECMAScript specification" and lists:
- Full ES2015 language features: `let`/`const` (TDZ checks and per-iteration bindings off by default, see deviations), arrow functions, classes (`class`, `extends`, `static`, `super`, `constructor`), enhanced object literals, template literals, destructuring, default/rest/spread, iterators and generators, symbols.
- Post-ES2015: `async`/`await` (ES2017), object rest/spread (ES2018), RegExp named capture groups, optional chaining and nullish coalescing (ES2020), `BigInt` (ES2020), class fields, private fields/methods/accessors, static blocks and private brand checks (ES2022), RegExp `/d` (ES2022) and `/v` (ES2024) flags, logical assignment (ES2021), `for await...of` and `Symbol.asyncIterator` (ES2018). Async generators (ES2018) are behind the `-Xasync-generators` compiler flag and "off by default; without it the compiler reports 'async generators are unsupported'".
- Built-ins: `Promise`, `Set`, `Map`, `WeakSet`, `WeakMap`, TypedArrays, `Reflect`, `Proxy`, `WeakRef`/`FinalizationRegistry`, `Object.hasOwn`, `Array.prototype.at`/`findLast`/`toSorted`/`toReversed`/`with`/`toSpliced`, `String.prototype.isWellFormed`/`toWellFormed`, Iterator Helpers (ES2025), `Object.groupBy`/`Map.groupBy`, `Set` methods (ES2025), `RegExp.escape`, `Math.sumPrecise`, `Error.isError`, `Float16Array`, `TextEncoder`/`TextDecoder`, and more. The doc warns "Support for the latest standard library features may lag behind language feature support."
- Deliberate deviations (`doc/SpecIncompat.md` and `doc/Features.md`): in loose mode, the mapped `arguments` object does not alias parameters; assigning to `arguments` is prohibited; `var arguments` shadows instead of aliasing; some block-level function-hoisting corner cases differ from spec; `Function.prototype.toString()` normally returns a synthesized declaration containing `[bytecode]` (opt out with `'show source'`); `Promise` is an internally bundled JavaScript polyfill with documented deviations (`Symbol.species` is not dispatched; `Promise.all` has a non-spec single-microtask fast path by default; `await` microtask timing differs in tick-counting tests); `String.prototype.localeCompare` ignores locale arguments and uses DUCET root collation; `Symbol.species` is not supported engine-wide.
- Typed language (`doc/TypedLanguage.md`): "The typed language implementation is in progress and considered unstable." Flow syntax via `-typed`; TS via `-parse-ts`. Types include `void`, `null`, `boolean`, `string`, `number`, `bigint`, `c_ptr` (raw C pointer), `any`/`mixed`, literal types, unions, generic `Array<T>` (bounds-checked, no holes, incompatible with untyped arrays), tuples, and "exact" object types frozen to untyped code. The README adds that static typing is "under active development and not ready for use" and that annotations "are not trusted at runtime": typed Hermes inserts runtime checks (array bounds checks, checked casts when `any`/untyped values flow into typed positions).

**Semantics handling.**
- *Numbers*: standard ECMAScript `number` (double) plus `BigInt`; the typed language adds `number`/`bigint` primitive types. Type inference allows the compiler to emit unboxed `f64` operations (the Wasm blog post shows a `for` loop compiled to `f64.add`/`f64.lt`).
- *Strings*: not examined in detail; the repo has `doc/Strings.md` (not read for this review).
- *Objects and prototypes*: standard JS objects and prototype manipulation; the Wasm blog post says closures, TDZ behaviour and prototype manipulation are "faithfully supported by Static Hermes when compiled to Wasm". Typed objects are exact and frozen to untyped code.
- *Closures*: supported (explicit captures in typed IR).
- *Garbage collection*: Hermes is a garbage-collected engine; the repo contains `doc/GC*`-related documents (`doc/GenGC.md`, `doc/Hades.md`, `doc/GCSafeCoding.md` are listed in `doc/`). I did not read those documents, so I do not describe the collector's algorithm here.
- *Exceptions*: JavaScript exceptions are supported; I did not verify cross-language C++ exception behaviour.
- *Async/event loop*: Promises via the bundled polyfill; `async`/`await`; `for await...of`; microtask queue; JSI exposes `drainMicrotasks`.
- *`this`*: standard ECMAScript semantics; no special-handling notes were found in the documents read.

**Build and usage.** Requirements (README): C++17 compiler, CMake, Ninja, Python; "Clang is strongly recommended; gcc is supported but produces noticeably worse code." Build commands from the README (shortened):

```sh
cmake -S hermes -B build -G Ninja -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_C_COMPILER=clang -DCMAKE_CXX_COMPILER=clang++
cmake --build build --target hermes shermes
```

Usage examples from the README:

```sh
build/bin/hermes hello.js
build/bin/hermes -emit-binary -out hello.hbc hello.js
build/bin/hermes hello.hbc
build/bin/shermes -O -o hello hello.js
./hello
```

Calling a compiled JS function from C, per Devon Govett's walkthrough: compile a self-contained bundle with `shermes -O -c -exported-unit=less dist/less.js`, include the Hermes headers, call `_sh_init`, `_sh_get_hermes_runtime`, `_sh_initialize_units`, retrieve the exported unit `sh_export_less`, and link with `hermes_console_a`, `hermesvm_a`, `jsi`, `c++`, `boost_context` (plus `Foundation` on macOS).

**Limitations and known issues.**
- Native compilation is experimental. The December 2024 Hermes blog says: "the Static Hermes interpreter has already been shipped in production, the native compilation functionality is still considered experimental (but is not expected to have major bugs)." The README says static typing is "under active development and not ready for use."
- `eval` only sees globals (no access to enclosing locals); `eval`/`new Function` rely on the embedded interpreter.
- The example in Govett's walkthrough needed a single self-contained bundle: "Hermes doesn't support Node modules" and "cannot depend on any built-in Node modules like `fs` or `path`". He also tried the React Compiler and "ran into a few problems".
- The deviations listed above (arguments object in loose mode, `Function.prototype.toString`, Promise microtask timing, `Symbol.species`, localeCompare).
- The GitHub "Releases" page's newest *legacy* entry is v0.13.0 "for RN0.75.x" (2024-08-16); current builds are tagged `hermes-v<version>` (e.g. `hermes-v260318099.0.9`, 2026-11-25) and the README describes a "date-plus-bytecode-version scheme such as `260318099.0.0`".

**Status and licence.** MIT (README and repo page). Repository 11.5k stars, 920 forks (repo page, 2026-12-20). Newest tag `hermes-v260318099.0.9` dated 2026-11-25 on the tags page; the REPL-friendly commits are active. The repo has 10,051 commits.

**Sources.** https://github.com/facebook/hermes/tree/static_h · https://github.com/facebook/hermes · https://github.com/facebook/hermes/tags · https://github.com/facebook/hermes/releases · https://github.com/facebook/hermes/releases/tag/v0.13.0 · https://raw.githubusercontent.com/facebook/hermes/static_h/doc/Features.md · https://raw.githubusercontent.com/facebook/hermes/static_h/doc/SpecIncompat.md · https://raw.githubusercontent.com/facebook/hermes/static_h/doc/TypedLanguage.md · https://raw.githubusercontent.com/facebook/hermes/static_h/doc/blog/2024-12-23-compiling-javascript-to-wasm.md · https://devongovett.me/blog/static-hermes.html

---

### 3.2 Porffor

**What it is and who maintains it.** Porffor is "An ahead-of-time JavaScript compiler" by GitHub user **CanadaHonk** (Oliver Medhurst) and contributors. The README describes it as "a 100% AOT compiled JS engine/runtime. There is nothing interpreted or compiled just-in-time." The porffor.dev site labels the project "alpha" and says it "is improving every commit". 5.5k stars, 149 forks, 3,638 commits.

**How it works (pipeline).**
- The compiler is written in JavaScript: the `compiler/` directory contains `parse.js`, `semantic.js`, `ir.js`, `codegen.js`, `types.js`, `typescript.js`, `builtins.js`, `render.js`, `precompile.js`, `index.js` and folders `builtins`, `gen`, `intl`, `parser`, `uwebsockets` (plus a `selfhost` directory at the repo root).
- README: "Porffor compiles JS to C (with an IR inbetween). We chose this approach because: it can be used essentially everywhere; is relatively easy to emit and compile; it avoids directly depending on a backend like LLVM or Cranelift; is easily modifiable post-compile for diverse environments."
- The generated C is compiled by the host C compiler. The docs say native builds use "the C compiler from `--compiler`/`CC`, defaulting to 'clang if installed, else `cc`'"; `--musl` builds a static x86-64 Linux binary with `zig cc -target x86_64-linux-musl`; cross-compilation is a manual two-step: emit C with `porf c`, then compile with Zig for each target (`zig cc -target ...`). The compiler source (`compiler/index.js`) also contains handling for `tcc` (TinyCC) as a chosen compiler ("tcc objects can't join" C++ libraries), and picks `clang`/`clang++` when available, else `cc`/`c++`.
- The docs mention a REPL mode, parse-only checking (`-c`), TypeScript input (`-t`, "not type checked"), modules, `-r`/`--import` preload, and `--safe`.

**Coverage (project documentation).** The docs at porffor.dev/docs state the project is alpha and that "Nearly all of ES2015 through ES2027 works", with per-feature Test262 percentages on the page. It lists `Temporal`, `Intl`, iterator helpers, class fields, decorators and top-level await as working, and the following as partial or missing:
- Partial: `Proxy` and `Reflect`, async functions, `SharedArrayBuffer`/`Atomics`, tagged templates, `import.meta`, subclassing built-ins, `Function.prototype.toString`, Annex B features.
- Behaviour gaps: `String.prototype.normalize` returns the input unchanged; locale-aware case mapping is limited; `eval`, `new Function` and `node:vm` "only handle code strings known at build time" ("No runtime code generation").
- Node core modules: "28/50 work, 10 are partial, and 12 are missing" (missing include `node:http2`, `node:cluster`, `node:sqlite`, `node:repl`, `node:domain`, `node:wasi`, `node:sea`, `node:inspector`, `node:trace_events`, `node:test/reporters`; partial include `fs`, `events`, `buffer`, `util`, `url`, `console`, `process`, `module`, `http`, `tls`, `dns`, `crypto`, `zlib`, `worker_threads`, `vm`, `v8`, `perf_hooks`).
- Web APIs: "18/22 work; missing are `URLPattern`, `WebSocket`, `BroadcastChannel`, and `WebAssembly`"; streams lack BYOB readers.
- Documented limitations: "Workers run the program's own file" (`new Worker(__filename)` works; other files and eval code do not); "No stack frames: `Error.stack` contains only the message"; "Infinite recursion crashes: it exits instead of throwing a `RangeError`"; "No function source: `Function.prototype.toString` produces `[native code]`"; "Limited locale data".
- The site claims (project claims, not independently verified): "76.8% of 1,295 popular npm packages" compile with output matching Node, and "96.8% of Effect's test suite" passes; a React SSR demo produces a 2.6 MB binary versus much larger Node/Deno/Bun figures.

**Semantics handling.**
- *Numbers*: JavaScript numbers (doubles) are implemented by the runtime; the docs do not describe the representation in the pages read.
- *Strings*: not described in the docs pages read.
- *Objects/prototypes/closures*: the docs state subclassing built-ins is partial and `Proxy`/`Reflect` are partial; the rest is not documented in the pages read.
- *Garbage collection*: "Memory management and garbage collection are not discussed anywhere in the supplied documentation" (docs pages read).
- *Exceptions*: JavaScript exceptions are supported (the docs describe build-time-known `eval` limits, not exception handling); the docs mention that infinite recursion crashes rather than throwing `RangeError`.
- *Async/event loop*: async functions are listed as partial; Promises and timers exist; Workers are limited to the program's own file.
- *`this`*: not documented in the pages read.

**Build and usage.** Install script from the README: `curl -fsSL https://porffor.dev/install.sh | sh`. The docs say `porf` requires a C compiler: "Xcode Command Line Tools on macOS, `build-essential` on Debian/Ubuntu". README example:

```
$ porf hello.js
hello world!
$ porf hello.js -o hello
[1.1s] compiled hello.js -> hello (84.0KB)
$ ./hello
hello world!
```

The docs add `porf c app.js -o app.c` to emit C source, `-O0`–`-O3` (native default `-O3`), `-s` strip, `-d` debug, `--march=native`, `--pgo` (experimental), `--musl`, `--compiler`/`CC`, `--cxx`/`CXX`, `-j N`.

**Limitations and known issues.** The coverage gaps above; no runtime code generation (build-time-known `eval` strings only); no stack frames; infinite recursion aborts the process; single-file workers only; builds are host-specific ("build once per target OS/architecture"); alpha status. Bug reporting guidance: "Any divergence from Node is treated as a Porffor bug."

**Status and licence.** MIT. "Porffor releases use a single increasing release number. Releases are automatically published every git push after CI testing." No discrete release number was visible on the pages fetched; the latest commit in the `main` feed is 2026-12-15 (5.5k stars, 149 forks, 3,638 commits).

**Sources.** https://github.com/CanadaHonk/porffor · https://raw.githubusercontent.com/CanadaHonk/porffor/main/README.md · https://porffor.dev/ · https://porffor.dev/docs · https://github.com/CanadaHonk/porffor/tree/main/compiler · https://raw.githubusercontent.com/CanadaHonk/porffor/main/compiler/index.js

---

### 3.3 scriptc (Vercel Labs)

**What it is and who maintains it.** scriptc is a Vercel Labs experimental "TypeScript-to-Native Compiler": "scriptc compiles TypeScript and JavaScript to native executables and WebAssembly." It is Apache-2.0, has 6.9k stars and 12,087 commits, and is under very active development (commits on 2026-12-18; releases `v0.6.0` on 2026-12-15 and rolling `green-main`/`green-canary` tags on 2026-12-18 and 2026-12-20). The CLI help calls the tool "(experimental)".

**How it works (pipeline, from `scriptc.dev/docs/how-it-works`).**

```
TypeScript / JavaScript
         |
         v
TypeScript parser and type checker
         |
         v
Lowering and typed IR ----> serialized IR (--emit=ir)
         |
         v
LLVM IR -----------------> LLVM source (--emit=llvm)
         |
         v
LLVM helper -------------> assembly / object (--emit=asm|obj)
         |
         v
Runtime pack and linker -> executable
```

- Front end: TypeScript parses and checks the program "against `es2025`, scriptc's ambient declarations, and available project declarations". The compiler "uses the checked types and narrowing information to lower supported operations; unsupported operations produce diagnostics." JavaScript files are handled when TypeScript checks them (a `// @ts-check` comment, or `checkJs` in `tsconfig.json`).
- Typed IR: "A validated, serializable intermediate representation ... Types are concrete: generic functions are specialized, unions use tags, and closures have explicit captures."
- Backend: LLVM IR generated by the compiler, compiled by an "LLVM 22 helper" to assembly/objects on macOS, Linux and Windows hosts, including Wasm (`wasm32-wasi`). The CLI reference lists `--backend <llvm>` and says LLVM "is the only backend and the default" — the "C backend" mentioned in some secondary write-ups could not be found in the current documentation.
- Runtime: "Runtime packs contain the precompiled C runtime and vendored libraries."
- Build-time evaluation: `comptime` calls run during the frontend stage "in a separate evaluator process based on QuickJS" with time and memory limits; results are embedded as constants.
- Memory management: "scriptc frees objects by reference counting and finds unreachable reference cycles with a cycle collector"; classes can be annotated with contracts `Acyclic`, `ProgramLifetime` and `SingleOwner` that remove the collector header/refcounts where proved.

**Coverage.** The docs say scriptc "supports a subset of JavaScript, TypeScript, and Node.js APIs" and direct readers to `scriptc coverage <file>` to measure "how much compiles statically, and why not". The limitations page is detailed and area-by-area; notable points:
- Unsupported code is "reported at build time with a diagnostic and, where available, a rewrite hint".
- "Checked values": when a value's type is only known at runtime (`unknown`, `any`, the result of `JSON.parse`, values passed through untyped JavaScript) scriptc "stores it together with its runtime type and checks it when the program converts it back to a specific type".
- There is a "dynamic tier" for functions that operate on values typed only at runtime; `--fail-on=dynamic` makes any dynamic-tier demotion fail the build, and "Library mode is always static-only".
- The compatibility reference lists Node.js API support API-by-API; npm packages "your program imports compile along with it" (README), with partial npm support.
- The README holds no explicit list of missing language features; the docs say "the compiler's diagnostics are the authority for a specific program".

**Semantics handling.**
- *Numbers, strings, objects*: the docs pages read do not summarise value representations; the compiler lowers from TypeScript's checked types into concrete IR types (specialised generics, tagged unions, explicit closure captures), and runtime-typed values carry a runtime tag ("checked values").
- *Closures*: "closures have explicit captures" (typed IR).
- *Garbage collection*: reference counting plus a cycle collector; optional contracts (`Acyclic`, `ProgramLifetime`, `SingleOwner`) to eliminate overhead; regions API (`scriptc region ...`) is documented in the llms.txt text.
- *Exceptions*: not summarised in the pages read; the limitations page covers error-cause behaviour (`Error`, `TypeError`, `RangeError`, `SyntaxError` accept `{ cause }`), which implies JS exceptions are modelled.
- *Async/event loop*: Node APIs including `node:http` are compiled to a native runtime (README example); async semantics are not described in the pages read.
- *`this` / class semantics*: class members, getters/setters, overrides, private mechanics are discussed in the limitations page (e.g. method values, override parameter narrowing) — the compiler models JavaScript class semantics on types.

**Build and usage.** Requires Node.js 24+ and npm (`npm install -g scriptc`); "The compiler runs natively on macOS, Linux, and Windows"; building needs a linker plus the platform SDK or sysroot. From the README/docs:

```sh
scriptc run hello.ts
scriptc build hello.ts -o hello
scriptc coverage hello.ts
```

**Limitations and known issues.** Subset of JS/TS/Node APIs; experimental status; dynamic-typed code falls into a slower "dynamic tier" (or is rejected with `--fail-on=dynamic`); some class members are refused individually; the docs maintain a long list of Node.js behaviour differences.

**Status and licence.** Apache-2.0 (`LICENSE`). Releases: `v0.6.0` (2026-12-15), `green-main` (2026-12-18), `green-canary` (2026-12-20) per the releases feed; latest commit 2026-12-18. 6.9k stars, 237 forks, 12,087 commits (repo page).

**Sources.** https://github.com/vercel-labs/scriptc · https://scriptc.dev/ · https://scriptc.dev/llms.txt (the full docs bundle, including the CLI reference) · https://scriptc.dev/docs/how-it-works.md · https://scriptc.dev/docs/limitations.md · https://raw.githubusercontent.com/vercel-labs/scriptc/main/LICENSE

---

### 3.4 ts2c — Andrei Markeev

**What it is and who maintains it.** ts2c ("Convert Javascript/TypeScript to C") is a JavaScript/TypeScript-to-C transpiler by **Andrei Markeev** (`andrei-markeev`), aimed at very small microcontrollers: the README motivates it with devices whose RAM "ranges literally from 512 bytes to 120KB, and ROM/Flash from 1KB to 4MB", where even JerryScript, Espruino or V7 are too heavy. It is the most-starred pure source-to-source JS→C transpiler found (~1.4k stars, 95 forks; 365 commits). The npm package is `ts2c` version 3.0.0.

**How it works (pipeline).**
- Parsing is done with **Kataw**, an ECMAScript 2022 toolchain/CST parser: `package.json` depends on `@andrei-markeev/kataw` (the author's fork of the `kataw/kataw` parser), and the browser build shims `kataw` from a global. The pipeline is source → Kataw CST/AST → direct C89 code emission.
- The README's stated design goals: "Produces readable C89 code from JS/TS code"; "No excessive code that is not actually needed is ever generated"; "The output is as readable as possible and mostly maps well to the original code."
- The mapping is direct rather than runtime-based: `console.log("Hello world!")` becomes `printf("Hello world!\n");`; an object literal becomes a C `struct` allocated with `malloc` and freed with `free` (the README shows the full generated C for a small object example). There is no garbage collector or runtime library.
- The `tests/` directory has a Makefile-based test suite (`"test": "tsc && cd tests && make -B"` and `"test-no-valgrind": ... VALGRIND=skip` in `package.json`), and there is a `sputniktests/` directory whose Makefile is run by `npm run test-sputnik` (the Sputnik suite is an ES conformance test suite; its target edition was not verified from the files).

**Coverage (from `COVERAGE.md`, based on the ES3 standard).** README summary: "only about **70% of ES3** specification is currently supported: statements and expressions - 95%, built-in objects - 17%." Specifically:
- Statements: block, `var`, empty, `if`/`else`, `do`/`while`, `while`, `for`, `for of`, `for in`, `continue`, `break`, `return`, `switch`, labelled statements, `throw`, `try` ("maximum 10 directly or indirectly nested try-catch blocks"), function definitions — all checked. `with` is unchecked (unsupported).
- Expressions: primary expressions, `this` (partial: "global this not supported"), literals (`null`, booleans, number literal "partial: only 16-bit integers", string literal, regexp literal "partial: backreferences and regexp flags not supported"), arrays, objects, property access, `new`, calls, function expressions, `++`/`--`, `delete`, `void`, `typeof`, unary `+`/`-`, `~`, `!`, arithmetic, shifts, relational (`<`, `>`, `<=`, `>=`, `in` checked; `instanceof` unchecked), equality, bitwise, logical, conditional, assignment/compound assignment, comma — checked except as noted.
- Built-ins: `Array` methods `concat`, `join`, `pop`, `push`, `reverse`, `shift`, `slice` (partial: no bounds checking), `sort` (partial: sort function parameter unsupported), `splice` (partial), `unshift`, `length`, `indexOf`, `lastIndexOf`, `toString` — checked. Some `String` methods (`charAt`, `charCodeAt` partial: "UTF8 symbols of length 3 and 4 bytes aren't supported", `concat`, `indexOf`, `lastIndexOf`, `match`, `search`, `slice`, `substring`, `length`, `toString`, `valueOf`) — checked; `replace`, `split`, `toLowerCase`/`toUpperCase`, `localeCompare` unchecked. `arguments` object checked. `Math`, `Date`, `RegExp` constructor, `Function.prototype` methods (`call`/`apply`), `Object.prototype` methods, `prototype`/prototypal inheritance, `eval` — not supported (README: "Notable NOT supported features include, for example: float and big numbers (all numbers are `int16_t` currently), `prototype`, `eval`, `Date`, `Math`, etc.").
- Closures are not mentioned in `COVERAGE.md`; whether nested functions capture environments is not documented in the files read.

**Semantics handling.**
- *Numbers*: "all numbers are `int16_t` currently"; floats and big numbers unsupported; number literals only 16-bit integers.
- *Strings*: C string constants; `charCodeAt` does not support 3- and 4-byte UTF-8 symbols; `console.log` maps to `printf`.
- *Objects*: object literals map to C `struct`s (fields created per key), heap-allocated with `malloc` in the README example; no prototype chain.
- *Closures*: not listed in `COVERAGE.md` (see above).
- *Memory*: manual — the README example calls `free(obj)`; no GC.
- *Exceptions*: `throw`/`try` supported with a documented nesting limit of 10.
- *Async/event loop*: not applicable/not supported (no ES3 async; not listed).
- *`this`*: partial (global `this` not supported).

**Build and usage.** From the README:

```sh
npm install -g ts2c
ts2c <files to transpile>
```

```js
const ts2c = require("ts2c");
const cCode = ts2c.transpile("console.log('Hello world!')");
```

Browser usage loads `typescript` from unpkg plus `ts2c.bundle.js`; a live demo is at https://andrei-markeev.github.io/ts2c/. Planned targets: ESP32 (work in progress, with a separate `ts2c-target-esp-idf` repo), ESP8266, Atmel AVR, TI MSP430.

**Limitations and known issues.** ES3-only subset (~70% per README), 16-bit integer numbers, no `prototype`, no `eval`, built-ins at 17%, no floats, regexp/regexp-literal partial, `try` nesting limit, IoT memory constraints.

**Status and licence.** ISC (`package.json` and repo page). No GitHub Releases are listed; npm version 3.0.0. Latest commit 2026-12-10 (commit feed); repo page shows ~1.4k stars, 365 commits, 12 open issues. Actively maintained by a single author.

**Sources.** https://github.com/andrei-markeev/ts2c · https://raw.githubusercontent.com/andrei-markeev/ts2c/master/README.md · https://raw.githubusercontent.com/andrei-markeev/ts2c/master/COVERAGE.md · https://raw.githubusercontent.com/andrei-markeev/ts2c/master/package.json · https://github.com/andrei-markeev/kataw

---

### 3.5 jsxx — Surma

**What it is and who maintains it.** jsxx ("a transpiler that compiles JavaScript to C++") was written by **Surma** (`surma`) as an experiment, motivated by a 250 KB Wasm size limit (Shopify Functions): README: "`jsxx` reads JavaScript from stdin and compiles it to C++ and then uses `clang++` to create a binary." It can also compile to WebAssembly via WASI-SDK (`--wasm`) and can print the generated C++ (`--emit-cpp`). It has 189 stars, Apache-2.0, 105 commits — and **is archived** (repo page: "Archived by the owner on Dec 18, 2026"). The last commit to `main` is dated 2022-10-03.

**How it works (pipeline).** Written in Rust (Cargo project with `src/` and `runtime/`). The author's blog post says it parses JavaScript with **swc** and emits C++ in a **single AST pass**, deliberately choosing to "defer all the difficult stuff like type checking and scoping to the C++ compiler". The generated C++ is compiled with `clang++` (native) or WASI-SDK (Wasm).

**Coverage (from the author's blog post).**
- Supported to varying degrees: variables, functions, arrays, objects, methods, getters/setters, `if`/loops, `for-of`, `try`/`catch`, iterators, closures, generators (lowered to C++20 coroutines via a custom `JSGeneratorAdapter`).
- Missing/partial: `Symbol` and `BigInt` "were skipped"; only `+` was reasonably implemented, "subtraction throws and division was not implemented"; no full prototype chain; only a subset of array methods; `.length` had no setter; `finally` was omitted; exceptions were supported only partially because WASI-SDK lacked C++ exception support at the time; `eval` is not discussed.
- The author: the supported subset is "minuscule" and the result is "in no way compliant to any ECMAScript standard."

**Semantics handling.**
- *Values*: every value is a `JSValue` wrapping a `std::variant` of bool, number (`double`), string (`std::string`), function, array (`std::vector<JSValue>`), and object (an ordered vector of key/value pairs). Arrays and objects use `shared_ptr`; primitives are copied.
- *Objects*: property lookup scans a list; object/array methods are stored in per-type property maps looked up by string.
- *Operators*: runtime type checks for each operator and coercion.
- *Closures*: all JavaScript functions become C++ closures taking a `thisArg` and an argument vector.
- *Memory*: no garbage collector — reference counting via `shared_ptr`; the author notes "cyclical data structures will never get freed and just leak memory."
- *Exceptions*: partial (WASI-SDK limitation at the time); `main` calls `prog()` inside a try/catch that prints exceptions.
- *Async/event loop*: not supported/discussed; generators use coroutines.
- *`this`*: passed explicitly as `thisArg` to every function.

**Build and usage (README).**

```sh
cat testprog.js | cargo run      # then ./output
```

Wasm: pass `--wasm`, `--clang-path` pointing at WASI-SDK's `clang++`, compiler flags after `--`, and run with `wasmtime output.wasm`. Requires `clang++`; Wasm output additionally requires WASI-SDK.

**Limitations and known issues.** Everything listed above; the author's conclusions are strong: the approach is "a dead end" because every operator is a chain of type checks, property lookup scans a list, and string-based indirection prevents inlining and dead-code elimination. The 86 KiB Wasm module (about 30 KiB brotli-compressed) met the size goal; "I didn't even benchmark this."

**Status and licence.** Apache-2.0; archived 2026-12-18; last commit 2022-10-03; 189 stars.

**Sources.** https://github.com/surma/jsxx · https://surma.dev/things/compile-js/

---

### 3.6 JS-CMP

**What it is and who maintains it.** JS-CMP is a small open-source project (GitHub organization `JS-CMP`, 27 stars, 653 commits) that "is a transpiler that converts JavaScript code into C++ code, and then compiles the generated C++ code into a binary." The README says it "is written in C++ and uses Boost libraries." The main contributors are not named on the pages fetched. The repository has a `gonogo-review/` folder containing what appears to be an academic review package (BTP report, roadmap, reviewer e-mails), which suggests a student/course project origin **[inference from file names]**.

**How it works (pipeline).**
- The public README does not describe the parser, AST, IR or code-generation strategy. What is verifiable from the repository: `submodules/Lexer` points to `https://github.com/JS-CMP/Lexer.git`, described as a "C++23 tokenizer SDK for ECMAScript 5"; `submodules/SyntaxSmith` points to `SimonBandiera/SyntaxSmith`, a C++ helper library for custom operators/syntax extensions that "was originally created to simplify lexing for JS-CMP"; and the source tree has `src/` (`Builder.cpp`, `Options.cpp`), `includes/` (`class`, `controlFlow`, `customOperators`, `global`, `internals`, `types`, `utils`) and `lib/` (`class`, `global`, `internals`, `types`, `utils`). This is consistent with a hand-written lexer/parser and a C++ AST/code generator with its own runtime classes, but the exact pipeline is **[inference]** — the README does not document it.
- Dependencies declared in the README: `git`, CMake, a C++ compiler, Boost, Doxygen and ICU (`libicu-dev`).
- The generated C++ is compiled into a binary: "`./js_cmp <input-file> && ./<output-file>`".

**Coverage.** Not published. The README has no supported/unsupported feature list and no ECMAScript version statement; `docs/` contains only a `custom` subfolder. The only coverage-related claim is from the `JS-CMP/Lexer` submodule README: "Full support for ES5 syntax and semantics" for the tokenizer, and its GitHub metadata says GPL-3.0 while its README says MIT (conflicting). Anything beyond "ES5-era syntax" is unverified.

**Semantics handling.** Not documented in the pages fetched. The presence of Boost and ICU dependencies is consistent with use of Unicode/string utilities and containers; no statement on numbers, strings, objects, closures, GC, exceptions, async or `this` was found. `lib/class`, `lib/global`, `lib/internals`, `lib/types`, `lib/utils` suggest a runtime library of JS-like types **[inference]**.

**Build and usage (README).**

```sh
git clone https://github.com/JS-CMP/JS-CMP.git
cd JS-CMP
git submodule update --init --recursive
# Debian/Ubuntu: sudo apt install libboost-all-dev doxygen libicu-dev
cmake . && make
./js_cmp <input-file> && ./<output-file>
```

Platform support: "currently supports **Linux** and **macOS** platforms"; Windows "official support and testing have not been provided".

**Limitations and known issues.** No documented feature matrix, no releases, small community (27 stars, 6 open issues, 7 pull requests), Linux/macOS only, GPL-3.0 (copyleft), dependency on Boost/ICU. The project's own README lists no limitations beyond the platform note.

**Status and licence.** GPL-3.0 (repo metadata and README). No GitHub Releases are listed. Latest commit 2026-02-02 (commit feed); 653 commits, 27 stars, 2 forks. Activity is low/sporadic.

**Sources.** https://github.com/JS-CMP/JS-CMP · https://raw.githubusercontent.com/JS-CMP/JS-CMP/main/README.md · https://raw.githubusercontent.com/JS-CMP/JS-CMP/main/.gitmodules · https://github.com/JS-CMP/JS-CMP/tree/main/src · https://github.com/JS-CMP/JS-CMP/tree/main/docs · https://github.com/JS-CMP/JS-CMP/tree/main/lib · https://github.com/JS-CMP/JS-CMP/tree/main/includes · https://github.com/JS-CMP/JS-CMP/tree/main/gonogo-review · https://github.com/JS-CMP/Lexer · https://github.com/SimonBandiera/SyntaxSmith

---

### 3.7 jspp ("JavaScript++") — ugo-studio

**What it is and who maintains it.** JSPP is "a modern, experimental transpiler that converts JavaScript and TypeScript code into high-performance, standard C++23", published under the `ugo-studio` GitHub organization (website jspp.dev; npm package `@ugo-studio/jspp`). It is explicitly experimental and very small: 2 stars, 1 fork, 374 commits on `main`. README: "Its primary goal is to achieve a near-perfect translation of JavaScript's dynamic nature and core features into the statically-typed, compiled world of C++."

**How it works (pipeline).** The README describes the architecture only at a high level ("the page gives no parser technology, AST/IR, optimization passes, or code-generation strategy"):
- "Core JavaScript logic is implemented in a static C++ library (`libjspp.a`), precompiled for speed."
- "Precompiled Headers (PCH): Common headers are precompiled to drastically reduce the front-end parsing time of the C++ compiler."
- "NaN-Boxing: An efficient 64-bit value representation (NaN-boxing) is used to replicate JavaScript's dynamic typing with minimal overhead."
- "Modern C++23: Leverages the latest language features, including coroutines for `async/await` and generators."
- The CLI transpiles a source file to C++, compiles it and runs it: "This will transpile your file to C++, compile it, and execute the resulting binary. The transpiled C++ file and executable will be generated in the same directory as the input file and cleaned up after execution (unless `--keep-cpp` is used)." The compiler tooling is written in TypeScript/JavaScript and managed with Bun ("This project uses Bun for package management, script execution, and testing").

**Coverage (README feature list and roadmap checkboxes).**
- Listed as supported: JavaScript (`.js`) and TypeScript (`.ts`); `let`, `const`, `var`, assignment and runtime type changes; `undefined`, `null`, boolean, number, string, symbol; function declarations, expressions, arrows, closures with lexical scoping, generators (`function*`/`yield`), `async`/`await` (C++20 coroutines); classes, constructors, methods, getters/setters, inheritance (`extends`); prototype chain traversal and manipulation; `if`/`else if`/`else`, `for`, `for-of`, `for-in`, `while`, `do-while`, `switch`, `try`/`catch`/`finally`; arithmetic, assignment, comparison, logical, bitwise and unary operators including `typeof`, `delete`, `void`, `instanceof`, `in`; `console` (`log`, `warn`, `error`, `time`, `timeEnd`), `Math`, timers (`setTimeout`, `clearTimeout`, `setInterval`, `clearInterval`), `Promise` with chaining, `Error` with stack traces, array/object methods (`map`, `filter`, `reduce`, `push`, `pop`, `Object.keys`, etc.).
- Roadmap checkboxes: Phase 1 (dynamic variables & primitives, functions, hoisting, closures, basic control flow, console) checked; Phase 2 (error handling, objects & classes, arrays, operators, advanced control flow including generators, TypeScript support) checked; Phase 3: JS standard library (`Math`, `Symbol`, `Error`, `String`, `Array`, `Object`, `Timer`) checked, "Asynchronous Operations: Event loop, `Promise`, `async/await`" checked, but **"Expanded Library: `Date`, `Temporal`, `Map`, `Set`, `JSON`, `RegExp`" unchecked and "Module System: import/export ... multi-file projects" unchecked**.
- README gives no formal "unsupported" list; items not in the Features list and not on the roadmap are undefined. `throw` appears in the roadmap's error-handling line.

**Semantics handling.**
- *Values*: NaN-boxed 64-bit values; variables can change type at runtime.
- *Strings*: no details beyond "string" being a primitive type.
- *Objects/prototypes*: classes and prototype-chain traversal/manipulation are claimed.
- *Closures*: "Closures with proper lexical scoping"; hoisting listed as complete in the roadmap.
- *Memory/GC*: not documented on the pages fetched.
- *Exceptions*: `try`/`catch`/`finally` listed; the `Error` class with stack traces is listed.
- *Async/event loop*: `Promise`, timers, event loop listed; implemented with C++20 coroutines; details of microtask ordering are not documented.
- *Reserved names*: "`jspp`, `std`, `co_yield`, `co_return`, `co_await` ... Using these keywords as variable names will result in a `SyntaxError`."

**Build and usage (README).**

```sh
npm i @ugo-studio/jspp@latest -g
jspp my-code/test.ts
```

Requires a C++23 compiler (`g++` 13+ or `clang` 17+; MSYS2 on Windows; `g++-14` on Linux; `gcc` via Homebrew on macOS) and Bun for development (`bun install`; the `postinstall` script checks the compiler and sets up emsdk for Wasm support).

**Limitations and known issues.** Very early stage (2 stars, 374 commits, last commit 2026-03-21); no module system or `Date`/`Map`/`Set`/`JSON`/`RegExp` yet (unchecked roadmap items); no memory-model documentation; reserved identifiers; output is C++ that requires a C++23 toolchain.

**Status and licence.** MIT ("Distributed under the MIT License"). No GitHub Releases listed. Latest commit 2026-03-21 (commit feed); 374 commits on `main`.

**Sources.** https://github.com/ugo-studio/jspp · https://raw.githubusercontent.com/ugo-studio/jspp/main/README.md

---

### 3.8 NectarJS / Nerd (NerdLang)

**What it is and who maintains it.** NectarJS was a JavaScript native compiler started by **Adrien Thierry**; the project is now called **Nerd / NerdLang** (`NerdLang/nerd`, README: "NectarJS becomes Nerd"). The README describes Nerd as "a JavaScript native compiler aiming to make JavaScript universal" and says: "No VM. No Bytecode. No packaging. No Garbage Collector. Fully compiled to native binaries." The earlier `InDIOS/nectarjs` fork (GPL-3.0, 0 stars) carries the same text; the current `NerdLang/nerd` repo is MIT with 3.6k stars, 989 commits and 16 open issues. The nectar.js.org site is unchanged apart from a 2020 copyright line.

**How it works (pipeline).** The repository shows a JavaScript-based compiler (`compiler/native/compiler.js`) that reads C++ source templates and a C++ runtime and writes them out for compilation by the system toolchain:
- `compiler/native/squel/` contains `js.cpp`, `std.cpp`, `wasm.cpp`, `arduino.cpp` (target-specific C++ template files).
- `compiler/native/nerdcore/src/` contains the C++ runtime: `nerd.cpp`/`nerd.hpp` plus headers such as `classes.h`, `values.h`, `var.h`, `objmgmt.h`, `operator.h`, `stdfn.h`, `macro.h`, `native.h`, `type_header.h`.
- The README requires a GCC/Clang-family toolchain: "Install Mingw and Clang for Windows ... Linux: apt install gcc ... You can use GCC, CLANG, as well as any derivative of those compilers (arm-gcc ...)"; for Arduino it mentions `avr-gcc` with C++17, for STM32 `mbed-cli`. Benchmarks were "Compiled with GCC v10.2.0 on Windows".
So the pipeline is JavaScript/NerdLang source → generated C++ (using the `nerdcore` runtime) → native binary via GCC/Clang **[this last step is inferred from the template/runtime files and the GCC requirement; the README itself does not spell out "emits C++"]**.

**Coverage (README).** "Nerd already supports more than 80% of ES3." Listed: prototype `.call()`/`.bind()`, array `.length`/`.push()`, classes with constructors/methods/static methods, variadic `console.log`, `JSON.parse`/`stringify`, `Math` statics/constants, `Object.keys`, `performance.now()`/`timeOrigin`, `String` methods (`indexOf`, `lastIndexOf`, `search`, `slice`, `substring`, `substr`, `replace`), loops, conditionals, `try`/`catch`/`finally`, functions/lambdas, classes, `new`, `typeof`, `instanceof`, `undefined`, `null`, `NaN`/`isNaN`, booleans. Objectives: ES3, then ES5/ES6, NodeJS/NPM ecosystem, many platforms, security, debugging tools, and compiling languages that transpile to JS. The README also says the project "is in heavy development and a lot features are not implemented yet". Targets listed: Windows x86-32/64, Linux x86-32/64 and arm32v7, Arduino Nano/Uno/Mega, STM32 Nucleo, Android, wasm/wast/asm.js, macOS, Sun OS.

**Semantics handling.** The tagline "No Garbage Collector" is the only memory-management statement; the `nerdcore` runtime's `objmgmt.h`/`values.h`/`var.h` headers indicate a C++ runtime object model **[inference from file names]**. Numbers, strings, closures and `this` semantics are not documented in the README; `try`/`catch`/`finally` and `instanceof` are listed as supported.

**Build and usage (README).**

```
nerd file.js            # or file.ng
nerd file.js -o something.out
nerd file.js --preset [none|speed|size]
nerd file.js --run
```

Other flags: `--quiet`, `--stack <size>`, `--verbose`, `--help`.

**Limitations and known issues.** ES3-level coverage; "in heavy development"; benchmarks marked "Need update"; README says "in active development" but the last commit is from 2022-12-30; the InDIOS fork's README says the same, so that claim is stale.

**Status and licence.** MIT (`NerdLang/nerd`); the older `InDIOS/nectarjs` fork is GPL-3.0. No GitHub Releases listed. Latest commit 2022-12-30 (commit feed); 3.6k stars, 123 forks, 989 commits.

**Sources.** https://github.com/NerdLang/nerd · https://raw.githubusercontent.com/NerdLang/nerd/master/README.md · https://github.com/NerdLang/nerd/tree/master/compiler/native · https://github.com/NerdLang/nerd/tree/master/compiler/native/squel · https://github.com/NerdLang/nerd/tree/master/compiler/native/nerdcore/src · https://raw.githubusercontent.com/NerdLang/nerd/master/compiler/native/compiler.js · https://github.com/InDIOS/nectarjs · https://raw.githubusercontent.com/NectarJS/nectarjs/master/README.md · https://nectar.js.org/

---

### 3.9 QuickJS, `qjsc`, and QuickJS-NG

**What they are and who maintains them.**
- **QuickJS** (`bellard/quickjs`, homepage bellard.org/quickjs) is Fabrice Bellard's and Charlie Gordon's small embeddable JavaScript engine. The home page says it "supports the ES2025 specification". It is MIT-licensed. Latest release on the page: `quickjs-2026-06-04` (2026-06-04); the GitHub mirror's latest commit is 2026-12-16.
- **`qjsc`** is the compiler that ships with QuickJS: it compiles JavaScript scripts or modules to QuickJS bytecode and serializes that bytecode into C source. The QuickJS documentation describes `qjsc` and its flags below. It is the project's JavaScript-to-C path.
- **QuickJS-NG** (`quickjs-ng/quickjs`) is "a fork of the original QuickJS project by Fabrice Bellard and Charlie Gordon, after it went dormant, with the intent of reigniting its development"; maintainers listed are `@bnoordhuis` and `@saghul` "and many more contributors". MIT; 4.3k stars, 493 forks, 1,323 commits; latest release **v0.18.0 on 2026-11-01** (releases feed; the release notes include "Support asynchronous dynamic `import()`" and "Make OOM exceptions uncatchable by JS code"); latest commit 2026-12-18.

**QuickJS: how it works and what it claims.** QuickJS is a self-contained C interpreter: "just a few C files, no external dependency", "367 KiB of x86 code for a simple hello world program"; "Fast interpreter" that "runs the ECMAScript Test Suite in about 2 minutes on a single core of a desktop PC"; "Almost complete ES2025 support including modules, asynchronous generators and full Annex B support"; "Passes nearly 100% of the ECMAScript Test Suite tests when selecting the ES2025 features"; bundled libraries libregexp, libunicode and dtoa; "Command line interpreter with contextual colorization implemented in Javascript"; "Small built-in standard library with C library wrappers". The 2026-06-04 release is "42% faster than the previous release based on the bench-v8 (aka v8-v7) score". The 2025-04-26 release notes say "the bignum extensions and the qjscalc application were removed to simplify the code". The page describes an interpreter only; no JIT is mentioned.

**`qjsc`: the JavaScript → C pipeline (from the QuickJS documentation).** `qjsc` "compiles JavaScript scripts or modules, serializes them to a binary format, and outputs C sources (built with the system compiler)". Key options:
- `-c`: emits bytecode only in C; `-e`: emits `main()` plus bytecode; `-o`: output name; `-m`: compile as a module (autodetection is default); `-N`: name generated C data; `-D`: bundle a dynamic module and its dependencies; `-M`: add external C module initialization; `-x`: byte-swap for cross-compilation; `-flto`: link-time optimization; `-fno-*`: disable features.
- The generated C "contains compiled functions/modules bytecode; a full executable also includes `main()` to initialize and run the engine."
- The bytecode is version-specific: `js_std_eval_binary()` runs qjsc bytecode, and the docs describe it as "version-specific and unsafe for untrusted input".

**Embedding model (C API, from the QuickJS documentation).**
- `JSRuntime` is an object heap: separate runtimes cannot exchange objects, and "a runtime is not multi-threaded". `JSContext` is a realm with its own globals; contexts in one runtime can share objects.
- Evaluation: `JS_Eval()` evaluates script or module source.
- Callbacks: `JS_NewCFunction()` creates C functions; `JS_SetPropertyFunctionList()` adds methods and accessors. "C functions receive constant `JSValue` arguments, return a live `JSValue`, and have no implicit stack."
- Exceptions: `JS_EXCEPTION`, retrieved with `JS_GetException()`.
- C classes: class IDs, `JS_NewClass()`, `JS_NewObjectClass()`, `JS_GetOpaque()`/`JS_SetOpaque()`, finalizers and `gc_mark`.
- Memory controls: `JS_SetMemoryLimit()`, `JS_SetMaxStackSize()`, `JS_NewRuntime2()` for custom allocators, `JS_SetInterruptHandler()` for periodic callbacks (timeouts/Ctrl-C).
- Values: `JSValue` is a refcounted primitive or object: duplicate with `JS_DupValue()`, release with `JS_FreeValue()`. "32-bit builds use NaN boxing for 64-bit floats; 64-bit builds use 128-bit values without it."
- Garbage collection: "Garbage collection using reference counting (to reduce memory usage and have deterministic behavior) with cycle removal." The docs add that cycle removal runs when memory grows large and "uses only reference counts and object contents, so C code manages no explicit roots"; `std.gc()` triggers it manually.
- Threads: `os.Worker` threads communicate by message passing; `SharedArrayBuffer` is shared; "Map/Set and nested workers are unsupported" in workers; `Atomics.waitAsync` is unsupported.

**QuickJS-NG differences.** The README says the fork aims "to support the latest ECMAScript specification" and lists focus areas "Community development, Testing, Cross-platform support, ES features". The repository contains `Makefile`, `CMakeLists.txt`, `meson.build`, `quickjs.c/h`, `quickjs-libc.c/h`, `qjs`, `qjsc`, `api-test.c`, `ctest.c`, and a `test262` submodule. The project website (quickjs-ng.github.io) says "This site is under construction, the entire API is not yet documented" and did not give a specific ECMAScript edition number or Test262 result on the page fetched. Its `qjsc` documentation covers module compilation with `-m` (e.g. static and dynamic module compilation).

**Usage examples.**

```sh
# QuickJS / qjsc workflow (documented flags: -e outputs a C file with main(), -c bytecode only, -o output)
qjsc -e -o hello.c hello.js
cc -o hello hello.c quickjs.c ... # link with the QuickJS libraries and -lm -ldl -lpthread
```

QuickJS-NG README points users to the project website for building from source or installing prebuilt binaries.

**Limitations.** QuickJS is an interpreter (no JIT); `qjsc` bytecode is tied to a QuickJS version and must not be loaded from untrusted input; embedded single runtime is single-threaded; worker threads lack Map/Set and nested workers. QuickJS-NG does not yet document its full API on the website.

**Status and licences.** QuickJS: MIT; release `quickjs-2026-06-04` (2026-06-04, bellard.org/quickjs); GitHub mirror commit 2026-12-16. QuickJS-NG: MIT; v0.18.0 (2026-11-01); commit 2026-12-18; 4.3k stars.

**Sources.** https://bellard.org/quickjs/ · https://bellard.org/quickjs/quickjs.html · https://github.com/quickjs-ng/quickjs · https://raw.githubusercontent.com/quickjs-ng/quickjs/master/README.md · https://quickjs-ng.github.io/quickjs/ · https://github.com/quickjs-ng/quickjs/releases · https://github.com/quickjs-ng/quickjs/releases.atom · https://github.com/quickjs-ng/quickjs/releases/tag/v0.18.0 · https://github.com/quickjs-ng/quickjs/commits/master.atom · https://github.com/bellard/quickjs/commits/master.atom

---

### 3.10 V8 — Google

**What it is and who maintains it.** V8 is Google's JavaScript and WebAssembly engine (used by Chrome, Node.js and Deno). It is written in C++ and embedded through the C++ API in `include/v8.h`. The embedding documentation describes the API as providing "functions for compiling and executing scripts, accessing C++ methods and data structures"; licence is "V8's BSD-style license".

**How it executes JavaScript.** V8 is a tiered JIT engine (from V8's own docs/blog): all JavaScript is first compiled to **Ignition** bytecode, a "fast low-level register-based interpreter" that is "written using the backend of TurboFan"; **Sparkplug** (introduced 2021) is a baseline JIT that "compiles bytecode to equivalent machine code almost instantaneously"; **Maglev** (Chrome M117, December 2023) "sits between our existing Sparkplug and TurboFan compilers" as a fast optimizing JIT; **TurboFan** is the top optimizing compiler. The embedder documentation also notes the heap contains snapshots with "already compiled code for the built-in JavaScript code". Latest activity: Chrome 159 stable (version 159.0.8154.113) dated 2026-12-17 per chromiumdash; the `v8/v8` `main` branch's `include/v8-version.h` reads 16.2.0 candidate on 2026-12-20; the embedding docs' sample was tested with V8 v13.1.

**Embedding model (from `v8.dev/docs/embed`).**
- *Isolate*: "An isolate is a VM instance with its own heap." *Context*: "An execution environment that allows separate, unrelated, JavaScript code to run" within an isolate; the embedder chooses which context code runs in, can enter/exit contexts and assign a security token.
- *Handles*: "All V8 objects are accessed using handles." A `Local` handle lives in a `HandleScope` ("a container for any number of handles"); destroying the scope makes its objects collectible if nothing else references them; `EscapableHandleScope::Escape` returns a local from a function that declares a scope. `Persistent` and `UniquePersistent` retain JS objects beyond a call or C++ scope (`Persistent` needs explicit `Reset`; `UniquePersistent` follows C++ lifetime); weak persistent handles can trigger a GC callback; `Eternal` is for objects expected never to be collected.
- *C++ ↔ JS*: a C++ wrapper stores a `void*` in an `External` inside an internal field inaccessible to JavaScript; templates, accessors, interceptors, prototype templates and `Inherit()` expose C++ behaviour to JavaScript. Value conversion examples in the docs: `Integer::New`/`Int32Value`, `String::NewFromUtf8`/`String::Utf8Value`, `External::New`.
- *Garbage collection*: GC may relocate heap objects and updates handles accordingly. "An object is considered garbage if it is inaccessible from JavaScript and there are no handles that refer to it."
- *Exceptions*: `TryCatch` catches exceptions; failed operations return empty handles checked with `IsEmpty()`.
- *Threads/platform*: the embed doc mentions the `-pthread` link flag and a `Platform` abstraction is linked to the `v8_libplatform` library; the fetched page does not describe threading rules in detail.
- *Snapshots*: snapshots can contain already compiled code for built-in JavaScript.

**Build and usage (from `v8.dev/docs/embed`).** GN-based workflow: fetch the source, check out `branch-heads/13.1` for the sample, run `tools/dev/v8gen.py x64.release.sample`, then "Build the static library on a Linux 64 system" with `ninja -C out.gn/x64.release.sample v8_monolith`. The sample link line uses `-lv8_monolith -lv8_libbase -lv8_libplatform -ldl`, `-pthread`, C++20 and `-DV8_COMPRESS_POINTERS -DV8_ENABLE_SANDBOX`. ICU data is required: "For more complex code, V8 fails without an ICU data file." The documentation's hello-world sample "takes a JavaScript statement as a string argument, executes it as JavaScript code" in a chosen context and prints `Hello, World!`.

**Limitations and known issues.** Very large build (GN/Ninja, ICU data, platform library, sandbox/pointer-compression flags); the public embedding API is C++ only (`include/v8.h`) **[inference from the docs]**; the homepage notes an "early startup segfault" issue note from November 2024 (issue 377222400) in the embed docs. No ECMAScript edition statement appears on the embedding page; V8 tracks the living standard.

**Status and licence.** BSD-style (V8). Active: Chrome 159 stable (2026-12-17); `main` version 16.2.0 candidate (2026-12-20).

**Sources.** https://v8.dev/docs/embed · https://v8.dev/docs/ignition · https://v8.dev/blog/maglev · https://raw.githubusercontent.com/v8/v8/main/include/v8-version.h · https://chromiumdash.appspot.com/fetch_releases?channel=Stable&platform=Windows&num=3

---

### 3.11 SpiderMonkey — Mozilla

**What it is and who maintains it.** SpiderMonkey is "Mozilla's JavaScript and WebAssembly Engine, used in Firefox, Servo and various other projects"; it "is written in C++, Rust and JavaScript" and "can be embedded into C++ and Rust projects, and ... run as a stand-alone shell." It is maintained by Mozilla; source licensing is the Mozilla Public License 2.0 (the Gecko license page lists "Mozilla Public License 2.0"). It ships in Firefox 162.0.1, the current release per Mozilla's product-details JSON (LAST_RELEASE_DATE 2026-12-08). The embedder docs and examples live in `mozilla-spidermonkey/spidermonkey-embedding-examples` (branches for ESR releases; the repo page displayed branch `esr115` with an older README mentioning `esr102`).

**Embedding model (from `docs/JSAPI Introduction.md` and the examples repository).**
- *Context*: "In order to run any JavaScript code in SpiderMonkey, an application must have two key elements: a `JSContext`, and a global object." `JS_NewContext`/`JS_DestroyContext` create and destroy a context; `JS_SetContextPrivate`/`JS_GetContextPrivate` attach application data; `JS_ShutDown` frees cached resources at shutdown.
- *Global object*: the application creates a `JSClass` with `JSCLASS_GLOBAL_FLAGS`, calls `JS_NewGlobalObject`, and populates it with `JS_InitStandardClasses`; "JSAPI applications have full control over what global properties scripts can see."
- *Callbacks*: C++ functions callable from JavaScript have type `JSNative`, a typedef for `bool (*)(JSContext* cx, unsigned argc, JS::Value* vp)`. The doc calls this signature "obsolescent" and says it "will be replaced with a `JS::CallArgs& args` parameter"; the first line should be `JS::CallArgs args = JS::CallArgsFromVp(argc, vp);`. Arguments are `JS::Value`s converted with helpers such as `JS::ToNumber()`; results go in `args.rval()`; on failure call an error-reporting function such as `JS_ReportErrorUTF8` and return `false` to throw a JavaScript exception. Native functions are registered with `JSFunctionSpec` tables and `JS_DefineFunctions` (`JS_FN("rand", myjs_rand, 0, 0)`, `JS_FS_END`).
- *Evaluation*: `JS::Evaluate` runs a script against the global object.
- *Garbage collection/rooting*: the docs directory includes `Garbage Collection.md`, `GC Rooting Guide.md` and `Value.md`, so C++-held values must be rooted explicitly; the JSAPI Introduction read here names `JS::Value` and `JS::CallArgs`. The exact rooted-handle types (e.g. `JS::Rooted`/`JS::Handle`) were not read in this review.
- *Other docs in the repo*: `Building SpiderMonkey.md`, `Bytecodes.md`, `Custom Objects.md`, `Debugging Tips.md`, `Exceptions.md`, `Migration Guide.md`, `Miscellaneous.md`.

**Coverage.** Not stated on the pages fetched; SpiderMonkey is the engine of Firefox and implements the ECMAScript standard as shipped in Firefox. No per-edition claim was verified from the fetched pages.

**Semantics handling.** Standard browser-engine semantics (it is the engine behind Firefox); the doc pages fetched do not enumerate numbers/strings/async details. JS exceptions propagate through JSAPI as described above; GC rooting is explicit for C++-held values.

**Build and usage.** The examples repository's `docs/Building SpiderMonkey.md` covers building for embedding; the page fetched did not include its contents. A "stand-alone shell" is mentioned on spidermonkey.dev. No minimal C++ snippet was verified beyond the `JSNative`/`JSFunctionSpec` excerpt above.

**Limitations and known issues.** The embedding API is C++ (with Rust use also mentioned); the JSAPI Introduction notes that the `JSNative` signature is "obsolescent and in the future will be replaced with a `JS::CallArgs& args` parameter", implying API churn. Standalone embedding requires building SpiderMonkey from mozilla-central or an ESR branch (the examples repo tracks ESR branches).

**Status and licence.** MPL 2.0. Active: Firefox 162.0.1 (released 2026-12-08 per Mozilla product-details); spidermonkey.dev's newest listed blog post is "Saying goodbye to asm.js" (May 20, 2026).

**Sources.** https://spidermonkey.dev/ · https://github.com/mozilla-spidermonkey/spidermonkey-embedding-examples · https://github.com/mozilla-spidermonkey/spidermonkey-embedding-examples/tree/esr115/docs · https://raw.githubusercontent.com/mozilla-spidermonkey/spidermonkey-embedding-examples/esr115/docs/JSAPI%20Introduction.md · https://raw.githubusercontent.com/mozilla/gecko-dev/master/toolkit/content/license.html · https://product-details.mozilla.org/1.0/firefox_versions.json

---

### 3.12 JavaScriptCore — Apple / WebKit

**What it is and who maintains it.** JavaScriptCore is the JavaScript engine of WebKit, maintained by Apple and the WebKit contributors; it is the engine behind Safari and is exposed to applications through the JavaScriptCore framework's **C API** (`Source/JavaScriptCore/API/*.h` in the WebKit repository). The engine's `COPYING.LIB` is the GNU Lesser General Public License (LGPL). WebKit's `main` branch is very active (latest commit 2026-12-20).

**Embedding model (verified from the public headers).**
- *Contexts*: `JSContextRef`/`JSGlobalContextRef`; `JSContextGroupCreate`, `JSContextGroupRetain`, `JSContextGroupRelease` ("A JSContextGroup associates JavaScript contexts with one another"); `JSGlobalContextCreate(JSClassRef globalObjectClass)`/`JSGlobalContextCreateInGroup`; `JSGlobalContextRetain`/`JSGlobalContextRelease`; `JSContextGetGlobalObject`, `JSContextGetGroup`, `JSContextGetGlobalContext`; `JSGlobalContextCopyName`/`JSGlobalContextSetName`; `JSGlobalContextIsInspectable`. Availability annotations show the API spans macOS 10.5/10.6 through 13.3 and iOS 7.0 through 16.4.
- *Execution*: `JSEvaluateScript(ctx, script, thisObject, sourceURL, startingLineNumber, exception)` returns "the JSValue that results from evaluating script, or NULL if an exception is thrown"; `JSCheckScriptSyntax(...)`; `JSGarbageCollect(ctx)`.
- *Values and types*: `JSValueRef`; `kJSTypeUndefined`, `kJSTypeNull`, `kJSTypeBoolean`, `kJSTypeNumber`, `kJSTypeString`, `kJSTypeObject`, `kJSTypeSymbol` (macOS 10.15/iOS 13), `kJSTypeBigInt` (macOS 15.0/iOS 18.0). Typed arrays are enumerated: `kJSTypedArrayTypeInt8Array` … `Float64Array`, `BigInt64Array`, `BigUint64Array`, `ArrayBuffer`, `None`.
- *Objects*: `JSObjectRef`; `JSClassDefinition` callbacks include `initialize`, `finalize`, `hasProperty`, `getProperty`, `setProperty`, `deleteProperty`, `getPropertyNames`, `callAsFunction`, `callAsConstructor`, `hasInstance`, `convertToType`; `kJSClassDefinitionEmpty`; `JSObjectMake` etc. (the header documents `JSObjectCallAsFunctionCallback` and `JSObjectCallAsConstructorCallback` signatures with an `exception` out-parameter).
- *Strings*: `JSStringRef` with `JSStringCreateWithCharacters`, `JSStringCreateWithUTF8CString`, `JSStringRetain`/`JSStringRelease`, `JSStringGetLength`, `JSStringGetCharactersPtr`, `JSStringGetMaximumUTF8CStringSize`, `JSStringGetUTF8CString`, `JSStringIsEqual`, `JSStringIsEqualToUTF8CString`.
- *Garbage collection*: the headers state that values "protected by `JSValueProtect`" (and values on the machine stack, in registers, or set as a context's global object) are not collected; `JSGarbageCollect(ctx)` is exposed.

**Coverage.** No ECMAScript edition claim was verified from the fetched headers; the type enumeration includes Symbol and BigInt, and typed arrays include BigInt64Array/BigUint64Array (BigInt typed arrays arrive with macOS 15/iOS 18 availability annotations).

**Semantics handling.** Standard WebKit engine semantics (it is the JavaScript engine of Safari); the C API is handle-based (`JSValueRef`/`JSObjectRef`/`JSStringRef`) with retain/release for strings and explicit protect/unprotect for GC values. Numbers, strings (UTF-16 `JSChar` buffers and UTF-8 conversion), objects and exceptions are exposed through the C API types listed above. Async/event-loop integration is a host responsibility (not documented in the headers reviewed).

**Build and usage.** The headers are part of the WebKit source tree (`Source/JavaScriptCore/API`); the pages fetched provide no standalone embedding tutorial or build example. Embedders on Apple platforms link the system JavaScriptCore framework; on other platforms JavaScriptCore is built as part of WebKit **[inference; no build example was verified]**.

**Limitations and known issues.** C API only (the C++ internals are not a stable interface) **[inference]**; no official standalone embedding documentation was found in the pages fetched; some API availability is tied to recent OS versions (e.g. `kJSTypeBigInt` macOS 15/iOS 18).

**Status and licence.** LGPL (`Source/JavaScriptCore/COPYING.LIB`). Active: WebKit `main` latest commit 2026-12-20. No separate JavaScriptCore release; it ships with WebKit/Safari.

**Sources.** https://github.com/WebKit/WebKit · https://raw.githubusercontent.com/WebKit/WebKit/main/Source/JavaScriptCore/API/JSBase.h · https://raw.githubusercontent.com/WebKit/WebKit/main/Source/JavaScriptCore/API/JSContextRef.h · https://raw.githubusercontent.com/WebKit/WebKit/main/Source/JavaScriptCore/API/JSValueRef.h · https://raw.githubusercontent.com/WebKit/WebKit/main/Source/JavaScriptCore/API/JSObjectRef.h · https://raw.githubusercontent.com/WebKit/WebKit/main/Source/JavaScriptCore/API/JSStringRef.h · https://raw.githubusercontent.com/WebKit/WebKit/main/Source/JavaScriptCore/COPYING.LIB · https://github.com/WebKit/WebKit/commits/main.atom

---

### 3.13 Hermes and JSI (the engine side)

**What it is.** Hermes is Meta's "JavaScript engine optimized for running React Native" and React Native's default engine. The same repository (`facebook/hermes`, default branch `static_h`) holds both the Hermes VM and the Static Hermes native compiler covered in §3.1. This subsection covers the in-process embedding model, which is **JSI**.

**Embedding model (verified from the JSI header, `API/jsi/jsi/jsi.h`).**
- *API surface*: the repository lists `API/jsi/jsi/jsi.h` — "the stable C++ API for hosting the engine and exchanging values and functions with JavaScript" — `API/hermes/hermes.h` (Hermes entry point), `API/napi/README.md` (Node-API: "native addons using the Node-API ABI work on Hermes unchanged"), and `API/hermes/extensions/README.md` (JSI extensions, recommended over engine internals).
- *Runtime*: `jsi::Runtime` (derived from `IRuntime`) is the engine handle. Verified methods include `evaluateJavaScript(...)`, `drainMicrotasks(int maxMicrotasksHint = -1)`, `global()`, `createObject()`, `createObject(std::shared_ptr<HostObject>)`, `createObjectWithPrototype(const Value&)`, `getProperty(...)` (by `PropNameID`, `String` or `Value`), `setPropertyValue(...)`, `getPropertyNames(...)`, `createFunctionFromHostFunction(...)`.
- *Values*: `jsi::Value`, `jsi::Object`, `jsi::Function`, `jsi::Array`, `jsi::String`, `jsi::Symbol`, `jsi::PropNameID`, `jsi::ArrayBuffer`, `jsi::StringBuffer`.
- *Host objects and functions*: `jsi::HostObject` (line 222 of the header; has `getPropertyNames(Runtime&)` and property get/set hooks) and host functions created via `createFunctionFromHostFunction`; `jsi::Object` can be constructed from a `std::shared_ptr<HostObject>` (`runtime.createObject(ho)` in the header).
- *GC and microtasks*: Hermes is garbage-collected (the repo has `doc/GenGC.md`, `doc/Hades.md`); JSI exposes `drainMicrotasks` so the host can run the microtask queue after evaluating scripts. The header reveals no explicit GC-control function in the lines grepped.
- *API stability*: the repo description explicitly calls JSI "the stable C++ API for hosting the engine".

**Execution modes of the Hermes VM.** From the `static_h` README: source execution with lazy function-by-function compilation; memory-mapped precompiled bytecode (`hermes -emit-binary -out hello.hbc hello.js` then `hermes hello.hbc`) as the production path; an optional "deliberately simple baseline JIT for hot functions"; and native code via `shermes`. The repo also documents Node-API support for native addons.

**Coverage and semantics.** See §3.1 (Features.md, SpecIncompat.md, TypedLanguage.md). In short: broad ES2015+ language support, ES2025 library features, documented deviations for loose-mode `arguments`, `Function.prototype.toString`, Promise polyfill microtask timing, `Symbol.species`, and `localeCompare`.

**Build and usage.** Build commands are the same as §3.1 (`cmake --build build --target hermes shermes`); the repo points to `hermes-jsi-demos` as a JSI starting point and includes the JSI header directly (`API/jsi/jsi/jsi.h`).

**Limitations.** JSI's header is a hosting abstraction over Hermes (React Native also implements it for JavaScriptCore/V8 **[inference, not verified in this session]**); the JSI header lines read do not expose a GC-trigger; `eval` limitations and spec deviations are those of Hermes.

**Status and licence.** MIT; active; newest tag 2026-11-25; default branch `static_h`.

**Sources.** https://github.com/facebook/hermes/tree/static_h · https://raw.githubusercontent.com/facebook/hermes/static_h/API/jsi/jsi/jsi.h · https://github.com/facebook/hermes/tree/static_h/doc

---

### 3.14 ChakraCore

**What it is and who maintains it.** ChakraCore is the JavaScript engine Microsoft built for the legacy Edge browser, open-sourced under MIT. The README says: "ChakraCore is a JavaScript engine with a C API you can use to add support for JavaScript to any C or C compatible project. It can be compiled for x64 processors on Linux macOS and Windows. And x86 and ARM for Windows only." Microsoft stopped supporting it: "Microsoft will continue to provide security updates for ChakraCore 1.11 until 9th March 2021 but do not intend to support it after that. ChakraCore is planned to continue as a community project targeted primarily at embedded use cases." The repository is now under the `chakra-core` organization (community-run) and the latest release is still v1.11.24 (2020-12-09); the latest commit is 2026-02-19 (13,091 commits).

**How it works.** A full JIT JavaScript engine (historically the Edge engine) with a C API known as **JSRT**. The repo links to wiki pages "ChakraCore Architecture", "Embedding ChakraCore" and the "JavaScript Runtime (JSRT) Reference". No ECMAScript edition claim was verified from the README or the embedding wiki page fetched.

**Embedding model (from the wiki "Embedding ChakraCore" hello-world).**
- `JsCreateRuntime(JsRuntimeAttributeNone, nullptr, &runtime)`; `JsCreateContext(runtime, &context)`; `JsSetCurrentContext(context)`.
- `JsRunScript(script.c_str(), currentSourceContext++, L"", &result)`.
- Results are `JsValueRef`; conversion via `JsConvertValueToString(result, &resultJSString)` and `JsStringToPointer(resultJSString, &resultWC, &stringLength)`.
- Cleanup: `JsSetCurrentContext(JS_INVALID_REFERENCE)` and `JsDisposeRuntime(runtime)`.
- Build setup: include `ChakraCore.h`, link `ChakraCore.lib`, copy `ChakraCore.dll` to the output directory; C# uses P/Invoke or a wrapper; Linux/macOS samples show static and shared library embedding.
- The wiki hello-world does not cover GC callbacks, threading, `JsCreateFunction`/`JsCallFunction`, or promises (`JsSetPromiseContinuationCallback`) — those are in the JSRT reference, which was not fetched.

**Coverage and semantics.** Not documented on the pages fetched. As a browser-grade engine it implements the ECMAScript standard of its era, but no edition number or Test262 figure was verified here. The C API is COM-style (`JsValueRef`, `Js*` functions, `HRESULT`-like return conventions) **[inference from the wiki snippet]**.

**Limitations and known issues.** Unmaintained by Microsoft since March 2021; community project targeting embedded use cases; no release since 1.11.24 (2020-12-09); platform limits (x86/ARM only on Windows; ARM macOS unsupported); the 1.12 plan is a draft.

**Status and licence.** MIT. Latest release v1.11.24 (2020-12-09); latest commit 2026-02-19; 13,091 commits.

**Sources.** https://github.com/chakra-core/ChakraCore · https://raw.githubusercontent.com/chakra-core/ChakraCore/master/README.md · https://github.com/chakra-core/ChakraCore/wiki/Embedding-ChakraCore · https://github.com/chakra-core/ChakraCore/releases.atom · https://github.com/chakra-core/ChakraCore/commits/master.atom

---

### 3.15 Duktape

**What it is and who maintains it.** Duktape is an "embeddable Javascript engine, with a focus on portability and compact footprint", distributed as three C files (`duktape.c`, `duktape.h`, `duk_config.h`). The project page credits "its authors" and links the `svaarala/duktape` repository and an AUTHORS file; no single maintainer is named on the page. Licence: MIT ("Liberal license (MIT)"). Status on the site: "Stable". Latest release v2.7.0 (2022-02-18 per the releases feed); the repository still receives occasional commits (latest 2026-09-04).

**How it works and coverage.** A bytecode-compiling interpreter written in C with combined reference counting and mark-and-sweep GC. Core language support: "ECMAScript E5/E5.1, with some semantics updated from ES2015+"; "Partial support for ECMAScript 2015 (E6) and ECMAScript 2016 (E7)" (the site links a post-ES5 feature-status page and kangax compat-table). Features listed: built-in debugger, regular expression engine, Unicode support, coroutines, bytecode dump/load for cached compiled functions, optional logging and CommonJS module loaders, property virtualization "using a subset of ECMAScript ES2015 Proxy object", ES2015 TypedArray and Node.js Buffer bindings, CBOR bindings, Encoding API bindings, `performance.now()`. "Duktape doesn't provide I/O bindings by default." Platform dependencies are "minimal, retargetable".

**Footprint (site claims).** "can run on platforms with 160kB flash and 64kB RAM". Hello-world figures: thumb default 148 kB code / 78 kB startup RAM; thumb lowmem 96/27; thumb full lowmem 119/1.5; x86 default 187/78; x86 lowmem 124/27; x86 full lowmem 148/1.5. Full lowmem uses pointer compression and ROM-based strings/objects.

**Semantics handling.**
- *Numbers*: ECMAScript double (ES5.1 semantics); no ES2015 `BigInt`.
- *Strings*: ECMAScript strings with Unicode support (Duktape implements the ES5 string model; details of the internal representation were not fetched).
- *Objects/prototypes*: ES5.1 objects/prototypes plus a subset of ES2015 Proxy for property virtualization.
- *Closures*: ES5.1 function semantics.
- *Garbage collection*: "Combined reference counting and mark-and-sweep garbage collection with finalization".
- *Exceptions*: ES5.1 exceptions; the C API returns error codes / uses `duk_pcall`-style protected calls **[general Duktape knowledge; the calls were not in the page fetched]**.
- *Async/event loop*: not built in; coroutines are listed as a feature; the engine has no event loop of its own.
- *`this`*: ES5.1 semantics.

**Embedding model (from duktape.org).** The API is stack-indexed (`duk_context *ctx = duk_create_heap_default()` … `duk_destroy_heap(ctx)`). Evaluation: `duk_eval_string(ctx, "1+2")` then `duk_get_int(ctx, -1)`; `duk_eval_string_noresult()`. C functions: `duk_push_c_function(ctx, native_adder, DUK_VARARGS)` (or a fixed argument count) followed by `duk_put_global_string(ctx, "name")`; callbacks use `duk_get_top()` for argument count, index arguments with `duk_to_number(ctx, i)`, push results with `duk_push_number()`, and return the result count.

**Build and usage (from duktape.org).**

```sh
gcc -std=c99 -otest test.c duktape.c -lm
```

Configuration is customised with `tools/configure.py`; the page's example uses `duktape-2.6.0`.

**Limitations and known issues.** ES5.1-level language with partial ES2015/ES2016; no I/O bindings by default; Proxy only a subset; slow release cadence (latest release 2022; commits continue at low volume); no multithreading model described on the page.

**Status and licence.** MIT; v2.7.0 (2022-02-18); commits through 2026-09-04; "Stable".

**Sources.** https://duktape.org/ · https://github.com/svaarala/duktape/releases.atom · https://github.com/svaarala/duktape/commits/master.atom

---

### 3.16 JerryScript

**What it is and who maintains it.** JerryScript is an "Ultra-lightweight JavaScript engine for the Internet of Things" hosted in the `jerryscript-project` GitHub organization; the README credits "JS Foundation and other contributors" and the project requires Apache-2.0 licensing and DCO sign-off for contributions. 7.4k stars, 695 forks, 4,594 commits. Latest release **v3.0.0 on 2024-12-18**; last commit 2025-10-08.

**How it works and coverage.** Written in C99 ("for maximum portability"), optimized for low memory, with a bytecode compiler/interpreter and "Snapshot support for precompiling JavaScript source code to byte code". The README claims "Full ECMAScript 5.1 standard compliance" and "ECMAScript 2025 standard compliance is 70%" (linking Kangax tables). The v3.0.0 release notes report "343 commits by 41 authors since JerryScript 2.4.0", "84% conformance on Test262 ES2020", and "Kangax 2016+ (ES2025) coverage improved from 45% to 70%", plus new features such as dynamic import, class fields and private methods, logical assignment, native modules, optional chaining, static initialization blocks; built-ins including `Atomics`, `function.toString`, `Object.hasOwn`, partial `WeakRef` support, `Promise.allSettled`/`Promise.Any`, `SharedArrayBuffer`; "an API rework"; and "Dropped Python2 support".

**Footprint (README).** "less than 64 KB of RAM and less than 200 KB of flash memory"; "258K binary size when compiled for ARM Thumb-2".

**Semantics handling.** Standard ECMAScript semantics as implemented by the engine. The README's documentation index references a reference-counting guide and an "Autorelease Extension API", indicating reference counting combined with the engine's own cleanup mechanisms; the details were not fetched. The engine exposes a "Mature C API, easy to embed in applications", with documented API Reference, API Example, port API, modules, debugger, and extension APIs (arguments, properties, autorelease, modules, handle scope).

**Build and usage.** From the README: clone the repository and run `python tools/build.py`.

**Limitations and known issues.** ES2025 compliance at 70% per README; C99 engine designed for constrained devices; release cadence slowed (v3.0.0 Dec 2024; last commit Oct 2025).

**Status and licence.** Apache-2.0. v3.0.0 (2024-12-18); latest commit 2025-10-08; 7.4k stars.

**Sources.** https://github.com/jerryscript-project/jerryscript · https://github.com/jerryscript-project/jerryscript/releases · https://github.com/jerryscript-project/jerryscript/releases.atom · https://github.com/jerryscript-project/jerryscript/releases/tag/v3.0.0 · https://github.com/jerryscript-project/jerryscript/commits/master.atom

---

### 3.17 MuJS — Artifex Software

**What it is and who maintains it.** MuJS is "a lightweight Javascript interpreter designed for embedding in other software to extend them with scripting capabilities", maintained by **Artifex Software** (originally created for the MuPDF viewer, usable standalone). It is written in portable C, buildable as a single file (`one.c`), about 15,000 lines of C, about 180 kB size-optimized / 260 kB speed-optimized on 64-bit Linux. Licence: ISC. The GitHub repository (`ccxvii/mujs`) now redirects: "This repository has migrated to https://codeberg.org/ccxvii/mujs". Latest tag on Codeberg: **1.3.11 (2026-10-19)**; latest commit 2026-11-23; the header on Codeberg declares version 1.3.12 in development.

**Coverage.** "MuJS implements ES5" and "There are no non-standard extensions" (introduction page). The introduction notes it is "not as fast as JIT compiling implementations but starts up faster and uses fewer resources" and that "the default build is sandboxed with very restricted access to resources". No later ECMAScript edition support is claimed on the pages fetched.

**How it works.** A bytecode interpreter ("portrayed as a bytecode interpreter with a 'fast mechanism to call-out to C'"), C source: `mujs.c`, `js*.c` files, `one.c` amalgamation. GC: "basic mark-and-sweep collector"; automatic collection happens as allocations accumulate; `js_gc` forces a pass; userdata finalizers run when objects are freed. Exceptions are internally `longjmp`-based: `js_try` uses `setjmp`; the protected (`p`) functions create recovery points; unprotected errors invoke the panic function and then abort.

**Embedding model (verified from the current `mujs.h` and the reference page).** Note the current API prefix is `js_` (the older docs on mujs.com use the same `js_` names; there is no `mjs_` prefix in the current header).
- `js_State *js_newstate(js_Alloc alloc, void *actx, int flags)` and `js_freestate`; flags include `JS_STRICT`.
- `js_loadstring`/`js_loadfile` push a compiled function; `js_call`, `js_pcall`, `js_construct`, `js_pconstruct`, `js_dostring`, `js_eval`.
- Globals and properties: `js_getglobal`, `js_setglobal`, `js_defglobal`, `js_getproperty`, `js_setproperty`, `js_defproperty`.
- C functions: `js_newcfunction`, `js_newcfunctionx` (with data + finalizer), `js_newcconstructor`.
- Conversions: `js_tostring`, `js_tonumber`, `js_tointeger`, `js_toint32`, `js_trynumber`, `js_tryinteger`, `js_tryboolean`, `js_trystring`, `js_strictequal`.
- "The API is simple and well documented ... you do not have to manually manage garbage collection roots" (introduction). The online reference page appears older than the header (it warns that some functions are "not implemented yet", `js_settop`, `js_insert`, `js_replace`, and that `js_ref`/`js_unref` are WIP; strings are CESU-8 zero-terminated, so JavaScript strings cannot contain NUL).

**Semantics handling.**
- *Numbers*: ES5 doubles.
- *Strings*: CESU-8, NUL-terminated — strings cannot contain `\0` (documented limitation); string pointers are not guaranteed valid after stack changes.
- *Objects/prototypes*: ES5 objects/prototypes; sandboxed default build restricts resources.
- *Closures*: ES5 closures.
- *GC*: mark-and-sweep (`js_gc`); no manual root management.
- *Exceptions*: `longjmp`-based, `js_try`/`js_pcall`/`js_pconstruct`.
- *Async/event loop*: none built in (ES5 engine without an event loop).
- *`this`*: ES5 semantics.
- *Threads*: not documented; a `js_State` is a single interpreter instance.

**Build and usage (from the Codeberg README).**

```sh
make release
# or
cc -O2 -c one.c -o libmujs.o
make prefix=/usr/local install
```

**Limitations and known issues.** ES5 only; no JIT; CESU-8 NUL-terminated strings; some stack-manipulation API functions unimplemented in the reference; `longjmp`-based errors (C++ hosts must be careful with destructors) **[inference]**; documentation on the website lags the header.

**Status and licence.** ISC ("Permission to use, copy, modify, and/or distribute this software for any purpose with or without fee is hereby granted"; "Copyright 2013-2017 Artifex Software, Inc."). Tag 1.3.11 (2026-10-19); latest commit 2026-11-23; 805 commits, 25 tags on Codeberg.

**Sources.** https://mujs.com/ · https://mujs.com/introduction.html · https://mujs.com/reference.html · https://github.com/ccxvii/mujs · https://codeberg.org/ccxvii/mujs · https://codeberg.org/ccxvii/mujs/tags.atom · https://codeberg.org/ccxvii/mujs/raw/branch/master/mujs.h · https://codeberg.org/ccxvii/mujs/raw/branch/master/README

---

### 3.18 mJS (Mongoose OS) — Cesanta

**What it is and who maintains it.** mJS is Cesanta's embedded JavaScript engine: "mJS is designed for microcontrollers with limited resources. On 32-bit ARM it needs roughly 50 KB flash and under 1 KB RAM." It is "part of MongooseOS" for IoT scripting. 613 commits; latest commit 2026-11-30. Licence: "commercial and GNU GPL v.2 open source licenses" — the README says commercial projects must open their source or purchase a commercial licence.

**Coverage (README).** "mJS implements a strict ES6 subset": "Any valid mJS code is a valid ES6 code" but not every ES6 program is valid mJS. Strict mode only; `let` but not `var`; `===`/`!==` instead of `==`/`!=`; "No standard library. No String, Number, RegExp, Date, Function, etc." (`JSON.parse()`, `JSON.stringify()` and `Object.create()` are available); "No closures, only lexical scoping (i.e. nested functions are allowed)"; no exceptions, `new`, `for..of`, arrow functions, destructuring, generators, proxies, promises, getters/setters, `valueOf`, prototypes/classes, or template strings. Strings are byte strings: `'ы'.length === 2`.

**How it works.** Bytecode VM (`-l 3` dumps code, data stack, call stack, scopes, loop offsets). FFI calls C functions without glue code; the trampoline supports "up to 6 32-bit arguments, or up to 2 64-bit arguments"; callbacks marked `userdata`; `s2o` struct-to-object conversion; a `dlsym`-compatible symbol resolver. Built-ins: `print`, `load`, `die`, `JSON.parse`/`stringify`, `Object.create`, string `slice`/`at`/`indexOf`, `chr`, array `splice`, `mkstr`, `ffi`, `gc`, `s2o`.

**Semantics handling.** Strict-mode subset semantics; no closures; byte strings, not Unicode (`'ы'.length === 2`); no exceptions; no prototypes/classes/`this`/`new`. Garbage collection is implied by the `gc` builtin and the "under 1 KB RAM" claim; the README does not describe the algorithm. No `mJS` async/event loop.

**Limitations.** The subset exclusions above; no standard library; byte strings; GPLv2/commercial dual licence.

**Status and licence.** GPLv2 or commercial. Latest commit 2026-11-30 (commit feed); 613 commits; no GitHub Releases listed.

**Sources.** https://github.com/cesanta/mjs · https://github.com/cesanta/mjs/commits/master.atom

---

### 3.19 Elk — Cesanta

**What it is and who maintains it.** Elk is "A low footprint JavaScript engine for embedded systems" from Cesanta: firmware written in C/C++ can be extended with JavaScript. "Small footprint: about 20KB on flash/disk, about 100 bytes RAM for core VM." 1.9k stars, 136 commits, latest commit 2026-03-18. Licence: "Dual license: AGPLv3 or commercial."

**Coverage (README).** "implements a small but usable subset of ES6." Supported: standard operators, `typeof`, `for`, `if/else`, ternary, `let`, function expressions, objects. Not supported: `!=`/`==` (use `!==`/`===`), computed member access `a[b]`, `**`, `var`, `const`, `do`, `switch`, `while`, arrow functions, arrays, closures, prototypes, `this`, `new`, `delete`, and standard built-ins (`Date`, `RegExp`, `String`, `Number`, etc.). Strings are byte chunks, not Unicode (`'Київ'.length === 8`); every statement needs a semicolon.

**How it works.** "No bytecode. Interprets JS code directly." Parses and evaluates on the fly. "Zero dependencies. Builds cleanly by ISO C or ISO C++ compilers" — copy `elk.c` and `elk.h`. "Does not use malloc. Operates with a given memory buffer only." GC is mark-and-sweep run before every top-level statement; `js_eval()` results are valid only until the next call. Runtime costs listed: empty object 8 bytes, property 16 bytes, string 4 bytes + length, roughly 200 bytes C stack per nested expression; minimum JS heap about 100 bytes. Build-time knobs: `JS_EXPR_MAX` (default 20 tokens per expression), `JS_DUMP`.

**Embedding model (README).** `js_create(buf, len)` initialises the engine in a caller-supplied buffer; `js_eval(js, code, len)` runs code; `js_str()`; `js_glob()`. Constructors: `js_mkundef`, `js_mknull`, `js_mktrue`, `js_mkfalse`, `js_mkstr`, `js_mknum`, `js_mkerr`, `js_mkfun`, `js_mkobj`, `js_set()`. Extraction: `js_type()`, `js_getnum()`, `js_getbool()`, `js_getstr()`. Helpers: `js_chkargs()`, `js_setmaxcss()`, `js_stats()`, `js_dump()`. C functions are imported with `js_mkfun` + `js_set`.

**Limitations.** The subset exclusions above (no closures, arrays, prototypes, `this`, `new`); byte strings; semicolon requirement; no standard library; no `malloc` (fixed caller buffer); AGPLv3/commercial licensing.

**Status and licence.** AGPLv3 or commercial. Latest commit 2026-03-18 (commit feed); 1.9k stars; no GitHub Releases listed.

**Sources.** https://github.com/cesanta/elk · https://github.com/cesanta/elk/commits/master.atom

---

### 3.20 V7 — Cesanta

**What it is and who maintains it.** V7 is Cesanta's earlier embedded engine: "V7 is the smallest JavaScript engine written in C"; "V7 implements JavaScript 5.1". It is distributed as two files (`v7.h`, `v7.c`), "ISO C and ISO C++ compliant", with a "Simple and intuitive C/C++ API", a compiled static size of roughly 40–120 KB, and initialisation RAM of about 800 bytes with the freeze feature (15 KB without). It is **deprecated**: "NOTE: this project is deprecated in favor of https://github.com/cesanta/mjs". Licence: dual commercial and GNU GPL v.2. About 1.4k stars, 1,913 commits; last commit 2020-11-30.

**Coverage and semantics.** ES5.1; standard ES5 semantics for an interpreter/bytecode engine. The frozen-ROM feature reduces startup RAM. No ES2015+ features are claimed.

**Status.** Deprecated; last commit 2020-11-30; no releases listed.

**Sources.** https://github.com/cesanta/v7 · https://github.com/cesanta/v7/commits/master.atom

---

### 3.21 Espruino

**What it is and who maintains it.** Espruino is a JavaScript interpreter for microcontrollers ("as little as 128kB Flash and 8kB RAM") produced by Pur3 Ltd; the software is MPLv2. It powers the Espruino boards, includes a REPL and web IDE, and is tied to hardware ports: board definitions live in `boards/*.py`, processor-specific code in `targets/ARCH`, libraries in `libs/`, and `src/jshardware.h` "is effectively a simple abstraction layer for SPI/I2C/etc". Latest release `RELEASE_2V29` (2026-02-24).

**Coverage (Espruino "Feature List" page).** "Espruino implements a large amount of the ES5 spec with parts of the ES6 spec where it is useful in an embedded environment." Implemented (with firmware versions where listed): arrow functions (`1v88`), template literals (`1v88`), classes/class inheritance/statics (`1v96`), promises (`1v86`), typed arrays, regular expressions (`1v95`, limited: assertions beyond `^`/`$` and numeric quantifiers such as `x{3}` are unsupported), `let`/`const` (`const` is "parsed but treated like `var` in earlier FW"), accessors (`2v00`), `Object.assign`, `Array.includes` (`2v05`), `padStart`/`padEnd` (`2v08`), `Object.values`/`entries` (`2v14`), `Object.fromEntries` (`2v17`), nullish coalescing (`2v14`), numeric separators (`2v14`), `Object.create`/`defineProperty`, `JSON`, `bind`, array iteration methods. Not implemented: generators, modules (`import`/`export`), iterators, symbols, `Map`/`Set`/`WeakMap`/`WeakSet`, rest/spread, default parameters, destructuring, async functions/generators, BigInt, Proxy/Reflection, `Array.flat`/`flatMap`, `Promise.finally`, exponentiation, strict mode, function hoisting, `with`, labels. `Array.sort()` uses quicksort.

**How it works / semantics.** "Espruino is an interpreter" with a REPL ("The REPL gives you instant feedback to view, debug and modify your program while it is running"). It is not a JIT compiler. The README documents no general embedding API: integration is by adding `jswrap_*.c/h` files and porting to boards; memory model details are on the separate "Internals" page (not fetched for this review). The feature page's "Official" marker means support on boards with enough memory.

**Limitations.** The gaps above; hardware-coupled; no strict mode; limited regexp; no ES modules; no async/await.

**Status and licence.** MPLv2. Latest release `RELEASE_2V29` (2026-02-24); earlier releases RELEASE_2V28 (2025-11-05), RELEASE_2V27 (2025-06-06); repo active.

**Sources.** https://github.com/espruino/Espruino · https://www.espruino.com/ · https://www.espruino.com/Features · https://github.com/espruino/Espruino/releases.atom

---

### 3.22 Moddable XS

**What it is and who maintains it.** XS is "the XS JavaScript engine at the center of the Moddable SDK"; it includes "its compiler and linker, and the test262 execution shell". The SDK is maintained by Moddable Tech, Inc. (README: "Copyright 2017-2026 Moddable Tech, Inc."), targets constrained microcontrollers, and is programmed mainly in JavaScript with C ("There is no C++"). The README claims support for "the 2026 JavaScript language standard" with "better than 99% conformance" and warns that microcontroller constraints may limit which features can be combined in one project. Dev tools: `xsbug` (source-level debugger) and `xsdb` (CLI debugger). Latest release: **Moddable SDK 10.5.0 on 2026-12-10**; the README header says "Version 10.5 / Revised: December 9, 2026". Licensing: "provided under a combination of licenses" including GPL 3.0, LGPL 3.0, Apache 2.0 and Creative Commons Attribution 4.0, with a commercial licensing option; the pages fetched do not break out an XS-specific licence.

**Embedding model (from `documentation/xs/XS in C.md`).**
- *Machine*: `xsCreateMachine(&creation, name, context)` "Returns a machine if successful, otherwise `NULL`"; `xsDeleteMachine` runs host-object destructors and frees machine memory. `xsCreation` configures chunk, heap, stack, key sizes, optional total-memory limit (`staticSize`) and native stack size. Per-machine host state: `xsSetContext`/`xsGetContext`.
- *Threads*: "A single machine does not support multiple threads"; "create one XS runtime machine for each thread". Outside callbacks only a few APIs take an explicit machine (`xsCreateMachine`, `xsDeleteMachine`, context functions, `xsBeginHost`/`xsEndHost`); "Use the `xsBeginHost` macro to establish a new stack frame and the `xsEndHost` macro to remove it." Callbacks must name their machine parameter `the`.
- *Callbacks*: `typedef void (*xsCallback)(xsMachine* the)`. "The stack contains its argument slots, its `this` slot, and its result slot, but no variable slots." Reserve variable slots with `xsVars` or `xsmcVars`. Accessors: `xsArgc`, `xsArg(i)`, `xsThis`, `xsResult`, `xsVarc`, `xsVar(i)`. "Whatever is in the result slot at the end of the callback execution is returned to scripts"; an initially undefined result distinguishes a normal call from a constructor call.
- *Values*: opaque `xsSlot` records with eleven types: undefined, null, boolean, integer, number, string, stringx, symbol, bigint, bigintx, and reference. Reference slots are indirect (`xsReference`, `xsToReference`). Direct slots are converted with `xsToBoolean`, `xsToInteger`, `xsToNumber`, `xsToString`, etc. Two equivalent macro families: `xs*` (easier) and `xsmc*` ("can generate smaller binary code at the expense of being more difficult to use"); do not include both headers.
- *Globals and calls*: globals are properties of `xsGlobal`; properties are accessed by `xsID("foo")` or compiler-generated identifiers with `xsGet`/`xsSet`, `xsDefine`, `xsDelete`, `xsGetAt` variants. Calls: `xsCall0`–`xsCall7`, `xsmcCall`, `xsCallFunctionN`; constructors: `xsNew0`–`xsNew7`, `xsNewFunctionN`.
- *Host functions/objects*: "A host function is a special kind of function, one whose implementation is in C rather than ECMAScript" — `xsNewHostFunction(callback, length)`, `xsNewHostConstructor(callback, length, prototype)`. "A host object is a special kind of object with data that can be directly accessed only in C" — `xsNewHostObject(destructor)`, `xsNewHostInstance(prototype)`, `xsGetHostData`/`xsSetHostData`, `xsGetHostChunk`/`xsSetHostChunk`, `xsSetHostDestructor`. An object holds host data or a host chunk, "never both"; host chunks are relocatable by the GC.
- *Exceptions*: `xsTry`/`xsCatch`, `xsThrow`, `xsException`; helpers `xsTypeError`, `xsRangeError`, `xsURIError`, etc.
- *Garbage collection*: mark-and-sweep, automatic: "When the XS runtime needs to allocate slots and there is not enough memory, it automatically deletes unused slots." `xsCollectGarbage` forces collection; `xsEnableGarbageCollection` toggles it; slots stored outside GC-managed memory need `xsRemember`/`xsForget` (the GC scans their chain) and `xsAccess` reads them back; host chunk pointers may be invalidated when the GC compacts memory.

**Limitations and known issues.** One thread per machine; the `the` callback naming convention; explicit variable-slot reservation; `xs.h`/`xsmc.h` cannot be mixed; transient string/ArrayBuffer pointers; movable host-chunk pointers; host data and host chunk are mutually exclusive; microcontroller memory limits may restrict which standard features can be combined; the page fetched does not document `xsEval` or module APIs such as `xsHostModule`.

**Status and licence.** Moddable SDK 10.5.0 (2026-12-10); licences as above.

**Sources.** https://github.com/Moddable-OpenSource/moddable · https://github.com/Moddable-OpenSource/moddable/releases · https://github.com/Moddable-OpenSource/moddable/releases.atom · https://github.com/Moddable-OpenSource/moddable/blob/public/documentation/xs/XS%20in%20C.md

---

### 3.23 LibJS (SerenityOS and Ladybird)

**What it is.** LibJS is the JavaScript engine library of SerenityOS: the directory listing shows `AST`, `Lexer`, `Parser`, `Bytecode/`, `Runtime/`, `Heap/`, module files (`Module`, `CyclicModule`, `SourceTextModule`, `SyntheticModule`), `Console`, `Tests/`, and `Contrib/Test262`. It is written in C++ and licensed BSD-2-Clause (SerenityOS `LICENSE`). SerenityOS is very active (latest commit 2026-12-19). The Ladybird browser repository also carries `Libraries/LibJS` (with `ABI`, `Flap`, `Heap`, `Interpreter`, `JIT`, `Parser/Rust`, `Runtime`, `Rust` directories); the page fetched does not state the provenance, though Ladybird was forked from SerenityOS **[inference]**.

**Embedding model and coverage.** No README, ECMAScript edition claim, Test262 result or embedding guide is present in the directory listing, and no stable public embedding API was verified. LibJS is best described as an engine internal to the SerenityOS and Ladybird browser projects rather than a packaged embeddable library **[inference from repository structure]**. API details (e.g. `JS::Realm`, `JS::Interpreter`) were not verified in this review.

**Status and licence.** BSD-2-Clause; SerenityOS `main` latest commit 2026-12-19.

**Sources.** https://github.com/SerenityOS/serenity/tree/master/Userland/Libraries/LibJS · https://raw.githubusercontent.com/SerenityOS/serenity/master/LICENSE · https://github.com/SerenityOS/serenity/commits/master.atom · https://github.com/LadybirdBrowser/ladybird/tree/master/Libraries/LibJS

---

### 3.24 tiny-js

**What it is.** tiny-js is an "extremely simple (~2000 line) JavaScript interpreter" for embedding in C++ applications ("no dependencies other than normal C++ libraries"), by `gfwilliams` (Gordon Williams, also the Espruino author). The README says it is "not designed to be fast or full-featured" — its purpose is "scripting simple behavior and loading/saving settings". MIT; 585 stars, 94 forks; 51 commits on `master`; latest commit 2026-02-24.

**How it works and coverage.** "Recursive Descent Parser" requiring no parser generator; "does not compile to intermediate code — it executes directly from source code" (quick for infrequent execution, "slow for loops"). Supported: variables, arrays and structures, JSON parsing/output, functions, calling C/C++ code from JavaScript, objects with inheritance (the README says this is "not fully implemented"). "I make absolutely no guarantees that this is compliant to JavaScript/EcmaScript standard. In fact I am sure it isn't." Memory: variables, arrays and objects use a "linked list tree structure" (simple but slow with large structures). A separate `42tiny-js` branch is described as more full-featured. Source files include `TinyJS.h`, `TinyJS.cpp`, `TinyJS_Functions.cpp`.

**Embedding model.** Designed for C++ inclusion and "Calling C/C++ code from JavaScript"; the README lists no API details. No GC description was fetched.

**Status and licence.** MIT; latest commit 2026-02-24; 585 stars.

**Sources.** https://github.com/gfwilliams/tiny-js · https://github.com/gfwilliams/tiny-js/commits/master.atom

---

### 3.25 TypeScript-first compilers that also take JavaScript

These projects are TypeScript-first (TypeScript is a typed superset of JavaScript) but their READMEs say they accept plain JavaScript as well or compile TypeScript/JavaScript together. They are the most active group in 2026, so each gets a compact full entry.

#### 3.25.1 Perry (PerryTS)

- **What:** "A native TypeScript/JavaScript compiler written in Rust." The PerryTS organization's README says "Write TypeScript. Ship native. Everywhere." MIT; 5.3k stars, 191 forks, 19,871 commits; latest commit 2026-12-20; no GitHub Releases listed.
- **How:** "SWC parses your code, LLVM compiles it to machine code." Output is ahead-of-time native code. "No runtime at all. Just a binary" — qualified: "a program that only prints constants links no runtime at all", while "Once a program uses the runtime (loops over values, JSON, async), expect a few MB stripped" (about 5.5 MB on macOS arm64). Runtime includes a "generational GC", "escape analysis, scalar replacement", and statically linked native implementations of databases, WebSockets, notifications, etc.
- **Coverage (project claims):** TypeScript and "Plain JavaScript compiles too"; npm packages and ES modules supported; claims roughly "97% pass rate on Node's test suite across 53 `node:*` modules" and around 50 popular npm packages (Fastify, Express, mysql2, pg, ioredis, ws, bcrypt, jsonwebtoken). Native implementations claimed for `fs`, `http`/`http2`, `net`/`tls`, `crypto`, `stream`, `child_process`, `worker_threads`, `fetch`, plus web globals. Targets: macOS, iOS/iPadOS/visionOS/tvOS/watchOS, Android/Wear OS, Windows, Linux, and Web/WASM (`--target web`, requiring recent browsers). Multithreading uses `parallelMap`, `parallelFilter`, `spawn`; "the compiler rejects shared mutable state, so data races don't compile."
- **Semantics:** no details of value representation were on the page fetched; GC is generational; unsupported features are on separate pages not fetched.
- **Usage:** `npm install -g @perryts/perry` (also Homebrew, winget, APT, Scoop, install script);

  ```sh
  perry init my-app && cd my-app
  perry run .
  perry compile src/main.ts -o myapp
  ./myapp
  ```

  `perry doctor` checks the setup; platform flags include `--target ios`, `--target android`, `--target web`.
- **Limitations:** the README publishes wins *and* losses versus Node.js/Bun (losses include method dispatch, binary trees, prime sieve, 500k-record JSON processing); features/limitations pages not fetched; no GitHub Releases listed.
- **Sources:** https://github.com/PerryTS/perry · https://github.com/PerryTS/perry/commits/main.atom

#### 3.25.2 oseo

- **What:** An "ahead-of-time JavaScript/TypeScript engine" by `dahlia` (33 stars, 2,134 commits, latest commit 2026-12-18, "early and under active development"). Licence: GPL-3.0-or-later for the Oseo-authored compiler and CLI; MIT for the Oseo-authored runtime/support in compiled programs.
- **How:** "compiles every function to native code ahead of time" using annotations as guarded hints; "No interpreter, no JIT, no deoptimization." Each function has a generic path implementing the language profile's semantics plus specialized paths where runtime guards are cheap; a failed guard branches into the already-compiled generic path. "TypeScript annotations and JS JSDoc types only select specializations; Oseo does not type-check" and assumptions remain runtime-guarded. Native targets: Linux/AMD64 and macOS/AArch64 (Linux/AArch64 is a compile-link and inspection target). The standalone CLI includes Node.js and "fetches pinned Zig on the first native build"; resulting programs need neither.
- **Coverage:** "an explicit language profile rather than the whole of ECMA-262" — "ECMAScript 2026 with Annex B"; "does not yet claim conformance to any edition." Coverage details are in separate language-profile and test262 docs (not fetched).
- **Usage:** not verified (CLI syntax not on the README page fetched).
- **Sources:** https://github.com/dahlia/oseo · https://github.com/dahlia/oseo/commits/main.atom

#### 3.25.3 TypeScriptCompiler (`tslang`) — ASDAlexander77

- **What:** "A native ahead-of-time (AOT) and JIT compiler for TypeScript, built on LLVM/MLIR." MIT; 784 stars, 42 forks, 1,306 commits; latest commit 2026-12-20; releases exist (the README points to Releases and Compiler Explorer) but no release dates were visible on the page fetched.
- **How:** "It compiles `.ts` files directly to native executables, shared libraries and WebAssembly" and "run[s] them on the fly via a built-in JIT." No C-output stage; C/C++ appears for interop (`tsbindgen` bindings, `@cpp`, mixed C++/TypeScript CMake projects). Targets: Windows, Linux, Android (`arm64-v8a`, `armeabi-v7a`, `x86_64`), WebAssembly (`wasm32`, `wasm64`).
- **Memory:** four heap modes: `-mm=gc` ("garbage collection (Boehm)", the default), `-mm=rc` (reference counting; "does not collect reference cycles"), `-mm=none` ("nothing is ever freed"), `-mm=own` ("single ownership inferred at compile time, like Rust's borrow checker"; "in development").
- **Coverage:** the README lists classes, `switch`, interfaces, closures, arrays, `f16` arrays, JSX in `.tsx`, C/C++ bindings, `@cpp` classes, a Visual Studio build customization, and an external JavaScript built-in-objects library; also `@gpu`/`@kernel` functions for NVIDIA/AMD/Intel GPUs and Intel NPU graphs. No complete syntax/API compatibility matrix is given; it links `TSLANG_ISSUES.md` and roadmap docs (not fetched).
- **Usage:** `tslang hello.ts` (JIT), `tslang --emit=exe hello.ts`, `tslang --new Test1`, `tslang --cmake Test1`; on Linux, executable builds require `--relocation-model=pic`.
- **Limitations:** no compatibility matrix; `-mm=rc` leaks cycles; `-mm=own` in development; GPU/NPU vendor-specific.
- **Sources:** https://github.com/ASDAlexander77/TypeScriptCompiler · https://github.com/ASDAlexander77/TypeScriptCompiler/commits/main.atom

#### 3.25.4 TypeScript2Cxx — ASDAlexander77

- **What:** "TypeScript to C++" transpiler: compiles "TypeScript source into readable, dependency-light C++20", emitting one `.h` and `.cpp` pair per module. MIT (README); 713 stars, 41 forks, 1,016 commits; latest commit 2026-09-15; no releases listed.
- **How:** The compiler runs on Node.js and reads source files or `tsconfig.json`; generated code links against **`cpplib`**, "a small header-only runtime that reproduces JavaScript semantics in C++". `cpplib` supplies `any`, `string`, `number`, `object`, and `array`, plus closures, prototype-style classes, and "JS-flavored operators (`==`, `+`, truthiness, `undefined`/`null`)". String interpolation and concatenation compile into string expressions using an `_S` suffix on literals. No parser details or memory-management/GC description were on the page fetched.
- **Usage:** requires Node.js and a C++20 compiler (Visual Studio 2022/2026 or Clang 21.x): `npm install`, `npm run build`, `node __out\main.js test.ts`, then compile the generated files with `cl` or `clang++`. Options: `-watch`, `-suppressOutput`, `-run_on_compile`; with no input files it reads `tsconfig.json`. `npm test` runs TypeScript compiler unit tests; `test/` has a C++ runtime suite with MSVC and Clang batch scripts.
- **Limitations:** no explicit compatibility list; no GC documentation; Windows-centric tooling (Visual Studio batch scripts).
- **Sources:** https://github.com/ASDAlexander77/TypeScript2Cxx · https://github.com/ASDAlexander77/TypeScript2Cxx/commits/master.atom

#### 3.25.5 geatsc (geastack/compiler)

- **What:** "geatsc compiles TypeScript ahead of time to C++"; "The output contains no JavaScript engine or interpreter." Compiler and linked runtime are Apache-2.0; embedded board support (`targets`, `@geastack/chips`) is GPL-3.0-only; the Xbox target is proprietary/commercial. 64 stars, 9 forks, 436 commits; latest commit 2026-12-20; no releases listed.
- **How:** Input is ordinary TypeScript checked by the TypeScript compiler. "Types drive native representations: classes become structs, numbers become native numeric types", and typed arrays, maps and records become typed containers. Pipeline: semantics → plugins → representation → projection/conversion → preflight → typed IR → C++ emission. Rules: "No boxing" for statically typed values; "Fail closed" on guards. Plugins add Gea components/JSX, Apple SDK bindings, and Node.js compatibility (`node:http`, HTTP frameworks); `compile-module-graph` accepts Vite module graphs. `--dynamic-fallback` permits boxed runtime dispatch for some dynamic features, still without a JS engine.
- **Limitations:** statically typed TypeScript subset; dynamic features need `--dynamic-fallback` or are refused; embedded/Xbox licensing restrictions.
- **Sources:** https://github.com/geastack/compiler · https://github.com/geastack/compiler/commits/main.atom

#### 3.25.6 Smaller or dormant TypeScript-to-C/C++ projects

- **tscc** (`sebbekarlsson/tscc`) — "Typescript to C compiler". Supported per README: function definitions, data types (string, number, null, void, undefined), arrays ("sort of"), function calls, if/else, while loops, static string concatenation, automatic `#include` injection, comparisons, null/undefined values, classes with methods and member variables, `console.log`. Known issues: for loops do not work, comments do not work, floating point numbers are "malformed". Last commit 2019-05-21; no licence file found. Source: https://github.com/sebbekarlsson/tscc
- **ts-llvm** (`emillaine/ts-llvm`) — abandoned TypeScript-to-LLVM compiler (GitHub API search description); MIT per the same search result; last commit 2019-08-05. Source: https://github.com/emillaine/ts-llvm
- **tplusplus** (`RickaPrincy/tplusplus`) — "Little Transpiler: TypeScript to C++": parses TypeScript-like code into an AST and emits C++; supports 7 AST node kinds (`ProgramNode`, string/numeric literals, identifier, `FunctionDeclarationNode`, `BinaryExpressionNode`, `ReturnStatementNode`). 2 stars, 12 commits, last commit 2025-04-04, no licence visible. Source: https://github.com/RickaPrincy/tplusplus

---

### 3.26 Dormant and toy JavaScript → C/C++ projects

- **fabiosantoscode/js2cpp** — "A toy js -> c++ compiler written in coffeescript. Uses escodegen to write c++ and tern to figure out types." Targets C++14 with `g++`; relies on `dumbjs` as a frontend ("closure simulation, main-ification ... function de-nesting"); `console.log` works via a `Console` class. README: "doesn't have a garbage collector yet. But it is usable and can run some JavaScript code as is!" Roadmap aims at "at least 80% of the parts of javascript you use every day" (GC, promises, boxed types, JSON, classes, CommonJS). WTFPL; 113 stars, 152 commits; last commit 2019-01-06. Source: https://github.com/fabiosantoscode/js2cpp
- **raphamorim/js2c** — "[WIP] Transform JavaScript into ANSI C"; 14 stars; last push 2017-01-11; no licence stated. Source: https://github.com/raphamorim/js2c
- **ammer/js2c** — "A tool to transform javascript to C"; 5 stars; last push 2016-04-18; no licence stated. Source: https://github.com/ammer/js2c

(These three are included for completeness because they appear in searches for "JavaScript to C compiler"; none is usable for real programs.)

---

### 3.27 Bindings and wrappers (brief)

Other host languages wrap the engines above; the sibling documents cover those host languages in depth. The four entries that surfaced most often in this research:

- **rusty_v8** (`denoland/rusty_v8`) — "Rust bindings for the V8 JavaScript engine", built "to support the Deno project"; bindings closely mirror V8's C++ API, with prebuilt static libraries by default. MIT; 4.1k stars; latest commit 2026-12-08. Source: https://github.com/denoland/rusty_v8
- **rquickjs** (`DelSkayn/rquickjs`) — "high-level, safe bindings to the QuickJS-NG JavaScript engine" with async integration, data conversion, custom allocators, module resolvers/loaders, bytecode embedding, deferred calls, ES6 class support; README calls it "feature complete, mostly stable and ready to use". MIT; ~1.1k stars; latest commit 2026-12-14. Source: https://github.com/DelSkayn/rquickjs
- **PythonMonkey** (`Distributive-Network/PythonMonkey`) — embeds Mozilla's SpiderMonkey in CPython with bidirectional interop (data coercion, shared buffers for typed arrays and strings, CommonJS modules, Python-backed JS host APIs); maintained by Distributive; 976 stars; MVP September 2024; latest commit 2026-12-08; licence type not identified on the page fetched. Source: https://github.com/Distributive-Network/PythonMonkey
- **jescx** (`ijustlovemath/jescx`) — "A simple project showing how to call JavaScript code from C/C++ using QuickJS and esbuild": bundle with esbuild, patch for QuickJS, convert to an object file with `ld -r -b binary`, link into the binary; Linux only. MIT; 16 stars; 9 commits; last commit 2022-11-29. Source: https://github.com/ijustlovemath/jescx

---

## 4. Gaps and observations

### 4.1 What no implementation does well

1. **Full ECMAScript semantics as standalone, readable C/C++ source.** No project emits self-contained C or C++ that implements the ECMAScript 2025+ language without shipping a runtime. The full-language AOT compilers (Static Hermes, Porffor, oseo, Perry) all link a substantial runtime (garbage collector, built-ins, Promise machinery, often an interpreter for `eval`); the source-to-source converters that produce standalone C/C++ (ts2c, Nerd, jsxx, jspp, JS-CMP) cover subsets. Static Hermes's C output is compiler-internal IR in C syntax that depends on Hermes runtime libraries, not portable C.
2. **Dynamic code.** `eval`, `new Function`, and `node:vm` defeat ahead-of-time compilation. Static Hermes keeps an embedded interpreter (and `eval` sees only globals); Porffor only accepts code strings known at build time; the source-to-source converters simply do not support `eval` (ts2c lists it as unsupported; jsxx does not discuss it). `with` is likewise unsupported in ts2c and not claimed elsewhere.
3. **Value semantics of JavaScript numbers and strings.** ts2c uses `int16_t` and has no floats; mJS and Elk use byte strings (`'ы'.length === 2`, `'Київ'.length === 8`); MuJS uses NUL-terminated CESU-8 so strings cannot contain `\0`; ts2c's `charCodeAt` handles only 1–2 byte UTF-8. ECMAScript strings are sequences of UTF-16 code units that may contain lone surrogates; JS numbers are IEEE-754 doubles with a distinct `-0`, `NaN` payloads, and 32-bit integer wrap-around in bitwise operators. Only the engine-backed compilers (Static Hermes, Porffor, scriptc, Perry, tslang, TypeScript2Cxx's `cpplib`) attempt IEEE doubles; the C/C++ transpilers simplify.
4. **Garbage collection and cycles.** JavaScript requires tracing/cycle-collecting GC; C and C++ do not provide one. Outputs either leak cycles (jsxx's `shared_ptr`), rely on manual `malloc`/`free` (ts2c), or ship a GC/RC runtime (Static Hermes/Hermes GC, Porffor runtime, scriptc's RC + cycle collector, Perry's generational GC, tslang's Boehm/RC/own modes, jspp's `libjspp.a`). No converter integrates with the host's ownership model (e.g. `std::shared_ptr`, intrusive refcounts, or a host GC) in a way that is documented.
5. **Exceptions across the C boundary.** C has no exceptions: MuJS uses `longjmp`/`setjmp` (and aborts on unprotected errors), ts2c caps `try` nesting at 10, jsxx's exception support was partial because WASI-SDK lacked C++ exceptions, and C++ output must decide between throwing C++ exceptions through generated code (unsafe across C frames) and error-code plumbing.
6. **Event loop, promises and microtasks.** ECMAScript's job/microtask ordering is observable. Only the runtime-backed compilers model it, and even Static Hermes documents microtask-timing differences in its Promise polyfill. jspp uses C++20 coroutines for `async`/`await` and generators; jsxx used coroutines for generators but not async; Porffor lists async functions as partial; ts2c/Nerd/js2cpp have no event loop.
7. **`this`, closures, hoisting and Annex B.** jsxx passes `thisArg` explicitly to every function; ts2c supports `this` only partially (global `this` unsupported); jspp reserves identifiers because generated code uses C++ keywords; Static Hermes documents deliberate deviations in loose-mode `arguments`, block-level function hoisting and `Function.prototype.toString`.
8. **Debugging and diagnostics.** Porffor: "No stack frames: `Error.stack` contains only the message" and `Function.prototype.toString` returns `[native code]`. Static Hermes's `Function.prototype.toString` returns a synthesized declaration with `[bytecode]`. A converter's generated C/C++ has no source mapping to the original JavaScript out of the box.

### 4.2 Common failure modes (observed across projects)

- **Type-driven subsets silently exclude untyped code.** scriptc, Perry, tslang, TypeScript2Cxx, geatsc and ts2c all rely on types or a restricted syntax; scriptc ships a `coverage` command because how much of a real program compiles is program-dependent. jsxx deferred typing to the C++ compiler and produced a runtime where every operator is a chain of type checks — its author's "dead end".
- **Property access by string lookup.** jsxx stores objects as ordered key/value vectors and looks methods up by string, preventing inlining and dead-code elimination.
- **Abandonment or archive.** js2cpp (2019), js2c (2016/2017), Nerd (2022), jsxx (archived 2026-12-18), tscc (2019), ts-llvm (2019), V7 (deprecated, 2020). Several of the remaining converters have very small communities (JS-CMP 27 stars, jspp 2 stars, oseo 33 stars, geatsc 64 stars, jescx 16 stars).
- **Misleading names.** "js2c" is mostly used for build tools that embed JavaScript *source* as C string arrays (e.g. Node.js's `tools/js2c.py`) or for toy projects; "JS to C" search results also return C-to-JS projects (Emscripten, Cheerp, TeaVM). "Compile to native" in the Node/Bun/Deno world usually means bundling an engine plus snapshot, not transpiling.
- **Bytecode-in-C is not transpilation.** QuickJS's `qjsc` output is a serialized bytecode array plus a `main()`; it is version-specific and explicitly unsafe for untrusted input. It is the most robust "JavaScript → C → binary" path, but it does not produce C that implements the program's logic.

### 4.3 What a new JavaScript → C++ converter would have to solve

1. **Pick the contract.** Either (a) *typed-subset compiler* (like scriptc/Perry/tslang): require TypeScript/Flow/JSDoc types, reject or box the rest, and specialise generics/unions; or (b) *full-language AOT compiler* (like Static Hermes/Porffor): accept arbitrary JS and ship a runtime (GC, built-ins, microtasks, `eval` fallback interpreter). The projects reviewed show that mixing the two without a "dynamic tier" either fails on real code or gives up performance.
2. **A precise value model**: NaN-boxed 64-bit values (jspp) or tagged unions (jsxx, scriptc's checked values), IEEE-754 doubles with `-0`/`NaN` semantics, `BigInt`, symbols, UTF-16 strings with lone surrogates, property keys and enumeration order, prototype chains, getters/setters, boxed primitives and `Symbol.toPrimitive`.
3. **A garbage collector compatible with C++ ownership**: cycle collection (RC + cycle collector as in scriptc or QuickJS), or a tracing GC with precise/relocatable roots, plus a story for C++ objects referenced from JS (JSI's `HostObject`, V8's `External`/internal fields, XS's host chunks, Duktape's heap pointers).
4. **Exceptions and unwinding** across the C++/JS boundary without corrupting C++ RAII (C++ exceptions or explicit error propagation; `longjmp` is hostile to C++ destructors).
5. **The event loop**: Promises, `async`/`await`, generators, `queueMicrotask`, timers, and observable microtask ordering, integrated with a host event loop; C++20 coroutines (jspp, jsxx) are the common implementation technique.
6. **`eval`/`new Function`/dynamic `require`**: an embedded interpreter or a documented, explicit refusal (Static Hermes embeds an interpreter; Porffor accepts only build-time-known strings).
7. **Conformance evidence**: test262 results and a per-feature coverage report. Only some projects publish this (Porffor's docs show per-feature Test262 percentages; JerryScript cites Test262 ES2020 conformance; Hermes documents deviations; Static Hermes and Porffor are the only compiler projects in this list that describe spec-level conformance). A new converter would need continuous test262 runs to be credible.
8. **Interop**: calling C/C++ from JS (Duktape's `duk_push_c_function`, QuickJS's `JS_NewCFunction`, XS host functions, JSI `HostFunction`, tslang `@cpp`, geatsc plugins) and exposing JS objects back to C++ safely.
9. **Build and debugging ergonomics**: a single deterministic toolchain (scriptc's LLVM 22 helper, Porffor's clang/cc default, Static Hermes's clang/Ninja build), source maps/stack traces, and incremental builds.

### 4.4 Additional observations

- **The TypeScript compiler front end is the common choice for typed-subset compilers.** scriptc uses the TypeScript parser and type checker; Perry uses SWC plus LLVM; tslang uses LLVM/MLIR with its own TypeScript front end; TypeScript2Cxx runs on Node.js; ts2c uses Kataw; jsxx and Perry use swc. Hermes uses its own parser; Porffor uses its own JS parser.
- **C is winning as the intermediate representation for full-language AOT.** Static Hermes (`shermes -emit-c`) and Porffor ("compiles JS to C") both emit C and rely on an existing C toolchain (clang/LLVM, emcc, Zig cc, tcc). This avoids writing a machine-code backend and enables Wasm targets "for free". scriptc, Perry and tslang go straight to LLVM IR/MLIR instead.
- **Maintenance reality:** the actively developed converters in December 2026 are Static Hermes (Meta), scriptc (Vercel Labs), Porffor, Perry, oseo, tslang, TypeScript2Cxx, geatsc, ts2c, and (to a lesser degree) JS-CMP and jspp. Everything else in the converter table is dormant or archived.
- **For C/C++ hosts, embedding beats translating.** The engines listed in §3.9–§3.24 are the production answer; among them QuickJS/QuickJS-NG (MIT, small, ES2025) and Duktape (ES5.1, tiny, stable) dominate the small-footprint space, V8/JavaScriptCore/SpiderMonkey/Hermes dominate the browser/mobile space, and XS/JerryScript/MuJS/mJS/Elk/Espruino cover microcontrollers.

---

## 5. Sources

All pages were fetched on 2026-12-20 (UTC). "Atom feed" entries are the repository's `commits/<branch>.atom`, `releases.atom` or `tags.atom` endpoints used to read exact commit/release/tag dates.

### 5.1 Converters and compilers (JavaScript/TypeScript → C/C++/native)

**Static Hermes / Hermes**
- https://github.com/facebook/hermes/tree/static_h — Static Hermes README: "It is not a separate engine; it is Hermes"; static typing "not ready for use"; build/run examples; MIT; commit/stars counts.
- https://github.com/facebook/hermes — default branch `static_h`; Hermes V1 naming; not archived.
- https://github.com/facebook/hermes/tags — newest tags `hermes-v260318099.0.9` (2026-11-25) through Oct–Nov 2026.
- https://github.com/facebook/hermes/releases — legacy release list; newest v0.13.0 for RN0.75.x.
- https://github.com/facebook/hermes/releases/tag/v0.13.0 — release date 2024-08-16.
- https://github.com/facebook/hermes/tree/static_h/doc — `doc/` file listing (Features.md, SpecIncompat.md, TypedLanguage.md, GenGC.md, Hades.md, JSI-related docs absent, etc.).
- https://raw.githubusercontent.com/facebook/hermes/static_h/doc/Features.md — supported language/library features, async-generator flag, deviations, Promise polyfill notes, Function.prototype.toString.
- https://raw.githubusercontent.com/facebook/hermes/static_h/doc/SpecIncompat.md — deliberate spec deviations.
- https://raw.githubusercontent.com/facebook/hermes/static_h/doc/TypedLanguage.md — typed-language status and type system.
- https://raw.githubusercontent.com/facebook/hermes/static_h/doc/BuildingAndRunning.md — standalone compiler/VM build doc (no `shermes` flag list found by grep).
- https://raw.githubusercontent.com/facebook/hermes/static_h/doc/blog/2024-12-23-compiling-javascript-to-wasm.md — "compiles the full JavaScript language to native code", Clang/LLVM, `shermes ... to demo.c`, embedded interpreter for `eval`, native compilation "still considered experimental".
- https://raw.githubusercontent.com/facebook/hermes/static_h/API/jsi/jsi/jsi.h — JSI classes/methods (Runtime, HostObject, evaluateJavaScript, drainMicrotasks, global, createObject, createFunctionFromHostFunction, get/setProperty, etc.).
- https://devongovett.me/blog/static-hermes.html — `shermes -O -c -exported-unit=less`, `-emit-c`, linking with Hermes libraries, "Hermes doesn't support Node modules", article dated 12/29/2025.

**Porffor**
- https://github.com/CanadaHonk/porffor — README summary, stars, licence, commits, `porf` example.
- https://raw.githubusercontent.com/CanadaHonk/porffor/main/README.md — "100% AOT compiled JS engine/runtime", "compiles JS to C (with an IR inbetween)", versioning.
- https://github.com/CanadaHonk/porffor/tree/main — top-level folders, compiler/runtime/test262/selfhost.
- https://github.com/CanadaHonk/porffor/tree/main/compiler — compiler file listing (`parse.js`, `semantic.js`, `ir.js`, `codegen.js`, `types.js`, `typescript.js`, ...).
- https://raw.githubusercontent.com/CanadaHonk/porffor/main/compiler/index.js — C compiler selection: clang if installed else cc; `zig cc` for `--musl`; tcc handling.
- https://porffor.dev/ — site claims (alpha, "compiles through C", 76.8% npm packages, 96.8% Effect suite, sizes).
- https://porffor.dev/docs — CLI, C compilers, compatibility (ES2015–ES2027), limitations, Node/web API coverage.
- https://github.com/CanadaHonk/porffor/commits/main.atom — latest commit 2026-12-15.

**scriptc**
- https://github.com/vercel-labs/scriptc — README, Apache-2.0, 6.9k stars, 12,087 commits, usage.
- https://scriptc.dev/ — documentation index and purpose statement.
- https://scriptc.dev/llms.txt — full docs bundle: CLI reference (`--backend <llvm>` "is the only backend and the default"), memory management (reference counting + cycle collector), contracts (`Acyclic`, `ProgramLifetime`, `SingleOwner`), regions, `--fail-on=dynamic`, dynamic tier.
- https://scriptc.dev/docs/how-it-works.md — pipeline diagram, TypeScript front end, typed IR, LLVM 22 helper, runtime packs, `comptime` via QuickJS.
- https://scriptc.dev/docs/limitations.md — supported subset, checked values, class-member rules, type-checking settings.
- https://raw.githubusercontent.com/vercel-labs/scriptc/main/LICENSE — Apache License 2.0.
- https://github.com/vercel-labs/scriptc/commits/main.atom — latest commit 2026-12-18.
- https://github.com/vercel-labs/scriptc/releases.atom — `green-canary` (2026-12-20), `green-main` (2026-12-18), `v0.6.0` (2026-12-15).

**Perry, oseo, TypeScriptCompiler, TypeScript2Cxx, geatsc, tscc, tplusplus, ts-llvm**
- https://github.com/PerryTS/perry — README (Rust, SWC + LLVM, runtime, Node test claims, targets, install/usage), MIT, 5.3k stars.
- https://github.com/PerryTS/perry/commits/main.atom — latest commit 2026-12-20.
- https://github.com/dahlia/oseo — README (AOT engine, guarded annotations, ES2026 Annex B profile, targets, GPL/MIT split, stars, commits).
- https://github.com/dahlia/oseo/commits/main.atom — latest commit 2026-12-18.
- https://github.com/ASDAlexander77/TypeScriptCompiler — README (LLVM/MLIR AOT+JIT, targets, memory modes, GPU/NPU, C++ interop, usage), MIT, 784 stars.
- https://github.com/ASDAlexander77/TypeScriptCompiler/commits/main.atom — latest commit 2026-12-20.
- https://github.com/ASDAlexander77/TypeScript2Cxx — README (C++20 output, cpplib runtime, Node-based compiler, usage), MIT per README, 713 stars.
- https://github.com/ASDAlexander77/TypeScript2Cxx/commits/master.atom — latest commit 2026-09-15.
- https://github.com/geastack/compiler — README (geatsc, pipeline, plugins, `--dynamic-fallback`, licences, stars).
- https://github.com/geastack/compiler/commits/main.atom — latest commit 2026-12-20.
- https://github.com/sebbekarlsson/tscc — README (supported features, known issues).
- https://raw.githubusercontent.com/sebbekarlsson/tscc/master/README.md — tscc supported/known issues text.
- https://github.com/sebbekarlsson/tscc/commits/master.atom — latest commit 2019-05-21.
- https://github.com/emillaine/ts-llvm — abandoned TS-to-LLVM repo (description/licence from GitHub search API result).
- https://github.com/RickaPrincy/tplusplus — README (AST node list, example, stars).
- https://github.com/RickaPrincy/tplusplus/commits/master.atom — latest commit 2025-04-04.
- https://api.github.com/search/repositories?q=javascript+aot+compiler+native&sort=stars&order=desc&per_page=30 — discovery of TypeScriptCompiler, ts-llvm, oseo, stator, aotjs, Turbo-Language.
- https://api.github.com/search/repositories?q=javascript+to+c%2B%2B+transpiler&sort=stars&order=desc&per_page=25 — discovery of JS-CMP, ts2c, etc.
- https://api.github.com/search/repositories?q=js2c&sort=stars&order=desc&per_page=30 — discovery of fabiosantoscode/js2cpp, raphamorim/js2c, ammer/js2c (descriptions, stars, pushed_at dates).
- https://api.github.com/search/repositories?q=javascript+to+c+compiler+in:name,description&sort=stars&order=desc&per_page=25 — discovery of TypeScriptCompiler and others.
- https://github.com/milahu/awesome-transpilers — discovery of jsxx, ts2c, TypeScript-to-C++ entries and last-updated hints.
- https://raw.githubusercontent.com/dbohdan/compilers-targeting-c/master/README.md — discovery list confirming NectarJS (target C), QuickJS (bytecode in C), ts2c entries.

**ts2c**
- https://github.com/andrei-markeev/ts2c — README summary, licence ISC, ~1.4k stars, commits.
- https://raw.githubusercontent.com/andrei-markeev/ts2c/master/README.md — status ("about 70% of ES3"), examples, targets, usage.
- https://raw.githubusercontent.com/andrei-markeev/ts2c/master/COVERAGE.md — per-feature coverage and partials.
- https://raw.githubusercontent.com/andrei-markeev/ts2c/master/package.json — version 3.0.0, `@andrei-markeev/kataw` dependency, ISC.
- https://github.com/andrei-markeev/kataw — Kataw parser/fork description.
- https://github.com/andrei-markeev/ts2c/commits/master.atom — latest commit 2026-12-10.

**JS-CMP**
- https://github.com/JS-CMP/JS-CMP — README, GPL-3.0, 27 stars, 653 commits, platforms.
- https://raw.githubusercontent.com/JS-CMP/JS-CMP/main/README.md — README text (pipeline statement, dependencies, usage, platform support).
- https://raw.githubusercontent.com/JS-CMP/JS-CMP/main/.gitmodules — Lexer, Doxygen-Theme, SyntaxSmith submodules.
- https://github.com/JS-CMP/JS-CMP/tree/main/src — `Builder.cpp`, `Options.cpp`.
- https://github.com/JS-CMP/JS-CMP/tree/main/docs — only `custom` subfolder.
- https://github.com/JS-CMP/JS-CMP/tree/main/lib — class, global, internals, types, utils directories.
- https://github.com/JS-CMP/JS-CMP/tree/main/includes — class, controlFlow, customOperators, global, internals, types, utils.
- https://github.com/JS-CMP/JS-CMP/tree/main/gonogo-review — BTP/Roadmap/review PDFs.
- https://github.com/JS-CMP/JS-CMP/commits/main.atom — latest commit 2026-02-02.
- https://github.com/JS-CMP/Lexer — lexer submodule: C++23 tokenizer, "Full support for ES5 syntax and semantics", conflicting licence metadata.
- https://github.com/SimonBandiera/SyntaxSmith — helper library created for JS-CMP lexing.

**jspp**
- https://github.com/ugo-studio/jspp — README summary, MIT, 2 stars, 374 commits.
- https://raw.githubusercontent.com/ugo-studio/jspp/main/README.md — architecture bullets, feature list, roadmap checkboxes, reserved keywords, usage.
- https://github.com/ugo-studio/jspp/commits/main.atom — latest commit 2026-03-21.

**jsxx**
- https://github.com/surma/jsxx — README, Apache-2.0, 189 stars, archived flag.
- https://github.com/surma/jsxx/commits/main.atom — last commit 2022-10-03.
- https://surma.dev/things/compile-js/ — author's architecture and semantics description, coverage, results, "dead end" conclusion.

**NectarJS / Nerd**
- https://github.com/NerdLang/nerd — README summary, MIT, 3.6k stars, 989 commits, targets, "80% of ES3".
- https://raw.githubusercontent.com/NerdLang/nerd/master/README.md — README text (GCC/Clang requirement, usage, benchmarks, ES3 support).
- https://github.com/NerdLang/nerd/tree/master — top-level folders including `compiler`, `lib`, `nerd_modules`.
- https://github.com/NerdLang/nerd/tree/master/compiler — `native`, `self` subdirectories.
- https://github.com/NerdLang/nerd/tree/master/compiler/native — `squel`, `nerdcore`, `env`, `compiler.js`.
- https://github.com/NerdLang/nerd/tree/master/compiler/native/squel — `js.cpp`, `std.cpp`, `wasm.cpp`, `arduino.cpp`.
- https://github.com/NerdLang/nerd/tree/master/compiler/native/nerdcore — `src`, `test`.
- https://github.com/NerdLang/nerd/tree/master/compiler/native/nerdcore/src — C++ runtime headers and `nerd.cpp`.
- https://raw.githubusercontent.com/NerdLang/nerd/master/compiler/native/compiler.js — compiler.js writes template/runtime files.
- https://github.com/NerdLang/nerd/commits/master.atom — latest commit 2022-12-30.
- https://github.com/InDIOS/nectarjs — fork, GPL-3.0, 870 commits, active-development claim.
- https://raw.githubusercontent.com/NectarJS/nectarjs/master/README.md — "NectarJS becomes Nerd", GCC/Clang instructions.
- https://nectar.js.org/ — site claims, 2020 copyright.

**Dormant/toy**
- https://github.com/fabiosantoscode/js2cpp — README, WTFPL, 113 stars.
- https://github.com/fabiosantoscode/js2cpp/commits/master.atom — latest commit 2019-01-06.
- https://github.com/raphamorim/js2c — description "[WIP] Transform JavaScript into ANSI C", 14 stars, pushed 2017-01-11 (via GitHub search API result).
- https://github.com/ammer/js2c — description "A tool to transform javascript to C", 5 stars, pushed 2016-04-18 (via GitHub search API result).

**QuickJS `qjsc`** — see 5.4 (QuickJS and QuickJS-NG).

### 5.2 Engines

**QuickJS / QuickJS-NG**
- https://bellard.org/quickjs/ — ES2025 support, Test262 claim, footprint, GC, release `quickjs-2026-06-04`, 42% speedup, bignum removal.
- https://bellard.org/quickjs/quickjs.html — qjsc options and behaviour, runtime/context model, C API, memory controls, value representation, `os.Worker` limits, GC details.
- https://github.com/quickjs-ng/quickjs — README, fork origin, maintainers, MIT, stars, build files.
- https://raw.githubusercontent.com/quickjs-ng/quickjs/master/README.md — README text.
- https://quickjs-ng.github.io/quickjs/ — project website ("site under construction", focus areas).
- https://github.com/quickjs-ng/quickjs/releases + releases.atom — v0.18.0 on 2026-11-01 and earlier 2026 releases.
- https://github.com/quickjs-ng/quickjs/releases/tag/v0.18.0 — release notes (async dynamic import, OOM exceptions).
- https://github.com/quickjs-ng/quickjs/commits/master.atom — latest commit 2026-12-18.
- https://github.com/bellard/quickjs/commits/master.atom — latest commit 2026-12-16.

**V8**
- https://v8.dev/docs/embed — isolate/context/handles/Persistent/External/TryCatch/GC/relocation, GN+Ninja monolith build, ICU data, V8 v13.1 sample.
- https://v8.dev/docs/ignition — Ignition interpreter description.
- https://v8.dev/blog/maglev — Ignition/Sparkplug/Maglev/TurboFan tier descriptions.
- https://raw.githubusercontent.com/v8/v8/main/include/v8-version.h — 16.2.0 candidate.
- https://chromiumdash.appspot.com/fetch_releases?channel=Stable&platform=Windows&num=3 — Chrome 159.0.8154.113 stable, timestamp 2026-12-17.

**SpiderMonkey**
- https://spidermonkey.dev/ — engine description, embedding in C++/Rust, Firefox/Servo, blog date May 2026.
- https://github.com/mozilla-spidermonkey/spidermonkey-embedding-examples — examples repo description, ESR branches.
- https://github.com/mozilla-spidermonkey/spidermonkey-embedding-examples/tree/esr115/docs — docs file listing (JSAPI Introduction, GC Rooting Guide, Garbage Collection, Value, Exceptions, Building, Migration).
- https://raw.githubusercontent.com/mozilla-spidermonkey/spidermonkey-embedding-examples/esr115/docs/JSAPI%20Introduction.md — JSContext, global object, JSNative, CallArgs, JS::Evaluate, JS_DefineFunctions, JS_ShutDown.
- https://raw.githubusercontent.com/mozilla/gecko-dev/master/toolkit/content/license.html — "Mozilla Public License 2.0".
- https://product-details.mozilla.org/1.0/firefox_versions.json — Firefox 162.0.1, LAST_RELEASE_DATE 2026-12-08.

**JavaScriptCore**
- https://github.com/WebKit/WebKit — repository.
- https://raw.githubusercontent.com/WebKit/WebKit/main/Source/JavaScriptCore/API/JSBase.h — JSEvaluateScript, JSCheckScriptSyntax, JSGarbageCollect, JSValueProtect note.
- https://raw.githubusercontent.com/WebKit/WebKit/main/Source/JavaScriptCore/API/JSContextRef.h — context/group functions.
- https://raw.githubusercontent.com/WebKit/WebKit/main/Source/JavaScriptCore/API/JSValueRef.h — kJSType values, typed-array types.
- https://raw.githubusercontent.com/WebKit/WebKit/main/Source/JavaScriptCore/API/JSObjectRef.h — JSClassDefinition callbacks.
- https://raw.githubusercontent.com/WebKit/WebKit/main/Source/JavaScriptCore/API/JSStringRef.h — JSStringRef functions.
- https://raw.githubusercontent.com/WebKit/WebKit/main/Source/JavaScriptCore/COPYING.LIB — LGPL text.
- https://github.com/WebKit/WebKit/commits/main.atom — latest commit 2026-12-20.

**ChakraCore**
- https://github.com/chakra-core/ChakraCore — README summary, MIT, platforms.
- https://raw.githubusercontent.com/chakra-core/ChakraCore/master/README.md — Microsoft support end date, community continuation, wiki links.
- https://github.com/chakra-core/ChakraCore/wiki/Embedding-ChakraCore — JsCreateRuntime/JsCreateContext/JsRunScript usage.
- https://github.com/chakra-core/ChakraCore/releases.atom — v1.11.24 on 2020-12-09.
- https://github.com/chakra-core/ChakraCore/commits/master.atom — latest commit 2026-02-19.

**Duktape**
- https://duktape.org/ — ES5.1 + partial ES2015/2016, features, footprint table, GC, API examples, MIT, "Stable".
- https://github.com/svaarala/duktape/releases.atom — v2.7.0 on 2022-02-18.
- https://github.com/svaarala/duktape/commits/master.atom — latest commit 2026-09-04.

**JerryScript**
- https://github.com/jerryscript-project/jerryscript — README: ES5.1 compliance, ES2025 70%, footprint, snapshot, C API docs, Apache-2.0, stars.
- https://github.com/jerryscript-project/jerryscript/releases + releases.atom — v3.0.0 on 2024-12-18.
- https://github.com/jerryscript-project/jerryscript/releases/tag/v3.0.0 — v3.0.0 notes (Test262 ES2020 84%, features).
- https://github.com/jerryscript-project/jerryscript/commits/master.atom — latest commit 2025-10-08.

**MuJS**
- https://mujs.com/ — description, Artifex, ISC, ES5.
- https://mujs.com/introduction.html — "MuJS implements ES5", ~15,000 lines, 180/260 kB, sandboxed default, bytecode interpreter.
- https://mujs.com/reference.html — API (older `js_` names), mark-and-sweep GC, longjmp exceptions, CESU-8 strings, WIP notes.
- https://github.com/ccxvii/mujs — migration notice to Codeberg.
- https://codeberg.org/ccxvii/mujs — repository, README, latest commit 2026-11-23, 805 commits, 25 tags.
- https://codeberg.org/ccxvii/mujs/tags.atom — 1.3.11 (2026-10-19), 1.3.8, etc.
- https://codeberg.org/ccxvii/mujs/raw/branch/master/mujs.h — current `js_*` API declarations, version 1.3.12.
- https://codeberg.org/ccxvii/mujs/raw/branch/master/README — build instructions, licence text.

**mJS, Elk, V7**
- https://github.com/cesanta/mjs — README (strict ES6 subset, exclusions, byte strings, FFI, footprint, dual licence).
- https://github.com/cesanta/mjs/commits/master.atom — latest commit 2026-11-30.
- https://github.com/cesanta/elk — README (subset, no bytecode, no malloc, GC timing, footprint, API, AGPLv3/commercial).
- https://github.com/cesanta/elk/commits/master.atom — latest commit 2026-03-18.
- https://github.com/cesanta/v7 — README (ES5.1, two files, sizes, deprecated in favour of mJS, GPLv2/commercial).
- https://github.com/cesanta/v7/commits/master.atom — last commit 2020-11-30.

**Espruino**
- https://github.com/espruino/Espruino — README (interpreter, 128 kB flash/8 kB RAM, MPLv2, port layout, `jswrap_*`).
- https://www.espruino.com/ — homepage ("Espruino is an interpreter", REPL, hardware, MPLv2, © 2023 Pur3 Ltd).
- https://www.espruino.com/Features — implemented/unimplemented ES5/ES6 feature table with firmware versions.
- https://github.com/espruino/Espruino/releases.atom — RELEASE_2V29 (2026-02-24), 2V28, 2V27.

**Moddable XS**
- https://github.com/Moddable-OpenSource/moddable — README (XS engine, 2026 standard, >99% conformance, version 10.5, revised 2026-12-09, licences).
- https://github.com/Moddable-OpenSource/moddable/releases.atom — 10.5.0 (2026-12-10) and earlier.
- https://github.com/Moddable-OpenSource/moddable/blob/public/documentation/xs/XS%20in%20C.md — xsCreateMachine, xsBeginHost, slots, host functions/objects, GC, exceptions, thread model.

**LibJS**
- https://github.com/SerenityOS/serenity/tree/master/Userland/Libraries/LibJS — directory listing (AST, Lexer, Parser, Bytecode, Runtime, Heap, Modules, Tests, Contrib/Test262).
- https://raw.githubusercontent.com/SerenityOS/serenity/master/LICENSE — BSD 2-Clause.
- https://github.com/SerenityOS/serenity/commits/master.atom — latest commit 2026-12-19.
- https://github.com/LadybirdBrowser/ladybird/tree/master/Libraries/LibJS — Ladybird's `Libraries/LibJS` directory listing.

**tiny-js**
- https://github.com/gfwilliams/tiny-js — README (recursive-descent interpreter, linked-list object model, no compliance guarantee, MIT, 585 stars).
- https://github.com/gfwilliams/tiny-js/commits/master.atom — latest commit 2026-02-24.

### 5.3 Bindings

- https://github.com/denoland/rusty_v8 — Rust bindings for V8, MIT, 4.1k stars.
- https://github.com/denoland/rusty_v8/commits/main.atom — latest commit 2026-12-08.
- https://github.com/DelSkayn/rquickjs — Rust bindings to QuickJS-NG, MIT, ~1.1k stars.
- https://github.com/DelSkayn/rquickjs/commits/master.atom — latest commit 2026-12-14.
- https://github.com/Distributive-Network/PythonMonkey — SpiderMonkey embedded in Python, 976 stars, MVP Sept 2024.
- https://github.com/Distributive-Network/PythonMonkey/commits/main.atom — latest commit 2026-12-08.
- https://github.com/ijustlovemath/jescx — QuickJS + esbuild embedding recipe, MIT, 16 stars.
- https://github.com/ijustlovemath/jescx/commits/master.atom — last commit 2022-11-29.

### 5.4 Pages that failed to load or were not usable

- https://old.reddit.com/r/cpp/comments/1ledk6x/project_jscmp_a_javascripttoc_transpiler_feedback/ — fetch failed (Reddit blocked); the JS-CMP announcement thread was not read.
- https://developer.apple.com/documentation/javascriptcore — fetch failed (response exceeded output limits); replaced with the JavaScriptCore public headers from the WebKit repository.
- https://quickjs-ng.github.io/quickjs/differences — HTTP 404.
- https://github.com/chakra-core/ChakraCore/tree/master/docs — HTTP 404 (ChakraCore documentation lives in the wiki).
- https://www.espruino.com/JavaScript — HTTP 404 (replaced with `Features`).
- https://raw.githubusercontent.com/ccxvii/mujs/master/README and https://raw.githubusercontent.com/ccxvii/mujs/master/docs/index.html — HTTP 404 (MuJS moved to Codeberg).
- https://raw.githubusercontent.com/ASDAlexander77/TypeScript2Cxx/master/LICENSE — HTTP 404.
- https://raw.githubusercontent.com/sebbekarlsson/tscc/master/LICENSE — HTTP 404.
- https://scriptc.dev/compatibility.md — returned an HTML 404 page (the compatibility page exists at `/compatibility` but was not fetched in markdown form).
- GitHub REST API endpoints `api.github.com/repos/.../releases/latest` — HTTP 403 (unauthenticated rate limit); exact dates were obtained from GitHub Atom feeds and tag pages instead.
- GitHub search API query with `OR` operators (`js2c OR js2cpp OR ...`) — HTTP 400; replaced by separate queries.

---

## 6. Unverified / could not confirm

**General**
- No project was built or executed for this review; all behaviour statements are from documentation, READMEs, source-file listings or the authors' own write-ups. Performance claims are quoted as project claims and were not independently tested.
- Star counts and commit counts are as displayed on the repository pages on 2026-12-20 and may lag.
- "Active" in the tables means a commit, release or tag in the last few months as verified from the feeds named in §5; it does not imply production readiness.

**Converters**
- **Static Hermes:** I did not verify the GC algorithm (Hades/GenGC), string representation, C++ exception behaviour, or the exact `shermes` flag set (the README shows only `-O` and `-o`; `-emit-c`/`-c`/`-exported-unit` come from Devon Govett's blog post). No independent benchmark numbers were verified (a Reddit post claiming parity with C was not fetched). The statement that native compilation is experimental comes from the December 2024 Hermes blog and the README's statement that static typing is "not ready for use".
- **Porffor:** the per-feature Test262 percentages on porffor.dev/docs were not transcribed; GC and string/number representation are not documented in the docs pages read; the claim that tcc works as a compiler is inferred from handling code in `compiler/index.js` ("tcc objects can't join them") and was not tested; "76.8% of 1,295 npm packages" and "96.8% of Effect's test suite" are unverified project claims; the "single increasing release number" was not found on the pages fetched.
- **scriptc:** value representation for numbers/strings and exception/async handling were not documented in the docs pages read; the "C backend" mentioned in secondary search results does not appear in the current docs, which say LLVM "is the only backend and the default"; the Node.js compatibility reference (`/compatibility`) was not fetched; the v0.6.0 release date (2026-12-15) comes from the releases feed rather than the release page.
- **ts2c:** closure support and detailed `this` semantics are not documented in `COVERAGE.md` or the README read; TypeScript-specific syntax support is claimed by the README description but the coverage list is ES3-based; `ts2c-target-esp-idf` was not fetched; the npm registry page was not fetched (version 3.0.0 taken from `package.json`).
- **jsxx:** all coverage/semantics details come from the author's blog post; the source code was not inspected.
- **JS-CMP:** the parser/AST/IR/codegen pipeline, ECMAScript coverage, semantics (numbers, strings, GC, exceptions, async), and whether ES5+ features are supported are undocumented in the public README/docs; the ES5 claim comes only from the separate `JS-CMP/Lexer` submodule README, which also has conflicting licence metadata (GPL-3.0 vs MIT); the `gonogo-review` PDFs were not opened; no benchmarks verified.
- **jspp:** no releases or version info; memory management/GC not documented; feature claims are from the README only; whether the unchecked roadmap items are truly absent in the current code was not verified.
- **NectarJS / Nerd:** the README does not explicitly say it emits C++; the C++ pipeline is inferred from `compiler/native/squel/*.cpp`, `nerdcore/src/*.h/*.cpp`, and the GCC/Clang requirement; semantics of numbers/strings/closures/GC beyond "No Garbage Collector" are undocumented; the README's "in active development" claim is stale (last commit 2022-12-30); the `InDIOS/nectarjs` fork's relationship to the main repo beyond its README was not verified.
- **TypeScript2Cxx:** the MIT licence comes from the README only (no LICENSE file found at the repository root); memory management/GC is undocumented.
- **geatsc:** the README is recent and detailed, but no independent build was attempted; commit date comes from the commits Atom feed because the page did not show dates.
- **tscc:** licence not confirmed; last activity 2019.
- **tplusplus:** licence not stated; tiny feature set.
- **ts-llvm:** licence and description come from a GitHub API search result; the repo page was not fetched.
- **raphamorim/js2c, ammer/js2c:** descriptions, star counts and push dates come from GitHub API search results; the repository pages were not fetched.
- **Perry:** value representation (NaN-boxing or otherwise), GC internals, supported-feature list and limitations pages were not fetched; the "97% pass rate on Node's test suite" is a project claim; the runtime size figure (~5.5 MB on macOS arm64) is a project claim.
- **oseo:** the code-generation backend (the README says the CLI "fetches pinned Zig on the first native build", but does not state whether codegen is via Zig/LLVM) was not verified; CLI usage and test262 results were not fetched.
- **TypeScriptCompiler (`tslang`):** complete syntax/API compatibility matrix and release dates were not verified; `TSLANG_ISSUES.md`/roadmap docs were not fetched.

**Engines**
- **V8:** threading/locking rules and `v8::Platform` details are not in the embed page fetched; the embed doc does not state an ECMAScript edition; the "C++ only API" statement is an inference from the documentation.
- **SpiderMonkey:** ECMAScript edition claims and details of the GC rooting API were not verified (only the doc titles and JSAPI Introduction were read); build instructions (`Building SpiderMonkey.md`) were not read; "embedded into C++ and Rust projects" comes from spidermonkey.dev.
- **JavaScriptCore:** no standalone embedding tutorial or build example was fetched; Apple platform availability annotations were read only where present in the headers; conversion-function names beyond those grepped were not verified; the statement that JSC is built as part of WebKit on non-Apple platforms is an inference.
- **Hermes/JSI:** JSI's use by JavaScriptCore/V8 in React Native is stated from general knowledge (marked as inference), not verified in this session; JSI GC-control functions were not found in the grepped header lines.
- **ChakraCore:** API details beyond the wiki hello-world (GC callbacks, threading, promises, `JsCreateFunction`) and ECMAScript conformance were not verified; the repo was not archived as of the page fetched, but no release has appeared since 2020 and "community project" plans are drafts.
- **Duktape:** the page names no individual maintainer; details of the string representation and the protected-call API (`duk_pcall`) were not verified from the pages fetched; the latest release (2.7.0, 2022-02-18) is old relative to the commit date (2026-09-04).
- **JerryScript:** the GC/reference-counting details were not fetched (only the doc index referencing a reference-counting guide and an autorelease extension API); "ECMAScript 2025 70%" is a README claim, and the v3.0.0 note's "84% conformance on Test262 ES2020" is a release-note claim.
- **MuJS:** the online reference page is older than the header (some functions listed as WIP may differ in the current build); thread-safety is undocumented; the Codeberg tag dates come from the tags Atom feed.
- **mJS:** the GC algorithm and thread model are not described in the README; "No closures" and "no standard library" are README statements.
- **Elk:** no release version/date; GC timing ("before every top-level statement") is from the README.
- **V7:** last commit 2020-11-30; no further verification of current ES5.1 conformance.
- **Espruino:** the memory model (JsVar blocks) was seen only in a search-result snippet of the "Internals" page, which was not fetched; the homepage says the software is MPLv2; no general-purpose embedding API was verified; `www.espruino.com/JavaScript` returned 404.
- **Moddable XS:** the XS-specific licence is not broken out in the README (the SDK is a combination of GPL 3.0, LGPL 3.0, Apache 2.0, CC-BY 4.0 plus commercial); `xsEval`, module APIs (`xsHostModule`) and `txSlot` were not covered in the "XS in C" page section read; the ">99% conformance" claim is from the README.
- **LibJS:** no ECMAScript edition, Test262 result, embedding API, or README was found in the fetched pages; the provenance of Ladybird's LibJS (fork of SerenityOS LibJS) is an inference; API names such as `JS::Realm`/`JS::Interpreter` were not verified in this review.
- **tiny-js:** the embedding API and GC behaviour were not verified (the README shows no API example); "42tiny-js" branch was not inspected.
- **JavaScriptCore documentation at developer.apple.com** could not be fetched (output limit); Apple's platform availability annotations in headers were used instead.
- **Bindings:** PythonMonkey's licence type was not identified on the page fetched; jescx is a demo, not a maintained library; no claim is made about bindings in other host languages (Java, PHP, Ruby, Go, C#), which are out of scope for this file and covered by siblings where relevant.

**Out of scope / not pursued**
- JavaScript-to-Wasm-only compilers (Porffor is included because it compiles through C; `JZ`, `Jaws`, `javy`, `speedy.js`, AssemblyScript, `wasm-bindgen`-style tooling) were not evaluated here; see `js-to-wasm.md`.
- Engines not written in C/C++ (e.g. Boa in Rust, goja in Go, Kiesel in Zig, engine262 in JavaScript) were not evaluated.
- C/C++-to-JavaScript compilers (Emscripten, Cheerp, TeaVM) are the reverse direction and were not covered.