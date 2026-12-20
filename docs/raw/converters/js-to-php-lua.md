# JavaScript to PHP and JavaScript to Lua: converters, embedded engines and bridges

*Research snapshot: 2026-12-20. Every project listed in Section 2 was checked against a live primary source on that date (GitHub repository page, commit Atom feed, npm registry, PECL, LuaRocks, Packagist or a project documentation site). "Verified" means the URL was fetched; claims a project makes about itself (for example conformance results) are labelled as the project's claim. URLs are in Section 5; anything that could not be confirmed is in Section 6.*

---

## 1. Summary

### PHP: 14 verified forward projects, 6 reverse-direction projects

Of the 14 projects that take JavaScript into PHP, the approaches split as follows:

- **Source-to-source transpilers (JS -> PHP): 4** — `endel/js2php` (331 stars, last release 2018), `jakubkulhan/js2php` (2012), `phact-org/js2php` (first published 2026-01-08, 0 stars) and `Utsav-Ladani/js-to-php-transpiler` (one commit, December 2025). One adjacent project, `pug-php/js-phpize`, converts a JavaScript-*like* expression syntax for template engines and is not a general JS transpiler.
- **Embedded native JavaScript engines: 8** — `phpv8/v8js` (V8, PECL, the only mature one), the dormant PECL packages `v8` (last release 2018) and `spidermonkey` (unmaintained since 2012), four QuickJS-based projects (`eddmann/php-quickjs` and its fork `xtrime-ru/php-quickjs`, `workbunny/php-quickjs`, `joehoyle/php-quickjs`, `wasm-php/quickjs`), and `veewee/ext-wasm`, which runs WebAssembly in PHP and ships a QuickJS-via-WASI example.
- **Pure-PHP JavaScript interpreters: 2** — `inline0/phasis` (new, very active, claims ES2024+ and 100% of a pinned test262 revision) and `hiltonjanfield/js4php5` (ECMA-262 3rd edition, incomplete, dormant since 2016).
- One parser-only building block, `mck89/peast` (JavaScript parser in PHP, actively maintained), and one packaging wrapper, `standa/php-v8js`.

**What dominates:** embedding a real engine. The only long-lived, widely used option is `v8js` (V8 via a PHP extension); a cluster of 2025–2026 QuickJS bindings (Rust extension, PHP FFI, WASM-in-PHP) is emerging but none has more than a handful of stars. Transpilers exist but every one of them is explicitly experimental, abandoned, or brand new with no users.

**State of the art, PHP:** no JS-to-PHP transpiler can run real-world modern JavaScript. The most complete *transpiler* is `endel/js2php`, and its own README says "This is an experiment. Please do not use it."; it handles ES5 plus a listed subset of ES6 syntax and a small compatibility runtime, and was last updated in 2018. `jakubkulhan/js2php` is an ES5-era compiler/interpreter written in PHP (2012). `phact-org/js2php` is a 2026 Babel-based restart with only basic constructs and a runtime that emulates JavaScript in PHP. If genuine JavaScript semantics are required, the practical answer is an embedded engine: `v8js` gives whatever ECMAScript the linked V8 (≥ 9.0) provides, at the cost of a C++ extension build; `eddmann/php-quickjs` gives QuickJS-NG plus TypeScript in a Rust extension (PHP 8.4/8.5); `wasm-php/quickjs` runs QuickJS through WebAssembly in plain PHP 8.4+. The only modern pure-PHP alternative is `phasis`, which claims a full ES2024+ surface and 100% of a pinned test262 revision, is roughly 2,300 commits old but has 2 GitHub stars, and states it is about 100x slower than V8 on dispatch-bound code. Those conformance figures are the project's own claim and were not independently reproduced.

### Lua: 9 verified JS -> Lua transpilers, 6 embedded-engine/bridge projects, 0 pure-Lua interpreters, 6 reverse-direction projects

- **Source-to-source transpilers (JS -> Lua): 9 verified** — `PaulBernier/castl` (the largest and most complete; 379 stars; last release 2017), `Roblox/js-to-lua` (targets Roblox's Luau dialect, not vanilla Lua; archived 2026-10-29), `wizzard0/js2lua` (205 stars; self-reported 3,659 of 11,725 ES5 tests passing), the 2011 Colony line (`seanjensengrey/colony-js`, continued as `pkuleon/javascript-to-lua`), `Etiene/js2lua` (a university project, tiny subset), `ark120202/babel-lua` (archived 2020), `jspicl/jspicl` (JavaScript to PICO-8 Lua, maintained), and `Grovvik/js2lua` (six commits, July 2026). A tenth, "Continuum", is listed in the JavaScript engines zoo but could not be verified (Section 6).
- **Embedded engines and bridges inside Lua: 6 genuine ones** — `Skydimo-Team/Lua-QuickJS` (Lua 5.4 C module embedding QuickJS; 0 stars, 7 commits, March 2026), the LuaRocks package `polyplug-loader-js` (QuickJS bundles for LuaJIT hosts), `zaherm/lua-v7` (Cesanta v7, 2017), `padicao2010/luaduk` (Duktape, one commit, 2017), `katlogic/lv8` (V8, 2014), and `Shir0ha/luv8` (a CS2/CS:GO Panorama UI bridge, not general-purpose). `joehinkle11/QuickJs` is a name trap (a Solar2D plugin that is not QuickJS), and `Tencent/ScriptX` is a C++ abstraction layer that supports both Lua and several JS engines.
- **Pure-Lua JavaScript interpreters: 0 found.** Searches of GitHub and LuaRocks found none.
- **Reverse direction (Lua -> JS / Lua VMs in JS): 6** — `fengari` (Lua 5.3 VM in JavaScript; npm release 2025-12-26), `wasmoon` (Lua 5.4 compiled to WebAssembly), `mherkender/lua.js`, `basicer/lua2js`, `teoxoy/lua-in-js` (archived 2025) and `spaceflint7/loulabelle` (search listing only). This direction is markedly healthier than JS -> Lua.

**What dominates:** in Lua, source-to-source transpilation is the traditional approach, but all transpilers are small, hobby or academic projects and none is maintained as a general-purpose tool. For running real JavaScript, embedding QuickJS in a C module is the only modern route, and even that is a seven-commit project with no users. The reverse direction (running Lua inside JavaScript) dominates the cross-language tooling around Lua: Fengari and wasmoon both have thousands of stars.

**State of the art, Lua:** no tool runs real-world modern JavaScript as Lua. The most complete JS -> Lua transpiler is `CASTL`, which supports ES5 directly and ES6 only by running Babel first (ES6 -> ES5), targets Lua 5.2 or LuaJIT 2 (Lua 5.3 untested), lacks `Map`/`Set`, property descriptors and much ES6, and has had no release since 2017. `wizzard0/js2lua` is an honest but unfinished experiment (about 31% of the ES5 test suite passing by its own count). `Roblox/js-to-lua` is the most modern pipeline (TypeScript/JSX via Babel) but emits Luau, not standard Lua, and was archived in October 2026. If real JS is needed inside a Lua process, `Skydimo-Team/Lua-QuickJS` (Lua 5.4, QuickJS 2025-09-13) is the only current embedding with a two-way API, and it is brand new with no adoption.

### Overall

1. There is no production-grade, general-purpose JavaScript-to-PHP or JavaScript-to-Lua source-to-source converter. Every transpiler found is ES5-era, a subset, abandoned, academic, or first published in the last twelve months.
2. The only way to run unmodified modern JavaScript inside PHP today is to embed a real engine (`v8js`, or a QuickJS binding); inside Lua there is no mature equivalent at all.
3. Most projects that pair "PHP and JavaScript" or "Lua and JavaScript" go in the opposite direction (PHP in the browser/Node via Uniter or php-wasm; Lua in JavaScript via Fengari or wasmoon). Section 3.1.7 and 3.2.7 cover that reverse direction because it is frequently confused with JS -> PHP / JS -> Lua.

---

## 2. Landscape tables

Date conventions: dates are as shown by the source fetched on 2026-12-20. "Last commit" comes from the repository's commit Atom feed; "release" comes from npm, Packagist, PECL or LuaRocks. Star counts are as displayed on the repository page at fetch time.

### 2.1 PHP — JavaScript to PHP and JavaScript inside PHP

| Name | Approach | Input | Output | Licence | Status | URL |
|---|---|---|---|---|---|---|
| phpv8/v8js | Embedded engine (PHP extension, Google V8) | Any ECMAScript the linked V8 supports (README requires V8 >= 9.0) | Executed in-process by V8 | MIT | PECL 2.1.2 released 2020-08-21 (PHP 7.0+); default `php8` branch last commit 2026-04-19 (PHP 8.0+, V8 9.0+); maintained | https://github.com/phpv8/v8js |
| standa/php-v8js | Packaging wrapper (PIE) around v8js `php8` branch | As v8js | As v8js | MIT | Pins upstream commit dated 2026-04-19; 13 commits; active packaging | https://github.com/standa/php-v8js |
| inline0/phasis | Pure-PHP engine (lexer, parser, tree-walking interpreter with "opportunistic bytecode VM") | Claims ES2024+ (classes, async/await, generators, decorators, modules, Proxy, BigInt, Symbol, Temporal, TypedArrays...) | Executed in PHP (PHP 8.2+) | MIT | v0.15.0 released 2026-11-08; last commit 2026-11-08; active, very new | https://github.com/inline0/phasis |
| eddmann/php-quickjs | Embedded engine (Rust PHP extension, QuickJS-NG via rquickjs) | QuickJS-NG ECMAScript level; JavaScript and TypeScript (transpiled in-process by oxc) | Executed in-process in PHP | MIT | Last commit 2026-06-26; 28 commits; PHP 8.4/8.5 prebuilt binaries | https://github.com/eddmann/php-quickjs |
| xtrime-ru/php-quickjs | Fork of eddmann/php-quickjs | As eddmann/php-quickjs | As eddmann/php-quickjs | MIT | 28 commits; used in production by zoonru/puphpeteer | https://github.com/xtrime-ru/php-quickjs |
| workbunny/php-quickjs | Embedded engine via PHP FFI (QuickJS shared library) | QuickJS level (version not stated) | Executed via FFI (PHP 8.1+, ext-ffi) | MIT | Last commit 2025-02-10; 8 commits; 1 star | https://github.com/workbunny/php-quickjs |
| joehoyle/php-quickjs | Embedded engine via PHP FFI (prototype) | Not documented | Executed via FFI | None shown | 2 commits, last 2020-12-18; dead | https://github.com/joehoyle/php-quickjs |
| wasm-php/quickjs | Embedded engine (QuickJS compiled to WebAssembly, run by wasm-php) | QuickJS level (edition not stated) | Executed in PHP 8.4+ (64-bit) | GPL-3.0-or-later | 2 commits, last 2026-12-16; 0 stars | https://github.com/wasm-php/quickjs |
| veewee/ext-wasm | Embedded WebAssembly runtime (wasmtime) for PHP; `examples/quickjs` runs QuickJS through WASI | Any WASI-compiled JS engine (QuickJS in the example) | Wasm modules executed in PHP 8.2–8.6 | MIT | Last commit 2026-11-24; 31 stars; API experimental | https://github.com/veewee/ext-wasm |
| pecl v8 | Embedded engine (PHP extension, V8 C++ API) | V8 level (2018) | Executed in-process | MIT | 0.2.2 released 2018-03-01 (PHP 7.1+); dormant | https://pecl.php.net/package/v8 |
| pecl spidermonkey | Embedded engine (PHP extension, Mozilla SpiderMonkey) | SpiderMonkey level (2012) | Executed in-process | PHP License 3.01 | 1.0.0 released 2012-04-19; PECL states "This package is not maintained" | https://pecl.php.net/package/spidermonkey |
| endel/js2php | Transpiler (espree AST -> PHP source) | ES5 plus listed ES6 subset: classes, getters/setters, arrow functions, template strings; no generators/async/Proxy/BigInt documented | PHP source plus PHP compatibility runtime | MIT | npm 0.1.7 released 2018-09-25; last commit 2018-09-25; unmaintained; README: "This is an experiment. Please do not use it." | https://github.com/endel/js2php |
| phact-org/js2php | Transpiler (Babel parser/traverse/types AST -> PHP source) | Constructs listed: variable declarations, calls, object/array literals, operators, control flow | PHP source plus runtime library (`php/runtime.php`, classes, globals, modules) | MIT | npm `@phact-org/js2php` 0.1.1 released 2026-01-08; 6 commits; 0 stars; brand new | https://github.com/phact-org/js2php |
| jakubkulhan/js2php | Transpiler and interpreter written in PHP (PHPEG parser -> AST -> PHP functions) | ES5-era features documented: prototypes, accessors, `Object.defineProperty`, `eval`, `Function`; edition not stated | PHP source string or cached PHP functions executed inside PHP | MIT | Last commit 2012-07-29; 53 stars; dormant, no releases | https://github.com/jakubkulhan/js2php |
| Utsav-Ladani/js-to-php-transpiler | Transpiler | Not documented | PHP source | MIT | 1 commit (December 2025); 0 stars; README calls it "a fun experiment only" | https://github.com/Utsav-Ladani/js-to-php-transpiler |
| pug-php/js-phpize | Adjacent: JavaScript-like expression syntax -> PHP (template-engine helper, not a JS transpiler) | JS-like literals, assignments, property access for templates | PHP code | MIT | Composer `js-phpize/js-phpize`; 447,356 Packagist downloads (Packagist search, 2026-12-20) | https://github.com/pug-php/js-phpize |
| mck89/peast | Building block: JavaScript parser in PHP (no execution) | ECMAScript per current spec (edition not numbered in README) | ESTree AST in PHP, plus traversal and rendering | BSD-3-Clause | v1.18.4 released 2026-12-18; last commit 2026-12-18; active | https://github.com/mck89/peast |
| hiltonjanfield/js4php5 | Pure-PHP interpreter (JS translated to PHP classes, cached on disk) | ECMA-262 3rd edition, incomplete | PHP classes executed in PHP | MIT | Last commit 2016-12-24; 7 stars; dormant | https://github.com/hiltonjanfield/js4php5 |

### 2.2 PHP — reverse direction (PHP to JavaScript, PHP inside JavaScript, PHP to .NET)

These are frequently confused with JS -> PHP tools; none of them converts JavaScript into PHP.

| Name | Approach | Input | Output | Licence | Status | URL |
|---|---|---|---|---|---|---|
| uniter/phptojs (Uniter) | Reverse direction: PHP -> JavaScript transpiler and runtime | PHP (version coverage not verified here) | JavaScript (browser and Node.js) | Not verified | Org listing shows activity 2026-07-21; 43 stars | https://github.com/uniter |
| niklasvh/php.js | Reverse direction: PHP -> JavaScript converter plus VM | PHP (test-driven against ~670 PHP tests per README) | JavaScript | MIT (JS code); PHP License 3.01 (PHP files/tests) | 864 stars; author describes it as a personal learning project; last commit date not retrieved | https://github.com/niklasvh/php.js |
| glayzzle/php-transpiler | Reverse direction: php-parser AST -> JavaScript | PHP | JavaScript | BSD-3-Clause | 22 stars; 114 commits; last activity around 2017 | https://github.com/glayzzle/php-transpiler |
| locutusjs/locutus | Reverse-adjacent: PHP (and other) standard-library functions reimplemented in TypeScript; not a compiler | PHP function APIs | TypeScript/JavaScript functions | MIT (LGPL-2.1 exception for PHP bcmath-derived files) | 3.8k stars; no release date retrieved | https://github.com/locutusjs/locutus |
| WordPress Playground php-wasm | Reverse direction: PHP interpreter compiled to WebAssembly with Emscripten | PHP 7.4, 8.2 and other builds as separate `.wasm` files | Wasm running in the browser or Node.js | Not stated on the page fetched | Active; docs page last modified 2026-12-08 | https://developer.wordpress.org/playground/developers/architecture/wasm-php-overview/ |
| PeachPie | Reverse-adjacent: PHP -> .NET compiler and runtime (not JavaScript) | PHP 5.4–8.5 (`LangVersion`) | .NET assemblies | Apache-2.0 | 1.1.13 on NuGet; 2.5k stars; .NET Foundation member project | https://github.com/peachpiecompiler/peachpie |

### 2.3 Lua — JavaScript to Lua and JavaScript inside Lua

| Name | Approach | Input | Output | Licence | Status | URL |
|---|---|---|---|---|---|---|
| PaulBernier/castl | Transpiler (Esprima or Acorn AST -> Lua source) plus runtime library | ES5 directly; ES6 only after Babel pre-pass; README: many ES6 features, `Map`/`Set`, property descriptors unsupported | Lua 5.2 or LuaJIT 2 source (Lua 5.3 untested) | LGPL-3.0 | npm `castl` 1.2.4 released 2017-03-24; last commit 2017-03-24; 379 stars; unmaintained | https://github.com/PaulBernier/castl |
| Roblox/js-to-lua | Transpiler (Babel pipeline -> Luau source) | JavaScript, TypeScript, JSX/TSX, class properties, optional Flow | Luau (`.lua` files) | MIT | Last commit 2023-11-30; 73 stars; archived by owner 2026-10-29 | https://github.com/Roblox/js-to-lua |
| wizzard0/js2lua | Transpiler (single pass from Esprima AST, no IR) | ES5 semantics; README self-report: 3,659 passed, 7,753 failed, 138 cannot translate, 175 skipped of 11,725 ES5 tests | Lua generated for LuaJIT 2.1+ | MIT | Last commit 2018-02-20; 205 stars; no releases | https://github.com/wizzard0/js2lua |
| seanjensengrey/colony-js (original: timcameronryan/colony-js) | Transpiler (CoffeeScript compiler; UglifyJS parser base) | Partial ES3/ES5 ("experimental"; full ES5 still a roadmap goal) | Lua 5.1 source plus `colony-js.lua` runtime (needs `bitop` and `debug`) | MIT | Last commit 2011-10-26; 17 stars | https://github.com/seanjensengrey/colony-js |
| pkuleon/javascript-to-lua | Transpiler (renamed continuation of tcr's lua-colony) | Partial ES5 | Lua 5.1 source plus runtime library | MIT | npm `js-to-lua` 0.0.3 released 2014-02-27; last commit 2014-03-16; 35 stars | https://github.com/pkuleon/javascript-to-lua |
| Etiene/js2lua | Transpiler (school project) | "A tiny subset of Javascript" | Lua 5.1 | None shown | Last commit 2015-05-31; 17 stars; 28 commits | https://github.com/Etiene/js2lua |
| ark120202/babel-lua | Transpiler (Babel preset `babel-lua-preset`, based on `babel-preset-es2015`) | ES2015 baseline; no runtime type checks | Lua (version not stated) | MIT | Archived 2020-10-25; README points to TypeScriptToLua; 15 stars | https://github.com/ark120202/babel-lua |
| jspicl/jspicl | Transpiler (JavaScript -> PICO-8 Lua; Esprima-based) | JavaScript subset plus PICO-8 API; feature matrix not published | PICO-8 Lua (`.p8` cartridge) | MIT | Last commit 2026-08-11 (recent commits are dependency bumps); 71 stars; Node 22+ | https://github.com/jspicl/jspicl |
| Grovvik/js2lua | Transpiler (Acorn ESTree AST -> Lua plus embedded runtime) | ES6+ syntax claimed: classes, `let`/`const`, destructuring, import/export | Lua (version not stated) | MIT | Last commit 2026-07-12; 6 commits; 3 stars | https://github.com/Grovvik/js2lua |
| Continuum (unverified) | Transpiler, "self-hosting" (per zoo.js.org listing) | Unknown | Lua | Unknown | Listed in JavaScript engines zoo as dated 2014-06-25; repository not found | No URL found (see Section 6) |
| Skydimo-Team/Lua-QuickJS | Embedded engine (Lua 5.4 C module embedding QuickJS 2025-09-13) | ES2020+ (QuickJS) | Executed in-process in Lua 5.4 | MIT | Last commit 2026-03-24; 7 commits; 0 stars | https://github.com/Skydimo-Team/Lua-QuickJS |
| polyplug-loader-js | Bridge/loader (QuickJS plugin bundles for LuaJIT hosts, isolated VM per bundle, hot reload) | QuickJS level | Executed in the LuaJIT host process | MIT | LuaRocks 0.1.3-1 (about 165 days before 2026-12-20); 31 downloads | https://luarocks.org/modules/corrm/polyplug-loader-js |
| zaherm/lua-v7 | Embedded engine (Lua binding to Cesanta v7) | v7 engine level | Executed in-process | GPL-3.0 | 14 commits; 0 stars; 2017 | https://github.com/zaherm/lua-v7 |
| padicao2010/luaduk | Embedded engine (Lua 5.3 binding to Duktape 2.0.3) | Duktape level | Executed in-process | None shown | 1 commit; 1 star; 2017 | https://github.com/padicao2010/luaduk |
| katlogic/lv8 | Embedded engine (C++ binding, "V8 for Lua") | V8 (2014) | Executed in-process | None shown | Last commit 2014-10-18; 13 stars; 44 commits | https://github.com/katlogic/lv8 |
| Shir0ha/luv8 | Bridge (V8 inside Valve Panorama UI for CS2/CS:GO; not general-purpose Lua) | Panorama's JS engine | Executed in the Panorama UI | None shown | Last commit 2024-06-30; 18 stars | https://github.com/Shir0ha/luv8 |
| joehinkle11/QuickJs | Name trap: Solar2D plugin, not the QuickJS engine (runs browser JS on HTML5 builds, Lua fallback elsewhere) | A `js` string or a Lua function | Runs JS on HTML5 or Lua | Zlib | 9 commits; 9 stars; 2020 | https://github.com/joehinkle11/QuickJs |
| Tencent/ScriptX | Embedding abstraction layer (C++) covering V8, JavaScriptCore, Node.js, QuickJS, WebAssembly and Lua | Multiple engines | C++ API over several engines | Apache-2.0 | Last commit 2024-09-23; 511 stars | https://github.com/Tencent/ScriptX |

### 2.4 Lua — reverse direction (Lua to JavaScript, Lua VMs in JavaScript)

These run Lua inside a JavaScript process; they are not JavaScript-to-Lua converters.

| Name | Approach | Input | Output | Licence | Status | URL |
|---|---|---|---|---|---|---|
| fengari-lua/fengari | Lua VM rewritten in JavaScript (ES6) | Lua 5.3 | JavaScript library (Node and browser) | MIT | npm `fengari` 0.1.5 released 2025-12-26; 2.0k stars; maintained | https://github.com/fengari-lua/fengari |
| ceifa/wasmoon | Lua 5.4 compiled to WebAssembly with JS bindings | Lua 5.4 | JavaScript/TypeScript library | ISC | npm `wasmoon` 1.16.0 released 2023-12-08; 721 stars | https://github.com/ceifa/wasmoon |
| mherkender/lua.js | Lua -> JavaScript source-to-source compiler (`lua2js`) plus runtime | Lua | JavaScript | Not shown | 609 stars; 174 commits; last commit date not retrieved | https://github.com/mherkender/lua.js |
| basicer/lua2js | Lua -> JavaScript transpiler (peg.js parser to Mozilla Parser API AST plus runtime) | Lua (Lua 5.2-era features referenced; `goto` unimplemented) | JavaScript | MIT | Last commit 2022-01-11; 76 stars | https://github.com/basicer/lua2js |
| teoxoy/lua-in-js | Lua -> JavaScript transpiler/runtime (rewrite of Starlight) | Lua (version not stated) | JavaScript | MIT | Archived 2025-09-26; last commit 2025-08-26; 107 stars | https://github.com/teoxoy/lua-in-js |
| spaceflint7/loulabelle | Lua 5.2 -> JavaScript compiler | Lua 5.2 | JavaScript | Not verified | GitHub search listing only: 22 stars, last updated 2018; repo page not fetched | https://github.com/spaceflint7/loulabelle |

---

## 3. Per-implementation detail

The five PHP implementations covered in depth are `phpv8/v8js`, `inline0/phasis`, `endel/js2php`, `jakubkulhan/js2php` and the QuickJS-for-PHP family. The five Lua implementations covered in depth are `PaulBernier/castl`, `Roblox/js-to-lua`, `wizzard0/js2lua`, `Skydimo-Team/Lua-QuickJS` and the reverse-direction pair `fengari` / `wasmoon`. All others get a paragraph.

### 3.1 PHP

#### 3.1.1 phpv8/v8js — embedded V8 (the mature option)

**What it is and who maintains it.** A PHP extension that embeds Google's V8 JavaScript engine, published on PECL as `v8js` and developed under the `phpv8` GitHub organisation. PECL lists Stefan Siegl and Patrick Reilly as lead maintainers (PECL only lists maintainers for the released 2.x line). The repository has about 1.9k stars, 204 forks and 1,173 commits.

**How it works.** Each `V8Js` instance initialises a V8 engine and its own context; there is no parser, AST or code generator in the project — JavaScript is compiled and executed by V8 in-process. The PHP API includes `executeString`, `compileString`, `executeScript`, `setTimeLimit`, `setMemoryLimit`, `setAverageObjectSize`, a module loader/normaliser (`setModuleLoader`, `setModuleNormaliser`, giving CommonJS-style `require` inside JS), `setExceptionFilter`, and `V8Js::createSnapshot` for V8 startup snapshots. Flags include `FLAG_FORCE_ARRAY` (return JS objects as PHP arrays) and `FLAG_PROPAGATE_PHP_EXCEPTIONS`. On the JS side the extension exposes `print`, `var_dump`, `exit` and `require`.

**Coverage.** There is no feature list of its own: the supported language is whatever the linked V8 implements. The `php8` branch README requires V8 9.0 or newer and PHP 8.0.0 or newer, so modern ECMAScript is available to the extent the installed V8 provides it (the V8 version, not v8js, determines coverage of generators, async/await, Proxy, BigInt, modules, etc.). Note that V8 builds used for embedding are sometimes built with JIT mitigations for untrusted code; v8js 2.1.0 release notes mention warning when compiled against V8 lacking "untrusted-code mitigations" (from the releases page).

**Semantics and interop.**
- *Numbers:* JS numbers are IEEE-754 doubles; the README warns that 64-bit PHP integers lose precision beyond the 52-bit mantissa (past roughly 15 decimal digits).
- *Arrays and objects:* PHP arrays with contiguous numeric keys starting at 0 become native JS arrays; sparse or associative PHP arrays become JS objects that lack `Array.prototype` methods. PHP arrays are exported **by value** (no live binding). PHP objects become native JS objects with a virtual constructor named after the class; public methods and properties are visible and properties are live-bound. PHP objects implementing `ArrayAccess`/`Countable` become array-like only when `v8js.use_array_access` is enabled. JS objects returned to PHP arrive as `V8Object`, or as PHP arrays with `FLAG_FORCE_ARRAY`; JS arrays always convert to PHP arrays.
- *Errors:* script errors surface as `V8JsScriptException`, `V8JsTimeLimitException` or `V8JsMemoryLimitException`. PHP exceptions are not propagated into JavaScript by default — `FLAG_PROPAGATE_PHP_EXCEPTIONS` enables that.

**Build and usage.** Install via PECL or from source against V8 9.0+ headers; the README suggests the `stesie/v8js` Docker image. Minimal example from the README:

```php
$v8 = new V8Js();
$v8->executeString('print("hello");');
```

`standa/php-v8js` is an unaffiliated PIE-installable repackaging of the `php8` branch (pinned to the 2026-04-19 upstream commit) that ships prebuilt Linux binaries for PHP 8.1–8.5.

**Limitations and known issues.** Windows is not officially supported. The PECL release line stops at 2.1.2 (2020-08-21, PHP 7.0+); all PHP 8 work lives on the `php8` branch without a new PECL release. The `standa/php-v8js` README states V8 14.x is not yet supported upstream (Homebrew's V8 14.8 fails; pending phpv8/v8js#546 — that issue reference is the wrapper's claim). The README also notes that exception methods such as `getTrace` may be unsafe when running untrusted code unless `setExceptionFilter` is used. Because V8 is a full JIT engine, embedding is heavy to build and deploy compared with QuickJS.

**Status and licence.** MIT. PECL latest stable 2.1.2, 2020-08-21. The default branch is `php8` (the only branch shown on the branches page), last updated 2026-04-19 with commits from 2025 and 2026 (PHP 8.4 CI, memory-leak fixes, Alpine workflow). Maintained but slow-moving.

**Sources.** https://github.com/phpv8/v8js ; https://github.com/phpv8/v8js/branches ; https://github.com/phpv8/v8js/commits/php8.atom ; https://github.com/phpv8/v8js/releases ; https://raw.githubusercontent.com/phpv8/v8js/php8/README.md ; https://pecl.php.net/package/v8js ; https://github.com/standa/php-v8js

#### 3.1.2 inline0/phasis — pure-PHP JavaScript engine

**What it is and who maintains it.** "Pure PHP JavaScript engine. Lexes, parses, and executes ECMAScript without Node.js, FFI, or extensions." Maintained by GitHub user `inline0` (the documentation site credits Inline0 / dennn.is and is hosted at phasis.inline0.dev). Composer package `phasis/phasis`. The repository shows 2 stars, 1 fork and 2,300 commits; Packagist search showed 4,669 downloads.

**How it works.** A lexer and parser in PHP produce an AST (exportable as ESTree, with a standalone `Phasis\Parser\Parser` API); execution is a "tree-walking interpreter with an opportunistic bytecode VM" that compiles supported hot functions into PHP closures. The project stresses it is not a JIT. PHP values and JS values are bridged explicitly: PHP arrays convert to JS objects/arrays, PHP closures become callable host functions, `setGlobal`/`get`/`call` cross the boundary, `console.log` writes to an engine buffer (`getConsoleOutput`), and global state persists across `eval()`/`call()`. `eval()` executes a classic script, drains the event loop and returns the last expression's value. The event loop uses virtual time so timers fire without PHP sleeping.

**Coverage (project claims).** The README claims a full ES2024+ language surface: classes (including private fields and decorators), async/await, async generators, generators, top-level await, ES modules, and a standard library including `Proxy`, `Reflect`, `Symbol`, `BigInt`, TypedArrays, `Promise`, `Temporal`, `Intl`. It also claims browser APIs (`URL`, `TextEncoder`/`TextDecoder`, `atob`/`btoa`, `structuredClone`, `fetch` with `Request`/`Response`/`Headers`/`AbortController`/streams, `crypto.subtle`, `WebSocket`, `XMLHttpRequest`, timers, `queueMicrotask`), a JSX/TypeScript layer (types erased by a native PHP parser) and a React 19.3 server renderer. **Test262:** the README claims 100% against a pinned suite revision (`d53ebc8`). The repository's `COMPAT.md` holds a snapshot generated 2026-10-31 showing 53,616 of 53,616 tests passed (0 failed, 0 skipped), with these caveats: the snapshot was taken at revision `f3e9844a`, feature families configured in `config/support.php` are skipped before execution (the "Explicitly Skipped Feature Families" section is empty in that snapshot), and the full matrix is triggered manually rather than on every push. These numbers are the project's own recorded results; I did not run test262.

**Semantics and interop.** PHP 8.2+ with `ext-mbstring`, `ext-bcmath` and `ext-curl` required; `ext-intl` optional for `Intl` and non-ISO Temporal calendars; `ext-openssl` optional for `crypto.subtle` AES. Because the engine is written in PHP, JS numbers, strings and objects are represented by PHP data structures inside the engine (the README does not document the internal value representation in the pages fetched). Host integration is through `Phasis\Engine`. The documentation lists host controls: `maxLoopIterations`, `setExecutionBudget()` and a fixed call-stack ceiling, with **no** limits on string length or console output. A fetch transport plus policy hook covers `fetch`, XHR and WebSocket handshakes but not Node-mode `http`, `https`, `net`, `tls`, `http2` or `child_process`, so node compatibility should be disabled when that hook is a security boundary.

**Build and usage.** `composer require phasis/phasis`. From the README: `$engine = new Phasis\Engine(); $engine->eval('1 + 2 * 3'); // 7`. CLI entry point `./vendor/bin/phasis`. The docs show:

```php
$engine = new Phasis\Engine();
$engine->setGlobal('money', fn (float $a): string => number_format($a, 2) . ' EUR');
$total = $engine->eval('...');
echo $engine->call('label', $total);
```

**Limitations and known issues.** The project itself states performance is roughly 100x slower than V8 on dispatch-bound JavaScript (no JIT). Express/Hono support in Node-compatibility mode is experimental and excluded from CI. The engine is very young: despite 2,300 commits, it has 2 GitHub stars, and the 100% test262 claim comes from its own manual CI snapshot. As with any pure-PHP interpreter, memory and CPU costs are far higher than a native engine.

**Status and licence.** MIT. Latest version v0.15.0, released 2026-11-08 (Packagist metadata); last commit 2026-11-08. Actively maintained.

**Sources.** https://github.com/inline0/phasis ; https://phasis.inline0.dev/docs/ ; https://github.com/inline0/phasis/commits/main.atom ; https://raw.githubusercontent.com/inline0/phasis/main/COMPAT.md ; https://repo.packagist.org/p2/phasis/phasis.json

#### 3.1.3 endel/js2php — the most-starred JS -> PHP transpiler

**What it is and who maintains it.** "JavaScript (ES6) to PHP source-to-source transpiler", by GitHub user `endel`. npm package `js2php`, 331 stars, 39 forks, 85 commits. The README states plainly: "This is an experiment. Please do not use it."

**How it works.** A Node.js CLI and library. `package.json` shows the only parser dependency is `espree` (~2.2.3), which produces an ESTree AST; `core.js` walks the AST and emits PHP source, `scope.js` tracks scope, and the `core/` directory is a PHP compatibility layer implementing selected JavaScript built-ins. Tests compare JS inputs with generated PHP fixtures (`test/generate.js`, `npm test`). The repository has an online demo page (endel.github.io/js2php).

**Coverage (from the README's feature list).** ES6 syntax: classes, getters/setters, arrow functions, template strings, and what it calls "namespaces (ES6)". Control flow: `while`, `for`, `do-while`, `for-of`, `for-in`, conditionals. Functions and closures. Runtime support: selected Array methods (`unshift`, `shift`, `reverse`, `push`, `pop`, `join`, `splice`, `indexOf`, `length`), `JSON.parse`/`stringify`, many `Math` constants and functions, `Number.isInteger`/`isFinite`, selected `String` methods, `Function.prototype.apply`/`call`, `Date.now`. **Inference, not documented:** there is no mention in the README of generators, async/await, `Proxy`/`Reflect`, `Symbol`, `BigInt`, typed arrays, `Map`/`Set`, `WeakMap`, ES modules or regular-expression support; with a 2018-era espree and a small built-in list, none of those should be expected.

**Semantics and interop.** JavaScript values are translated to PHP values and JavaScript built-ins are routed to the `core/` PHP compatibility layer; the repository page does not document the number, string or object representation in detail, so nothing more specific can be stated from primary sources.

**Build and usage.** `npm install -g js2php`; the README shows:

```
js2php examples/simple.js > simple.php
js2php examples/class.js | php
```

**Limitations and known issues.** Self-described experiment; no further limitations are documented; no PHP version requirement is stated; no releases since 0.1.7.

**Status and licence.** MIT. npm 0.1.7 published 2018-09-25; last commit on `master` 2018-09-25 (repository metadata shows a push as late as 2019-05-04). Unmaintained.

**Sources.** https://github.com/endel/js2php ; https://raw.githubusercontent.com/endel/js2php/master/package.json ; https://github.com/endel/js2php/commits/master.atom ; https://registry.npmjs.org/js2php ; https://api.github.com/repos/endel/js2php

#### 3.1.4 jakubkulhan/js2php — JavaScript parser, compiler and interpreter written in PHP

**What it is and who maintains it.** "Javascript parser, compiler and interpreter written in PHP" by Jakub Kulhan (MIT). 53 stars, 8 forks, 73 commits, no releases, README copyright 2012.

**How it works.** The JavaScript source is parsed with **PHPEG** (a PEG parser generator for PHP), producing an AST that `JSCompiler` translates into PHP "as closely as possible". The output is one PHP function per JavaScript function or global program, named `_<AST hash>_<counter>` (global code ends in `_0`), in either a `string` form suitable for `eval()` or an `object` (`stdClass` with `functions` and `main`). Generated code requires a runtime "image" (`build/image.php` / `src/image.php`) containing precompiled runtime JavaScript plus `JSParser` and `JSCompiler`. Compiled functions are cached with `function_exists()` unless `force` is set. `JSInterpreter::compile()` returns the generated PHP; `JSInterpreter::run(array $vars)` compiles and executes, adding the supplied variables to the global object.

**Value representation.** `null`, booleans, strings and numbers map to PHP values; `undefined` is represented by a `JSUndefined` object; JS objects are `stdClass` records with `properties`, `attributes`, `getters`, `setters` and `prototype`; functions are objects with a `call` property.

**Coverage.** No ECMAScript edition is stated. The README documents ES5-style features: prototypes, accessor properties, `Object.defineProperty`, first-class functions as objects, `Array`, `Error`, plus `eval()` and `Function()` (commit history shows "Fixed eval() and Function()" in 2012). No ES6 syntax is documented.

**Semantics and interop.** PHP interoperability is a first-class feature: `@@ ... @@` embeds PHP expressions/statements, backticks pass variables, and `JS::fromNative()`, `JS::toNative()`, `PHP.fn()`, `PHP.cls()` and `Native` wrappers expose PHP to JS. Only public PHP methods are imported; `get`/`set` methods become accessor properties and `__toString` becomes `toString`. Wrapped PHP objects and resource objects are non-extensible, and their properties are non-configurable.

**Build and usage.** README example:

```php
$interpreter = new JSInterpreter('return "hello, " . who . "!";');
echo $interpreter->run(array('who' => 'world')); // prints: hello, world!
```

**Limitations and known issues.** Compiled code cannot run without including the image first. No Composer or Packagist package is indicated. `undefined` is not native and `JS::toNative()` converts it to `NULL`.

**Status and licence.** MIT. Last commit 2012-07-29. Dormant.

**Sources.** https://github.com/jakubkulhan/js2php ; https://github.com/jakubkulhan/js2php/commits/master.atom

#### 3.1.5 QuickJS bindings for PHP: eddmann/php-quickjs, workbunny/php-quickjs, joehoyle/php-quickjs, wasm-php/quickjs

All of these embed Fabrice Bellard's QuickJS (or the QuickJS-NG fork) in a PHP process. The QuickJS project page states: "QuickJS is a small and embeddable Javascript engine. It supports the ES2025 specification." (bellard.org/quickjs, fetched 2026-12-20; latest release dated 2026-06-04; MIT; Fabrice Bellard, with copyright also credited to Charlie Gordon). The individual bindings pin their own QuickJS releases and none of them publishes a per-feature coverage table, so effective language coverage depends on the engine version each binding bundles.

**eddmann/php-quickjs (and its fork xtrime-ru/php-quickjs).** "Run untrusted JavaScript or TypeScript inside PHP — safely, with a typed, bidirectional bridge." A **Rust** PHP extension built with `ext-php-rs` and `rquickjs` (QuickJS-NG bundled, no system library needed). TypeScript is transpiled in-process with `oxc`, with runtime errors remapped to the original TS line/column. Isolation: each context has memory, time and stack limits; PHP capabilities are exposed only through a frozen `php.*` facade backed by a dispatch table with an allowlist; values cross as MessagePack; functions cross via registries; live PHP objects become opaque handles; errors are typed (`QuickJSEvalException`, `QuickJSTimeoutException`). Prebuilt binaries target PHP 8.4 and 8.5 on Linux, AWS Lambda (Bref layer) and macOS Apple Silicon; a source build needs Rust 1.96+, clang and PHP dev headers, `make build` (no phpize, no PIE/Composer install mentioned). Usage from the README: `$js = new QuickJS(memoryLimit: 32 * 1024 * 1024, timeoutMs: 500);`, `$js->register('fetchUser', fn(int $id) => ...)`, then `eval()` JS/TS calling `php.fetchUser(42)`. The README explicitly warns: "This is an embedder, not a standalone defence against hostile code" — QuickJS C memory-corruption bugs are not contained, so attacker-controlled workloads should sit inside a microVM/gVisor boundary. MIT; 1 star; 28 commits; last commit 2026-06-26. The fork `xtrime-ru/php-quickjs` (MIT, 0 stars) is the version used by `zoonru/puphpeteer`, a fork of PuPHPeteer that runs Puppeteer's JavaScript inside the PHP process through this extension (PHP 8.4+, QuickJS worker thread, Amp WebSocket to Chrome). Sources: https://github.com/eddmann/php-quickjs ; https://github.com/eddmann/php-quickjs/commits/main.atom ; https://github.com/xtrime-ru/php-quickjs ; https://github.com/zoonru/puphpeteer

**workbunny/php-quickjs.** "quickjs 引擎绑定到 PHP, 实现运行 JS" (QuickJS engine bound to PHP to run JS). A **PHP FFI** binding (`\FFI\CData` in the API, constructor takes a library directory) rather than a native extension; PHP 8.1+ with PHP-FFI, Windows and Linux. API: `QuickJs` class with `create()`, `eval`-style execution, `isException`, `toString`/`toBool`/`toInt`, `JSONStringify`/`ParseJSON`, `free()`. README example sets `var a = 7;`, defines `add(x, y)`, calls `add(a, 3)` and documents the result `10` (the README's example branch appears inverted — it prints the result when `isException` is true). MIT; 1 star; 8 commits; last commit 2025-02-10; no releases. Sources: https://github.com/workbunny/php-quickjs ; https://github.com/workbunny/php-quickjs/commits/main.atom

**joehoyle/php-quickjs.** "PHP bindings for QuickJS" — two commits (2020-12-18), an `ffi` directory and `test.php`, no README text and no licence shown; dead prototype. Source: https://github.com/joehoyle/php-quickjs

**wasm-php/quickjs.** "Run JavaScript in plain PHP." QuickJS compiled to a pinned WebAssembly binary (`quickjs.wasm`) and executed through the `wasm-php/wasm-php` package (in-memory interpreter by default, or ahead-of-time compilation of the wasm to `module.php` via `wasm2php`). Requires 64-bit PHP 8.4+. API: `QuickJS\QuickJS::create()`, `eval()`, `set()`/`get()`, `register_function()`, `eval_await()`, ES modules, promise-job draining; errors throw `QuickJS\QuickJSException`; results must be JSON-compatible (`undefined` unsupported). Limits: `max_bytes`/`max_result_bytes` (up to 16,777,216), `fuel`, memory 1–32 MiB, stack 16 KiB–1 MiB; the README notes these "reduce risk but are not an OS sandbox". GPL-3.0-or-later; 0 stars; 2 commits, the latest 2026-12-16 (four days before this snapshot). Usage: `$js = QuickJS\QuickJS::create(); echo $js->eval('6 * 7');`. Sources: https://github.com/wasm-php/quickjs ; https://github.com/wasm-php/quickjs/commits/main.atom

#### 3.1.6 Other PHP implementations

**phact-org/js2php** (transpiler, 2026). "A transpiler that converts JavaScript code to PHP with a comprehensive runtime library." Despite the identical name it is not a GitHub fork of `endel/js2php`; it was created in December 2025 ("Initial commit" 2025-12-10) and last updated 2026-01-08. Pipeline: `@babel/parser` -> `@babel/traverse` -> node conversion in `src/transform.js` -> PHP code generation, with a runtime under `php/` (`runtime.php`, `classes`, `globals`, `helpers`, and modules including `fs` and `http`). Documented transformations: variable declarations/assignments, function and method calls, object/array literals, operators with JavaScript semantics, and control-flow statements. The README gives no usage example and no feature matrix; it states that because objects, arrays, prototypes and operators are emulated in PHP, execution is "considerably slower than native PHP", and that the long-term plan is to generate idiomatic PHP. MIT; 0 stars; 6 commits; npm `@phact-org/js2php` 0.1.1 published 2026-01-08. Sources: https://github.com/phact-org/js2php ; https://raw.githubusercontent.com/phact-org/js2php/main/README.md ; https://registry.npmjs.org/@phact-org/js2php ; https://github.com/phact-org/js2php/commits/main.atom

**Utsav-Ladani/js-to-php-transpiler.** "A simple transpiler that converts JavaScript code to PHP." Single file or directory input with optional watch mode (`js2php ./src/app.js ./build/app.php`); published to npm as `js-to-php-transpiler`; MIT; 0 stars; one commit (December 2025). The README calls it "a fun experiment only. Not intended for production use." and does not list supported syntax. Source: https://github.com/Utsav-Ladani/js-to-php-transpiler

**pug-php/js-phpize.** "Convert js-like syntax to standalone PHP code." Not a JavaScript transpiler: it compiles JavaScript-*like* expressions used in templates (Pug/Phug) into PHP, e.g. `foo = { bar: { "baz": "hello" } }` becomes `$foo = array( "bar" => array( "baz" => "hello" ) );`. MIT; Composer `js-phpize/js-phpize`, 447,356 downloads (Packagist search). Listed here only because it appears in JS-to-PHP searches. Sources: https://github.com/pug-php/js-phpize ; https://packagist.org/search.json?q=js%20to%20php

**PECL v8.** "v8 JavaScript engine API for PHP" — an older, separate PECL extension exposing a native C++ V8 API to PHP (not the same codebase as v8js). Latest stable 0.2.2, 2018-03-01, PHP 7.1+; MIT; maintainers Bohdan Padalko and Stefan Siegl; no releases since 2018. Source: https://pecl.php.net/package/v8

**PECL spidermonkey.** "JavaScript engine for PHP" embedding Mozilla SpiderMonkey. Latest (and only stable line) 1.0.0, 2012-04-19, PHP 5.3.0+; PHP License 3.01; maintainer Christophe Robin. PECL states "This package is not maintained". Source: https://pecl.php.net/package/spidermonkey

**veewee/ext-wasm.** "Run webassembly from PHP" — a Rust PHP extension (`ext-php-rs`, wasmtime) exposing WebAssembly APIs to PHP; installed with `pie install veewee/ext-wasm`, prebuilt for PHP 8.2–8.6. It is not a JavaScript engine, but its `examples/quickjs` "shares JavaScript checkout rules between the browser and PHP, running them in QuickJS through WASI", i.e. a QuickJS wasm module can be driven from PHP through it. MIT; 31 stars; 233 commits; last commit 2026-11-24; API experimental. Sources: https://github.com/veewee/ext-wasm ; https://github.com/veewee/ext-wasm/commits/main.atom

**hiltonjanfield/js4php5.** An ECMAScript interpreter in PHP targeting Ecma-262 3rd edition, an indirect fork of the older j4p5 1.1 (via Symfony's j4p5bundle), relicensed to MIT. Source JavaScript is translated into PHP classes, cached to disk and executed (`JS::run($script, $id = null, $forceRecompile = false, $cacheToFile = true)`), with `defineObject()` exposing PHP functions/variables to JS and `callFunction()` calling into the last loaded script. Documented limitations: no `function()` or `eval()`, no regular-expression literals (RegExp is stubbed), no Unicode, no "magic semicolons", grammar deviations, and a bug where JavaScript array return values yield only the final value. MIT; 7 stars; 9 commits; last commit 2016-12-24; dormant. Sources: https://github.com/hiltonjanfield/js4php5 ; https://github.com/hiltonjanfield/js4php5/commits/master.atom

**mck89/peast.** "JavaScript parser written in PHP that generates AST from your code according to ECMAScript specification": parsing/tokenisation, traversal, selector queries and rendering back to code, with a `Peast::latest()` entry point. It does **not** execute JavaScript, so it is a building block for a transpiler rather than an implementation of one. BSD-3-Clause; PHP >= 5.4; 194 stars; v1.18.4 released 2026-12-18; actively maintained. Sources: https://github.com/mck89/peast ; https://repo.packagist.org/p2/mck89/peast.json

#### 3.1.7 PHP reverse direction (PHP -> JavaScript, PHP in JavaScript, PHP -> .NET)

These run PHP in a JavaScript environment or compile PHP elsewhere; none converts JavaScript into PHP.

**Uniter (`uniter/phptojs`).** "PHP-to-JavaScript transpiler" in the `uniter` GitHub organisation ("Uniter - PHP in the browser and Node.js"). The org splits the work across `phptojs` (transpiler), `phptoast` (PHP parser), `phpruntime`, `phpify`, `phpbin`, `dotphp` and `webpack-uniter-plugin`; org listing shows activity on `phptojs`, `phpbin`, `dotphp` and related repos through 2026 (latest 2026-12-07 for `phpbin`/`dotphp`, 2026-07-21 for `phptojs`). `phptojs` has 43 stars. I did not verify the PHP version coverage or licence from a fetched page. Sources: https://github.com/uniter ; GitHub search listing for "javascript to php transpiler"

**niklasvh/php.js.** "PHP to JavaScript converter and VM written in JavaScript": tokenises PHP, builds an AST, compiles to JavaScript, and runs it in the bundled JavaScript PHP VM; dynamic code (`eval`, lambdas) goes through the same pipeline. README: "This library reads PHP code and transforms it into JavaScript code which can be run in the PHP VM in this library". Test-driven against PHP's own suite (~670 tests); README notes only a fraction of module functions are implemented and the author describes it as a personal learning project not intended for applications. 864 stars, 117 forks, 443 commits; JavaScript code MIT, PHP files and tests under The PHP License 3.01. Source: https://github.com/niklasvh/php.js

**glayzzle/php-transpiler.** "Transpiler API to convert php-parser AST to a Javascript output", part of the Glayzzle ecosystem alongside a PHP runtime; `npm install php-transpiler`; BSD-3-Clause; 22 stars; 114 commits; activity around 2017 per the GitHub search listing. Source: https://github.com/glayzzle/php-transpiler

**locutus (formerly php.js).** Not a compiler: "~500 TypeScript implementations of standard library functions from PHP, Go, Python, Ruby, C, and more", importable per function (for example `import { sprintf } from 'locutus/php/strings/sprintf'`). MIT with an LGPL-2.1 exception for the PHP bcmath-derived files; 3.8k stars. Source: https://github.com/locutusjs/locutus

**WordPress Playground php-wasm.** "WordPress Playground builds the PHP interpreter to WebAssembly using Emscripten and a dedicated pipeline." Not a transpiler: the real PHP interpreter (one `.wasm` per PHP version, e.g. PHP 7.4, 8.2) runs in the browser or Node.js, with a small C PHP API module and a JavaScript PHP class (`writeFile()`, `run()`); HTTP requests are routed to `fetch()`. Docs page last modified 2026-12-08. Sources: https://developer.wordpress.org/playground/developers/architecture/wasm-php-overview/ ; search results

**PeachPie.** "PeachPie - the PHP compiler and runtime for .NET and .NET Core": compiles PHP into .NET assemblies, Roslyn-based, .NET Foundation member project. `LangVersion` accepts 5.4 through 8.5 (default 8.4); latest `Peachpie.NET.Sdk` 1.1.13; Apache-2.0; 2.5k stars. It is PHP -> .NET, not PHP -> JavaScript, and is listed because PHP-to-other-language compilers are often confused with JS-to-PHP converters. Source: https://github.com/peachpiecompiler/peachpie

### 3.2 Lua

#### 3.2.1 PaulBernier/castl — the largest JS -> Lua compiler

**What it is and who maintains it.** CASTL ("Compile Abstract Syntax Tree to Lua") is "a free and open source project" by Paul Bernier (GitHub `PaulBernier/castl`; npm `castl`). It compiles JavaScript to "Lua 5.2 or LuaJIT 2 code and run it". 379 stars, 30 forks, 188 commits.

**How it works.** Parsing is done by Esprima by default or Acorn with `--acorn`, producing a SpiderMonkey-compatible AST; `castl.js` converts the AST into Lua source; a runtime library lives in `lua/castl/` and is required by the generated code; the CLI (`bin/castl.js`) can compile and execute. ES6 is not parsed natively: `--babel` runs Babel first to turn ES6 into ES5. `eval()` and `Function()` are implemented by shipping a Lua-compiled copy of CASTL itself plus Esprima. Regular expressions require the **Lrexlib** PCRE binding (`lrexlib-pcre`). Optional features: annotations, heuristic numeric `for`-loop optimisation, Esmangle minification (`--mini`), debug comments, bytecode output, `--strict`, `--node` (basic Node `require` support) and `--cat`. `castl.js` itself is Node-independent and can run in Node or a browser.

**Coverage.** ES5 directly; ES6 only through the Babel pre-pass. The README's limitations list: "Many new ES6 features" are unsupported; `Map`, `Set` and similar objects are absent from the runtime and fail at runtime; property descriptors (enumerable/writable/configurable) are unsupported; there is "weak typing of JS when accessing attribute of an object" (e.g. `o[1]` vs `o["1"]`); Node.js `require` is "very basic". No support for ES2017+ syntax (async/await, etc.) is claimed anywhere in the README; Babel's ES2015 preset output would still land on the runtime's missing features.

**Semantics and interop.** The runtime library models JavaScript objects and arrays on top of Lua tables; Lua 5.2 and LuaJIT 2, the stated targets, use double-precision numbers throughout, so JavaScript's single `Number` type maps without an integer/float split (the README does not discuss numbers explicitly; this is an inference from the runtime targets). Lua 5.3, which introduced integers as a separate subtype, is explicitly "untested". Strings are Lua byte strings (no UTF-16 emulation is mentioned in the README). The README warns that "CASTL will always be slower than a native Lua script".

**Build and usage.** From the README: `git clone https://github.com/PaulBernier/castl && cd castl && npm install && sudo npm link`, or `sudo npm install castl -g`; Lua 5.2 or LuaJIT 2 and, for regexes, `luarocks install lrexlib-pcre`. Usage:

```
castl -v <file.js>       # compile, print, execute
castl file.js -o         # save compiled Lua to file.js.lua
castl file.js --babel    # transform ES6 first
```

**Limitations and known issues.** See Coverage: missing ES6/ES2015 runtime objects, no property descriptors, dynamic key typing, regex only through an external PCRE binding, minimal Node compatibility, performance penalty, and `eval` depends on a self-compiled parser.

**Status and licence.** LGPL-3.0. npm `castl` 1.2.4 released 2017-03-24; last commit 2017-03-24; no release since. Unmaintained.

**Sources.** https://github.com/PaulBernier/castl ; https://raw.githubusercontent.com/PaulBernier/castl/master/README.md ; https://github.com/PaulBernier/castl/commits/master.atom ; https://registry.npmjs.org/castl

#### 3.2.2 Roblox/js-to-lua — Babel-based JS/TS to Luau

**What it is and who maintains it.** "Conversion tool for migrating JS/TS code into Luau", published under the Roblox GitHub organisation and described as a read-only mirror; GitHub notes "This repository was archived by the owner on Oct 29, 2026. It is now read-only." 73 stars, 10 forks, 370 commits.

**How it works.** A Babel-based pipeline. Default parse settings include `jsx`, `typescript` and `classProperties`; transform defaults include `@babel/plugin-syntax-typescript` and `@babel/preset-react`; Flow is supported through supplied config files such as `babel-flow.config.json`. A CLI (`convert-js-to-lua`) takes input files or globs plus an output directory, preserves the input hierarchy and writes `.lua` files. Options include `--rootDir`, `--sha`, `--plugin` (local or npm add-ons) and Babel config overrides. Requires Node 16+ and separately installed Babel packages; built with `npm run build:prod`. No runtime or interpreter is included.

**Coverage.** No exhaustive compatibility list is published. Evidence on the repo page: JavaScript, TypeScript, JSX/TSX, class properties, optional Flow handling. No limitations section is present.

**Semantics and interop.** Output is **Luau**, Roblox's typed, gradually-typed Lua dialect (with its own standard library and type annotations), not Lua 5.1/5.2/5.3/5.4. Using the output outside Roblox would require Luau and a compatible environment. Details of how JavaScript values are represented are not described on the repository page fetched.

**Build and usage.** README command:

```
./js-to-lua/dist/apps/convert-js-to-lua/index.js \
  --input source-files/**/*.js source-files/**/*.ts \
  --output lua-source-files
```

**Limitations and known issues.** Archived and read-only; no feature matrix; no runtime behaviour documented; three Babel packages must be installed separately; no npm package or releases listed.

**Status and licence.** MIT. Last commit 2023-11-30; archived 2026-10-29.

**Sources.** https://github.com/Roblox/js-to-lua ; https://github.com/Roblox/js-to-lua/commits/main.atom

#### 3.2.3 wizzard0/js2lua — an ES5 semantics experiment with published test numbers

**What it is and who maintains it.** "Javascript to Lua translator" by Oleksandr Nikitin (GitHub `wizzard0/js2lua`, README dated 2015). The README calls it "an experiment with making a full-blown Javascript to Lua translator, preserving semantics and so on." 205 stars, 15 forks, 264 commits.

**How it works.** A "single-pass transpiler that directly generates Lua code from the Esprima AST, without any kind of IR". Generated code runs on stock LuaJIT 2.1+ with no C modules or VM changes. It does not bootstrap itself. Listed dependencies include `esprima`, `lua-date`, `lpeglj`, `ta-regex`, `ast-hoist`, `esutils` and `escodegen`. Ternary expressions are supported but each expands to four function calls plus a closure. It assumes a LuaJIT binary at `\bin\luajit\luajit`.

**Coverage.** Targets ES5 semantics; the README publishes its result on the ES5 test suite: "Passed: 3659 Failed: 7753 Cannot Translate: 138 Skipped: 175 Total: 11725". That is roughly 31% passing (3,659 / 11,725, my arithmetic). The README itself recommends `PaulBernier/castl` and `Etiene/js2lua` as more complete alternatives. No ES6+ support is claimed.

**Semantics and interop.** LuaJIT 2.1 numbers are doubles, matching JavaScript's `Number`; strings are Lua byte strings; no interop layer for host values is described. Callers run the generated Lua file in LuaJIT.

**Build and usage.** From the README:

```
node run.js something.js
luajit something.lua
node test\test.js test\sometestname.js
node test\test.js test\es5\**\*.js
```

**Limitations and known issues.** Self-described as "quick-and-dirty and cutting corners"; cannot bootstrap itself; the majority of ES5 tests fail; some tests are blacklisted via `LUA_SKIP`; fixed LuaJIT binary path assumption; ternary overhead.

**Status and licence.** MIT. Last commit 2018-02-20; no releases. Unmaintained.

**Sources.** https://github.com/wizzard0/js2lua ; https://github.com/wizzard0/js2lua/commits/master.atom

#### 3.2.4 Skydimo-Team/Lua-QuickJS — embedding QuickJS in Lua 5.4

**What it is and who maintains it.** "A Lua 5.4 C module that embeds the QuickJS JavaScript engine into Lua." Copyright 2026 Skydimo Team, MIT. It builds as `quickjs.dll` on Windows or `quickjs.so` on Linux. 0 stars, 1 fork, 7 commits.

**How it works.** A C module linking QuickJS (version 2025-09-13, ES2020+ per the README) into the Lua 5.4 runtime. API: `qjs.version`, `qjs.new({ memory_limit = ..., stack_size = ... })`, and context methods `eval`, `eval_module`, `call`, `set`, `get`, `memory_usage`, `gc`, `close`. Lua functions passed to JS become native JS callables; async/Promise jobs are supported through pending-job execution; cleanup is automatic via Lua's `__gc` metamethod. Value conversion: Lua `nil` <-> JS `undefined`; Lua tables become JS arrays or objects and vice versa; JS `null` becomes `nil`; `BigInt` is clamped to int64; integers outside +/-2^31 promote to float64. Limits: up to 256 Lua callbacks per context and recursion depth 64.

**Coverage.** The JavaScript coverage is whatever QuickJS provides: the README cites QuickJS 2025-09-13 and "ES2020+". So async/Promise, modules (`eval_module`), BigInt (with the int64 clamp) and modern syntax are available; `Proxy`, `Reflect`, generators and weak collections come from QuickJS, not from any Lua-side reimplementation. No test suite results are published.

**Semantics and interop.** Numbers: Lua 5.4 has integer and float subtypes; the binding promotes integers outside 32-bit range to float64 and clamps BigInt to int64 — a lossy mapping for both directions. Strings: Lua byte strings vs JS UTF-16 strings; the README page fetched does not discuss encoding conversion. Objects: Lua tables map to JS arrays/objects; identity/prototype details beyond that are not documented. Errors/async: pending-job execution is described, but no exception mapping table is given. Garbage collection: Lua's `__gc` closes contexts; QuickJS manages its own heap.

**Build and usage.** Lua 5.4.x only; CMake 3.20+, GCC 10+ with C17, Ninja 1.10+. README example:

```lua
local qjs = require("quickjs")
local ctx = qjs.new()
local result = ctx:eval("1 + 2")           -- 3
```

Further examples show `set`/`get`, `call`, Lua callbacks retaining state across calls, and `close()`.

**Limitations and known issues.** Lua 5.4.x only (no 5.1/LuaJIT/5.3); 32-bit integer promotion and BigInt clamping; 256-callback and depth-64 limits; no releases; 0 stars; 7 commits with Chinese commit messages; README does not document an error/exception model in the text fetched.

**Status and licence.** MIT. Last commit 2026-03-24 (commits on 2026-03-18 and 2026-03-24); newly created, essentially unused.

**Sources.** https://github.com/Skydimo-Team/Lua-QuickJS ; https://github.com/Skydimo-Team/Lua-QuickJS/commits/master.atom

#### 3.2.5 Other JavaScript -> Lua transpilers

**Colony (`seanjensengrey/colony-js`; originally `timcameronryan/colony-js`).** "Colony compiles JavaScript to Lua 5.1 source code, that requires only a small support library." Posted to Hacker News by its author `timcameronryan` on 2011-10-26 as a "proof-of-concept" "source-to-source compiler" for embeddable JavaScript where V8 would be too large. The compiler is written in CoffeeScript (`colonize.coffee`) using the `jast` library (parser base credited to UglifyJS). Compiled programs need `lib/colony-js.lua`, Lua 5.1, `bitop` and Lua's `debug` library; it uses `debug` to replace the intrinsic metatables of functions, strings, booleans and numbers (which breaks Lua code relying on normal string metatables). JavaScript methods compiled to Lua take `this` as their first argument; arrays are zero-based; modules use a CommonJS-like global `require` and must also be compiled with Colony. README: experimental, full ES5 support still a roadmap goal. MIT; 17 stars; 32 commits; last commit 2011-10-26. Sources: https://github.com/seanjensengrey/colony-js ; https://github.com/seanjensengrey/colony-js/commits/master.atom ; https://news.ycombinator.com/item?id=3160106

**pkuleon/javascript-to-lua.** "A JavaScript to Lua source compiler", described as a renamed continuation of tcr's now-removed lua-colony project; npm package `js-to-lua` ("This project compiles JavaScript to Lua 5.1 source code, and uses a small runtime library."). Same architecture as Colony (Lua 5.1, `colony-lib.lua`, `this` as first argument, zero-based arrays, `debug`-based metatable replacement, precompiled modules). Usage: `npm install -g js-to-lua` then `js-to-lua examples/helloworld.js --bundle | lua`. MIT; 35 stars; 10 commits; npm 0.0.3 released 2014-02-27; last commit 2014-03-16. Sources: https://github.com/pkuleon/javascript-to-lua ; https://github.com/pkuleon/javascript-to-lua/commits/master.atom ; https://registry.npmjs.org/js-to-lua

**Etiene/js2lua.** "MiniJavascript to Lua transpiler" — "Translates a tiny subset of Javascript to Lua." A school project at ENSTA Bretagne by Etiene Dalcol, Gurvan Le Bleis and Eric Mourre; dependencies Lua 5.1, luarocks, lpeg 0.10 and lxsh >= 0.8.6. No usage example or feature list is shown; 17 stars; 28 commits; last commit 2015-05-31; no licence file shown. Sources: https://github.com/Etiene/js2lua ; https://github.com/Etiene/js2lua/commits/master.atom

**ark120202/babel-lua.** "JavaScript to Lua compiler powered by Babel": a Babel preset (`babel-lua-preset`, based on `babel-preset-es2015`, incompatible with `babel-preset-env`) plus runtime (`import 'babel-lua-runtime'`). Archived by its owner on 2020-10-25 with the note "This package is not in-development anymore. Check out TypeScriptToLua instead." ES2015 is the preset baseline; npm modules must be ES6 modules; no Lua version target is stated in the README. MIT; 15 stars; 85 commits. Sources: https://github.com/ark120202/babel-lua ; https://github.com/ark120202/babel-lua/commits/master.atom

**jspicl/jspicl.** "A JavaScript to PICO-8 Lua transpiler. Write your PICO-8 games in JavaScript!" A monorepo with `@jspicl/core` (`jspicl(source)` returns `code` and `polyfills`; repository topics include `ast` and `esprima`) and `@jspicl/cli` (`jspicl src/game.js output.p8`). Targets PICO-8's restricted Lua dialect, not general Lua. MIT; 71 stars; 108 commits; Node.js 22+; last commit 2026-08-11, with the most recent commits being dependency bumps (the project is maintained at least for dependencies). Sources: https://github.com/jspicl/jspicl ; https://github.com/jspicl/jspicl/commits/main.atom ; https://github.com/search?q=javascript+to+lua+transpiler&type=repositories

**Grovvik/js2lua.** "A robust, enterprise-grade JavaScript-to-Lua AST compiler" — "Transpiles modern ECMAScript (ES6+) syntax directly into executable Lua code." Acorn parses to ESTree; the compiler recursively rewrites nodes into Lua (classes with `extends`/`super`, `let`/`const`/`var` to `local`, loop emulation via `repeat ... until true`, inlined `push`/`pop`/`shift`/`unshift`/`join`, `import`/`export` to `require`, optional 0-based index adjustment, "safe operators"); an embedded runtime is prepended. CLI: `node bin/cli.js <input-file.js>`; API: `import { compile } from 'js2lua'`. No Lua version target is stated and there is no npm registry listing. MIT; 3 stars; 6 commits; last commit 2026-07-12. These claims come from the README only; there is no test evidence beyond its own `npm run test` description. Sources: https://github.com/Grovvik/js2lua ; https://github.com/Grovvik/js2lua/commits/main.atom

**Continuum (unverified).** The JavaScript engines zoo index (zoo.js.org) lists "Continuum" as a "Self-hosting JavaScript to Lua compiler with a runtime library and eval()", dated 2014-06-25, written in JavaScript. The zoo page is rendered client-side and could not be fetched, and no repository, author or licence could be found (see Section 6). It is therefore not counted among verified implementations.

#### 3.2.6 Embedded engines and bridges in Lua

**polyplug-loader-js (LuaRocks, by CorrM).** "polyplug JavaScript (QuickJS) bundle loader for LuaJIT hosts": loads JavaScript plugin bundles on QuickJS, each inside its own isolated VM, with hot reload; ships a prebuilt `libpolyplug_js` loader for Linux, macOS and Windows and depends on the `polyplug` rock. Hosted at https://github.com/polyplug/polyplug. MIT; LuaRocks version 0.1.3-1 (listed as "165 days ago" on 2026-12-20); 31 downloads. No usage example or Lua version table is shown on the rock page beyond "LuaJIT hosts". Sources: https://luarocks.org/modules/corrm/polyplug-loader-js ; https://luarocks.org/search?q=quickjs

**zaherm/lua-v7.** "Run JavaScript inside Lua, binding to v7 JavaScript engine" — a Lua binding for Cesanta's v7 engine. API: `v7.create()`, `v7.version()`, `ctx:exec(code)` (returns a status code plus result), `ctx:apply(func [, args])` (calls a global function; Lua functions cannot be passed as arguments); status codes `v7.OK`, `v7.EXCEPTION`, `v7.SYNTAX_ERROR`, `v7.AST_TOO_LARGE`; automatic Lua<->JS conversion including tables to JS objects and JS arrays to Lua tables. GPL-3.0; 0 stars; 14 commits; 2017; sparse documentation. Source: https://github.com/zaherm/lua-v7

**padicao2010/luaduk.** "Simple lua binding for Duktape", targeting Duktape v2.0.3 and Lua v5.3.4. API: `lduk.new()`, `lduk.free(ctx)`, `lduk.eval(ctx, jsstring)` (documented as "WARNING: NO RETVALS."), `lduk.pushinteger/pushnumber/pushstring`, `lduk.call(ctx, nargs)`, `lduk.popinteger/popnumber/popstring`, `lduk.pushfunc(ctx, "a")`; conversion is explicit and typed. 1 commit; 1 star; 2017; no licence shown. Source: https://github.com/padicao2010/luaduk

**katlogic/lv8.** "V8 for Lua" — C++ binding files (`binding.cpp`, `lv8.cpp`, `lv8.h`, `lv8.hpp`, `macros.hpp`, `pudata` submodule). No README content, no documented API, no licence shown. 13 stars; 44 commits; last commit 2014-10-18 ("Update to latest v8"). Sources: https://github.com/katlogic/lv8 ; https://github.com/katlogic/lv8/commits/master.atom

**Shir0ha/luv8.** "Panorama V8 support for lua" — not a general Lua binding: it is a bridge to the JavaScript runtime inside Valve's Panorama UI (CS:GO/CS2 panels such as `CSGOHud`), written in MoonScript with generated `panorama.lua`. It opens a panel's `globalThis`, wraps JS values in a `PersistentProxy` metatable (objects/arrays/functions by reference, primitives copied), and exposes `panorama.open`, `runScript`, `loadstring`, `pairs`, `ipairs`, `len`, `type`, etc. Limitations noted: 0-based array indexing, `#arr` does not work on LuaJIT, `runScript` untested in CS2, no caching. 18 stars; 86 commits; last commit 2024-06-30; no licence shown. Sources: https://github.com/Shir0ha/luv8 ; https://github.com/Shir0ha/luv8/commits/main.atom

**joehinkle11/QuickJs (name trap).** Despite the name, this is not the QuickJS engine: it is a Solar2D (formerly Corona SDK) plugin that runs a JavaScript string on HTML5 builds and a Lua fallback function everywhere else — the page "doesn't document an embedded QuickJS engine; the documented behavior is browser JavaScript on HTML5 with Lua fallback elsewhere". Zlib; 9 stars; 9 commits; 2020. Source: https://github.com/joehinkle11/QuickJs

**Tencent/ScriptX.** Not a Lua module, but the closest thing to a maintained abstraction layer covering both languages: "A versatile script engine abstraction layer" in C++ with backends done for V8, JavaScriptCore, Node.js, QuickJS, WebAssembly **and Lua** (CPython, YARV and Mono are listed as todo). It offers a unified API, native function/class binding, type conversion and exception interoperability across engines. Apache-2.0; 511 stars; 87 commits; last commit 2024-09-23. Sources: https://github.com/Tencent/ScriptX ; https://github.com/Tencent/ScriptX/commits/main.atom

**LuaRocks and GitHub searches.** LuaRocks searches for `quickjs`, `v8`, `javascript` and `duktape` returned only `polyplug-loader-js` as an engine-embedding rock (plus regex/JSON/promise utility libraries); GitHub repository searches for Lua JS-engine bindings returned `Skydimo-Team/Lua-QuickJS`, `polyplug`, `zaherm/lua-v7`, `padicao2010/luaduk`, `katlogic/lv8`, `Shir0ha/luv8`, `joehinkle11/QuickJs` and nothing else notable. No pure-Lua JavaScript interpreter or parser was found. Sources: https://luarocks.org/search?q=quickjs ; https://luarocks.org/search?q=v8 ; https://luarocks.org/search?q=javascript ; https://luarocks.org/search?q=duktape ; the GitHub search URLs in Section 5

#### 3.2.7 Lua reverse direction (Lua -> JavaScript, Lua VMs in JavaScript)

**Fengari (`fengari-lua/fengari`).** "The Lua VM written in JS ES6 for Node and the browser" — a rewrite of the Lua C library (parser, VM, base libraries) in JavaScript, implementing Lua 5.3 semantics. It exposes a JS API mirroring the Lua C API (`lua`, `lauxlib`, `lualib`, `luaconf`); strings are `Uint8Array` byte arrays; integers are 32-bit while floats are doubles; garbage collection relies on JavaScript's GC. Missing or different: `lua_gc`/`collectgarbage`, weak tables, `__gc` metamethods; `io` and several `os` functions are Node-only or unimplemented; `package.jspath` replaces `package.cpath`. MIT; 2.0k stars; 1,315 commits; npm `fengari` 0.1.5 released 2025-12-26; last commit 2025-12-26 by daurnimator. Sources: https://github.com/fengari-lua/fengari ; https://github.com/fengari-lua/fengari/commits/master.atom ; https://registry.npmjs.org/fengari

**wasmoon (`ceifa/wasmoon`).** "A real lua 5.4 VM with JS bindings made with webassembly": compiles the official Lua source to WebAssembly and adds a JS abstraction layer (`LuaFactory`, `createEngine()`, `doString()`, `lua.global.get()`), working in Node.js, Deno and browsers. The README contrasts it with Fengari (which rewrites Lua in JS): Wasmoon reports faster pure-Lua execution (heap-sort benchmark 15.267 ms vs 389.923 ms) at a larger size (393 kB / 130 kB gzipped vs Fengari's 214 kB / 69 kB). Limitations: `null` injected as userdata evaluates as true in Lua; awaiting inside a JS-to-Lua callback is unsupported ("cannot resume dead coroutine", "attempt to yield across a C-call boundary"); bundlers may need Node-module fallbacks. ISC; 721 stars; 216 commits; npm `wasmoon` 1.16.0 released 2023-12-08. Sources: https://github.com/ceifa/wasmoon ; https://registry.npmjs.org/wasmoon

**mherkender/lua.js.** "An ECMAscript framework to compile and run Lua code, allowing Lua to run in a browser or in Flash": a source-to-source compiler (`lua2js`) that translates Lua directly into JavaScript, with `lua+parser.js` for in-browser parsing via `lua_load()`. Generated Lua functions return arrays for multiple returns; tables are JavaScript objects divided by key type; ActionScript output is also supported (`lua.as`). Usage: `./lua2js input.lua output.js`, then include `lua(.min).js`. 609 stars; 73 forks; 174 commits; licence and last commit date not shown on the page fetched. Source: https://github.com/mherkender/lua.js

**basicer/lua2js.** "Lua to JavaScript Transpiler" / "A Lua parser and standard library targeting the Mozilla Parser API AST": a peg.js-based Lua parser emits a Mozilla Parser API AST plus a runtime standard library, then JavaScript. npm `lua2js`. README limitations: long strings/comments break on internal `]]`; no `goto`/labels, `_ENV`/`_G`, `coroutine`, `debug`, `package`/`require`, code loading or pattern matching; `string.format` weaker than Lua's; `bit32` incomplete; `getmetatable`/`setmetatable` limited. MIT; 76 stars; 13 forks; 138 commits; last commit 2022-01-11. Sources: https://github.com/basicer/lua2js ; https://github.com/basicer/lua2js/commits/master.atom

**teoxoy/lua-in-js.** "A Lua to JS transpiler/runtime. This library is a rewrite of Starlight with a lot of improvements." API: `createEnv()`, `parse()`/`parseFile()`, `loadLib`/`extendLib`; unsupported: coroutine, debug, utf8 and io libraries, `package.cpath`, `package.loadlib`, `string.dump`/`pack`/`unpack`, `os.clock`/`execute`/`getenv`/`remove`/`rename`/`tmpname`. MIT; 107 stars; 21 forks; 42 commits; archived 2025-09-26; last commit 2025-08-26. Sources: https://github.com/teoxoy/lua-in-js ; https://github.com/teoxoy/lua-in-js/commits/master.atom

**spaceflint7/loulabelle.** "Compiler (transpiler) from Lua 5.2 to JavaScript" — seen only in a GitHub search result listing (22 stars, last updated 2018); the repository page was not fetched, so no licence or coverage detail is confirmed. Source: GitHub search listing https://github.com/search?q=javascript+to+lua+transpiler&type=repositories

---

## 4. Gaps and observations

### 4.1 What no implementation does well

- **Modern ECMAScript in a transpiler.** No JS -> PHP or JS -> Lua transpiler implements ES2015+ semantics natively. The farthest along on PHP is `endel/js2php` (a listed ES6 *syntax* subset with a small compatibility runtime, frozen in 2018); on Lua it is `CASTL` (ES5, with ES6 only through a Babel ES6 -> ES5 pre-pass and missing `Map`/`Set`, property descriptors and more). None documents generators, async/await, `Proxy`/`Reflect`, `Symbol`, `BigInt`, typed arrays, `WeakMap`/`WeakSet`, ES modules (real module loading, not just `require` rewriting), `for await`, or rest/spread beyond what Babel would lower. `Roblox/js-to-lua` handles TypeScript/JSX but targets Luau and is archived.
- **Conformance evidence.** Only two projects publish any conformance data: `phasis` (self-reported 100% on a pinned test262 revision — manual CI, old snapshot in `COMPAT.md`, skipped feature families configurable) and `wizzard0/js2lua` (self-reported 3,659/11,725 ES5 tests). No JS -> PHP transpiler publishes a test262 or ES5-test-suite result at all.
- **Real JavaScript inside Lua.** There is no mature embedder. The only modern binding (`Skydimo-Team/Lua-QuickJS`) has 0 stars, 7 commits and is Lua 5.4 only; the V8 bindings are from 2014 (`lv8`) or game-specific (`luv8`); `lua-v7` and `luaduk` are single-purpose 2017 experiments. There is no Lua equivalent of `v8js` or of PHP's FFI bindings.
- **Pure-host interpreters.** Lua has none. PHP has `phasis` (young, 2 stars, claims complete semantics and is ~100x slower than V8 by its own statement) and `js4php5` (ES3-era, incomplete).
- **Maintenance.** Every JS -> PHP transpiler and every general-purpose JS -> Lua transpiler is unmaintained or unproven: `endel/js2php` (2018), `jakubkulhan/js2php` (2012), `CASTL` (2017), `colony` (2011), `pkuleon` (2014), `wizzard0/js2lua` (2018), `babel-lua` (archived 2020), `Roblox/js-to-lua` (archived 2026). The newest entries (`phact-org/js2php`, `Grovvik/js2lua`, `Utsav-Ladani/js-to-php-transpiler`) have 6, 6 and 1 commits respectively.

### 4.2 Common failure modes and hard problems

These are the places where JavaScript semantics collide with PHP and Lua; they are drawn from the documented limitations of the projects above (CASTL, Colony, wizzard0, js4php5, jakubkulhan, v8js) and from the languages' type models. Where a point is my analysis rather than a project's documented limitation, it is marked [analysis].

**Numbers.**
- JavaScript has one numeric type, an IEEE-754 double; PHP has separate int (64-bit on typical builds) and float types, and Lua 5.1/5.2/LuaJIT have only doubles while Lua 5.3+ splits integers and floats into subtypes. `wizzard0/js2lua` and `CASTL`'s Lua 5.2/LuaJIT targets get JS numbers "for free" because the host numbers are doubles too; `CASTL` explicitly leaves Lua 5.3 untested, and Lua 5.3+/5.4 arithmetic (`1/2` vs `1//2`, integer overflow wrapping, `math.type`) will not match JS unless the generator avoids integer-typed results. `Lua-QuickJS` shows the problem from the embedding side: it promotes integers outside 32-bit range to float64 and clamps BigInt to int64.
- `v8js` documents that 64-bit PHP integers lose precision in JS beyond the 52-bit mantissa (roughly 15 significant decimal digits).
- [analysis] Bitwise operators in JS coerce to 32-bit integers and return signed 32-bit results; `>>>`, `-0`, `NaN`/`Infinity` propagation, `Number.MAX_SAFE_INTEGER`, and `parseInt`/`toString(radix)` edge cases all need explicit emulation on both hosts.

**Strings.**
- JavaScript strings are sequences of UTF-16 code units: `.length`, `charCodeAt`, indexing and `slice` count code units, and lone surrogates are legal. PHP strings are byte strings (with `mbstring` as an add-on for Unicode text) and Lua strings are byte strings with no built-in Unicode. [analysis] A faithful transpiler must either store strings as arrays of 16-bit units with helper functions or accept behavioural differences for non-BMP characters and `length`; none of the transpilers found documents UTF-16 emulation. `js4php5` lists "no Unicode support" as a limitation; `v8js` and QuickJS handles the conversion at the engine boundary instead.

**Objects and prototypes.**
- JS objects have prototype chains and per-property attributes (writable/enumerable/configurable) plus accessors. `CASTL` documents that property descriptors are unsupported and that object keys are weakly typed (`o[1]` vs `o["1"]`). PHP has no prototypes; arrays are ordered maps with value (copy-on-write) semantics; PHP objects are handles (reference semantics) since PHP 5/7, but dynamic properties and property hooks (PHP 8.4) are not the same as descriptors. Lua tables have metatables (`__index`, `__newindex`) which can model prototypes, but per-property attributes require proxy tables or side tables. `jakubkulhan/js2php` models JS objects as `stdClass` records with `properties`, `attributes`, `getters`, `setters` and `prototype`; `v8js` maps PHP objects to live-bound JS objects but exports PHP arrays by value.
- [analysis] `this` binding rules (method calls, `call`/`apply`/`bind`, arrow functions capturing lexical `this`, `new` target) require careful lowering. Colony and pkuleon compile JS methods to Lua functions whose first argument is `this`, which changes the calling convention across the JS/Lua boundary.

**Arrays.**
- JS arrays are objects: sparse holes, writable `length`, `Array.prototype` methods, extra named properties. PHP arrays are ordered maps that copy on assignment; a JS array reference stored in two variables in JS must still alias after transpiling to PHP unless arrays are boxed in objects (the `phact-org/js2php` README states that objects, arrays, prototypes and operators are emulated in PHP). Lua tables cannot distinguish an array from a dictionary, a table with holes has undefined `#` length, and Lua indices are 1-based; Colony, pkuleon and `Lua-QuickJS` document zero-based/one-based mismatch handling. `v8js` documents that sparse or associative PHP arrays do not get `Array.prototype` methods.

**Closures.**
- JS closures capture variables by reference (upvalues) and are hoisted with function declarations; `var` is function-scoped and hoisted, `let`/`const` are block-scoped with a temporal dead zone. Lua closures also capture upvalues by reference, which is the easier mapping; PHP anonymous functions capture by value unless `use (&$x)` is used, so a transpiler must analyse captured variables and add by-reference captures. [analysis]

**Exceptions.**
- JS has `try`/`catch`/`finally` with catch-by-value and `throw` of any value. PHP exceptions must be `Throwable`; Lua has no native try/catch and uses `error()`/`pcall()`/`xpcall()` (LuaJIT 2.1 has no `pcall`-free try/catch either, and Lua 5.1/LuaJIT coroutines cannot yield across `pcall`). `v8js` maps script errors to `V8JsScriptException`/`V8JsTimeLimitException`/`V8JsMemoryLimitException` and does not propagate PHP exceptions into JS unless `FLAG_PROPAGATE_PHP_EXCEPTIONS` is set. `Grovvik/js2lua` mentions "try/catch handling", but no transpiler documents a complete `finally` semantics.

**`eval` and `Function`.**
- `eval`/`new Function` need a JavaScript parser and compiler at runtime. `CASTL` ships a Lua-compiled copy of itself plus Esprima; `jakubkulhan/js2php` ships a precompiled runtime image containing `JSParser` and `JSCompiler`; `hiltonjanfield/js4php5` lists `function()` and `eval()` as not implemented; `endel/js2php` does not mention them. With an embedded engine (`v8js`, QuickJS bindings, `phasis`) `eval` works because a full engine is present.

**Regular expressions.**
- JavaScript regexes are not Lua patterns: `CASTL` requires the external Lrexlib PCRE binding; `js4php5` does not implement regex literals at all; Lua's own pattern matching lacks alternation, quantifiers over groups, lookaround and flags. On PHP, `preg_*` (PCRE) is close to JavaScript regexes but not identical (Unicode mode, `lastIndex`/`g` behaviour, named groups, UTF-16 indexing). [analysis]

**Async and generators.**
- PHP's request model has no event loop; PHP 8.1+ Fibers could map generators/async-await, but no transpiler does this (only `phasis` provides an event loop, because it is a full engine). Lua coroutines are a natural fit for generators and async/await, but none of the JS -> Lua transpilers found implements them, and Lua 5.1/LuaJIT coroutine-yield restrictions across `pcall`/C boundaries are a known obstacle. [analysis]

**Garbage collection and object identity.**
- PHP uses reference counting plus a cycle collector; object handles preserve identity, arrays are values. Lua uses a tracing incremental collector; tables are reference types. Embedded QuickJS/V8 engines bring their own heaps and need explicit cross-heap handles: `Lua-QuickJS` uses Lua's `__gc` to free contexts and limits callbacks to 256 per context; `v8js` returns JS objects as `V8Object` handles; `eddmann/php-quickjs` exposes live PHP objects as opaque handles and marshals values via MessagePack. [analysis] Weak references (`WeakMap`, `WeakSet`, `WeakRef`) cannot be emulated faithfully on hosts without weak tables/weak maps: Fengari's own README lists "weak tables" as missing in the reverse direction.

**Modules.**
- JavaScript ES modules (live bindings, hoisting, `import.meta`) and CommonJS (`require`, `module.exports`) have no direct counterpart in PHP includes/Composer autoloading or Lua `require`/`package.path`. `CASTL`'s `--node` support is "very basic"; Colony modules must all be compiled with Colony; `v8js` provides a CommonJS-style `require` via `setModuleLoader`; `phasis` implements ES modules including `node_modules` resolution and CommonJS packages.

### 4.3 What a new JS -> PHP or JS -> Lua converter would have to solve

1. **A modern parser front end.** Something like `mck89/peast` (PHP, BSD-3) or Babel/Acorn already solves parsing; the gap is everything after the AST.
2. **A value model that keeps JavaScript types distinct from host types.** At minimum: a boxed JS object with internal slots (prototype, extensibility, own-property descriptors, accessors), a separate representation for arrays and array-likes, a `Symbol` key type, a UTF-16 string representation (or a documented compatibility subset), a number strategy that is consistent with `Number` (doubles) while still implementing 32-bit integer coercion for bitwise operators, `BigInt` as an arbitrary-precision integer (PHP has `ext-bcmath`/GMP; Lua 5.3+ has native integers but only 64-bit, Lua 5.1/5.2 has none), and explicit handling of `undefined` vs `null` vs missing property.
3. **Reference semantics in a value-semantics host.** PHP arrays copy on assignment, so JS arrays and objects must become handle types (objects or wrapper classes) to preserve aliasing; Lua tables already have reference semantics and metatables can model prototypes, but 0-based array indexing and the array/table ambiguity need a runtime convention.
4. **Closures and scope.** Capture analysis for PHP by-reference `use`, `this`/`arguments`/`new.target`/arrow-function lexical `this`, hoisting, and TDZ for `let`/`const`.
5. **Exception lowering.** `try`/`catch`/`finally` with arbitrary thrown values onto PHP exceptions or Lua `pcall`/`error`; and a decision on how exceptions cross the host boundary. For generators/async-await on Lua, coroutine-based lowering that respects `pcall`/C-boundary yield rules; on PHP, Fibers plus an event loop.
6. **A runtime standard library** covering `Array.prototype`, `String.prototype`, `Object`, `JSON`, `Math`, `Date`, `RegExp`, `Map`/`Set`, `Promise`, `Symbol`, `Proxy`/`Reflect`, typed arrays, `Error` types, and the global functions — the largest part of the work. `CASTL`, `endel/js2php` and `phact-org/js2php` all ship a partial runtime and all list missing pieces; `phasis` claims a complete one.
7. **Runtime `eval`.** Either ship the parser/compiler in the target language (as CASTL and jakubkulhan/js2php do) or accept that `eval`/`Function` are unsupported.
8. **Regex.** Either emit calls to PCRE (`preg_*` in PHP; Lrexlib in Lua) with a JS-flavoured wrapper handling flags, `lastIndex` and UTF-16 indices, or write a small backtracking engine.
9. **Interop and safety boundaries.** A bridge for host calls (PHP: `v8js`-style live object binding, closures; Lua: Lua-QuickJS-style `set`/`get`/`call`), plus resource limits (execution time, memory, stack) if untrusted code is the use case; `phasis`, `eddmann/php-quickjs` and `Lua-QuickJS` each document partial limits.
10. **Conformance testing.** Nothing short of running test262 (or at least the ES5 suite plus selected ES2015+ tests) would establish coverage; only `phasis` and `wizzard0/js2lua` publish any suite results today.

The pragmatic conclusion: for PHP, embedding V8 (`v8js`) or QuickJS (`eddmann/php-quickjs`, `wasm-php/quickjs`) is the only way to get full JavaScript semantics now, with `phasis` as the only pure-PHP engine worth watching; for Lua, embedding QuickJS (`Skydimo-Team/Lua-QuickJS`) is the only current option, and source-to-source conversion remains limited to ES5-era subsets (`CASTL`) or Luau-only tooling (`Roblox/js-to-lua`).

---

## 5. Sources

All URLs were fetched on 2026-12-20. Web search was used only for discovery; every factual claim in this document is attributed to a fetched URL below.

**PHP — transpilers**
- https://github.com/endel/js2php — repository page: README, licence, stars, feature list, usage.
- https://raw.githubusercontent.com/endel/js2php/master/package.json — version 0.1.7, espree dependency, bin entry.
- https://github.com/endel/js2php/commits/master.atom — last commit 2018-09-25.
- https://registry.npmjs.org/js2php — version history, 0.1.7 released 2018-09-25.
- https://api.github.com/repos/endel/js2php — created 2014-09-07, pushed 2019-05-04, stars, licence.
- https://github.com/phact-org/js2php — repository page and README.
- https://raw.githubusercontent.com/phact-org/js2php/main/README.md — pipeline, runtime description, limitations, roadmap.
- https://raw.githubusercontent.com/phact-org/js2php/main/package.json — `@phact-org/js2php` 0.1.1, Babel dependencies.
- https://registry.npmjs.org/@phact-org/js2php — npm publication 2026-01-08.
- https://github.com/phact-org/js2php/commits/main.atom — first commit 2025-12-10, last 2026-01-08.
- https://github.com/jakubkulhan/js2php — repository page and README.
- https://github.com/jakubkulhan/js2php/commits/master.atom — last commit 2012-07-29.
- https://github.com/Utsav-Ladani/js-to-php-transpiler — repository page and README.
- https://github.com/pug-php/js-phpize — repository page and README.
- https://packagist.org/search.json?q=js%20to%20php — `js-phpize/js-phpize` download count; other JS-to-PHP-adjacent packages.

**PHP — embedded engines and pure-PHP interpreters**
- https://github.com/phpv8/v8js — repository page and README summary, API, type mapping.
- https://raw.githubusercontent.com/phpv8/v8js/php8/README.md — PHP 8.0+/V8 9.0+ requirements, usage snippet, mapping details.
- https://github.com/phpv8/v8js/branches — `php8` is the default branch, updated 2026-04-19.
- https://github.com/phpv8/v8js/commits/php8.atom — commit dates 2025–2026.
- https://github.com/phpv8/v8js/releases — release list (2.1.1 latest on the GitHub releases page).
- https://pecl.php.net/package/v8js — release dates (2.1.2 on 2020-08-21), maintainers, licence.
- https://pecl.php.net/package-search.php?pkg_name=javascript&submit=Search — PECL packages for JavaScript: jsmin, spidermonkey, v8, v8js.
- https://pecl.php.net/package-search.php?pkg_name=v8&submit=Search — PECL v8 and v8js.
- https://pecl.php.net/package-search.php?pkg_name=js&submit=Search — PECL v8js.
- https://pecl.php.net/package/v8 — PECL v8 0.2.2 (2018-03-01), maintainers, licence.
- https://pecl.php.net/package/spidermonkey — PECL spidermonkey 1.0.0 (2012-04-19), unmaintained notice, licence.
- https://github.com/standa/php-v8js — PIE wrapper description, pinned upstream commit, prebuilt binaries, limitations.
- https://bellard.org/quickjs/ — QuickJS project page: "supports the ES2025 specification", latest release 2026-06-04, MIT, Fabrice Bellard (copyright also credited to Charlie Gordon); basis for the engine description in Section 3.1.5.
- https://github.com/eddmann/php-quickjs — repository page and README.
- https://github.com/eddmann/php-quickjs/commits/main.atom — last commit 2026-06-26.
- https://github.com/xtrime-ru/php-quickjs — fork page and README.
- https://github.com/zoonru/puphpeteer — uses xtrime-ru/php-quickjs, PHP 8.4+.
- https://github.com/workbunny/php-quickjs — repository page and README.
- https://github.com/orgs/workbunny/repositories?type=all — repository listing (php-quickjs description).
- https://github.com/workbunny/php-quickjs/commits/main.atom — last commit 2025-02-10.
- https://github.com/joehoyle/php-quickjs — repository page.
- https://github.com/joehoyle/php-quickjs/commits/master.atom — 2 commits, 2020-12-18.
- https://github.com/wasm-php/quickjs — repository page and README.
- https://github.com/wasm-php/quickjs/commits/main.atom — 2 commits, 2026-12-16.
- https://packagist.org/search.json?q=quickjs — `wasm-php/quickjs`, `zoon/puphpeteer`, `eddmann/terrarium` listings.
- https://github.com/veewee/ext-wasm — repository page and README.
- https://github.com/veewee/ext-wasm/commits/main.atom — last commit 2026-11-24.
- https://github.com/inline0/phasis — repository page and README, feature claims, test262 claim.
- https://phasis.inline0.dev/docs/ — documentation: architecture, requirements, usage, limits, performance, claims.
- https://github.com/inline0/phasis/commits/main.atom — last commit 2026-11-08.
- https://raw.githubusercontent.com/inline0/phasis/main/COMPAT.md — test262 snapshot 2026-10-31 (53,616/53,616), caveats.
- https://repo.packagist.org/p2/phasis/phasis.json — v0.15.0 released 2026-11-08, PHP requirement, licence.
- https://packagist.org/search.json?q=javascript%20engine — `phasis/phasis` download count, `fusio/adapter-v8`, `standa/php-v8js`.
- https://github.com/hiltonjanfield/js4php5 — repository page and README.
- https://github.com/hiltonjanfield/js4php5/commits/master.atom — last commit 2016-12-24.
- https://github.com/mck89/peast — repository page and README.
- https://github.com/mck89/peast/commits/master.atom — last commit 2026-12-18.
- https://repo.packagist.org/p2/mck89/peast.json — v1.18.4 released 2026-12-18, PHP >= 5.4, licence.
- https://packagist.org/search.json?q=js2php — `psf1/js4php5` and other jsphp-named packages.
- https://github.com/search?q=php-quickjs&type=repositories — php-quickjs repository listing.
- https://github.com/search?q=php+quickjs+ffi&type=repositories — workbunny/php-quickjs listing.
- https://github.com/search?q=javascript+to+php+transpiler&type=repositories — JS-to-PHP repository listing.

**PHP — reverse direction**
- https://github.com/uniter — organisation repository listing and activity dates.
- https://github.com/niklasvh/php.js — repository page and README.
- https://github.com/glayzzle/php-transpiler — repository page and README.
- https://github.com/locutusjs/locutus — repository page and README.
- https://developer.wordpress.org/playground/developers/architecture/wasm-php-overview/ — php-wasm overview and publication/modification dates.
- https://github.com/peachpiecompiler/peachpie — repository page and README.

**Lua — transpilers**
- https://github.com/PaulBernier/castl — repository page and README summary.
- https://raw.githubusercontent.com/PaulBernier/castl/master/README.md — requirements, usage, features, limitations.
- https://github.com/PaulBernier/castl/commits/master.atom — last commit 2017-03-24.
- https://registry.npmjs.org/castl — 1.2.4 released 2017-03-24, LGPL-3.0.
- https://github.com/Roblox/js-to-lua — repository page, archive notice, README.
- https://github.com/Roblox/js-to-lua/commits/main.atom — last commit 2023-11-30.
- https://github.com/wizzard0/js2lua — repository page and README (ES5 test numbers).
- https://github.com/wizzard0/js2lua/commits/master.atom — last commit 2018-02-20.
- https://github.com/seanjensengrey/colony-js — repository page and README.
- https://github.com/seanjensengrey/colony-js/commits/master.atom — last commit 2011-10-26.
- https://news.ycombinator.com/item?id=3160106 — Colony announcement, 2011-10-26, author's description and comments.
- https://github.com/pkuleon/javascript-to-lua — repository page and README.
- https://github.com/pkuleon/javascript-to-lua/commits/master.atom — last commit 2014-03-16.
- https://registry.npmjs.org/js-to-lua — 0.0.3 released 2014-02-27.
- https://github.com/Etiene/js2lua — repository page and README.
- https://github.com/Etiene/js2lua/commits/master.atom — last commit 2015-05-31.
- https://github.com/ark120202/babel-lua — repository page and README (archive notice).
- https://github.com/ark120202/babel-lua/commits/master.atom — last commit 2020-10-25.
- https://github.com/jspicl/jspicl — repository page and README.
- https://github.com/jspicl/jspicl/commits/main.atom — last commit 2026-08-11.
- https://github.com/Grovvik/js2lua — repository page and README.
- https://github.com/Grovvik/js2lua/commits/main.atom — last commit 2026-07-12.
- https://github.com/search?q=javascript+to+lua+transpiler&type=repositories — repository listings (castl, jspicl, babel-lua, Grovvik/js2lua, reverse-direction projects, loulabelle).

**Lua — embedded engines and bridges**
- https://github.com/Skydimo-Team/Lua-QuickJS — repository page and README (API, conversions, limits).
- https://github.com/Skydimo-Team/Lua-QuickJS/commits/master.atom — commit dates 2026-03-18 to 2026-03-24.
- https://luarocks.org/modules/corrm/polyplug-loader-js — package page: description, version 0.1.3-1, licence, repository.
- https://luarocks.org/search?q=quickjs — LuaRocks search results (polyplug-loader-js, jsregexp).
- https://luarocks.org/search?q=v8 — LuaRocks search results.
- https://luarocks.org/search?q=javascript — LuaRocks search results (no engine-embedding rocks other than polyplug-loader-js).
- https://luarocks.org/search?q=duktape — LuaRocks search results (none).
- https://github.com/zaherm/lua-v7 — repository page and README.
- https://github.com/padicao2010/luaduk — repository page and README.
- https://github.com/joehinkle11/QuickJs — repository page and README.
- https://github.com/katlogic/lv8 — repository page.
- https://github.com/katlogic/lv8/commits/master.atom — last commit 2014-10-18.
- https://github.com/Shir0ha/luv8 — repository page and README.
- https://github.com/Shir0ha/luv8/commits/main.atom — last commit 2024-06-30.
- https://github.com/Tencent/ScriptX — repository page and README (supported engines, licence).
- https://github.com/Tencent/ScriptX/commits/main.atom — last commit 2024-09-23.
- https://github.com/search?q=lua+quickjs&type=repositories — repository listing.
- https://github.com/search?q=lua+duktape+binding&type=repositories — luaduk listing.
- https://github.com/search?q=lua+v8+binding&type=repositories — repository listing.
- https://github.com/search?q=javascript+engine+lua+binding&type=repositories — lua-v7 listing.
- https://github.com/search?q=lua-resty-v8+OR+lua-v8&type=repositories — luv8, lv8 listing.
- https://github.com/search?q=lua+javascript+interpreter&type=repositories — no JS-in-Lua interpreter found.
- https://github.com/search?q=javascript+to+lua+transpiler&type=repositories — see above.

**Lua — reverse direction**
- https://github.com/fengari-lua/fengari — repository page and README.
- https://github.com/fengari-lua/fengari/commits/master.atom — last commit 2025-12-26.
- https://registry.npmjs.org/fengari — 0.1.5 released 2025-12-26, MIT.
- https://github.com/ceifa/wasmoon — repository page and README.
- https://registry.npmjs.org/wasmoon — 1.16.0 released 2023-12-08, ISC.
- https://github.com/mherkender/lua.js — repository page and README.
- https://github.com/basicer/lua2js — repository page and README.
- https://github.com/basicer/lua2js/commits/master.atom — last commit 2022-01-11.
- https://github.com/teoxoy/lua-in-js — repository page and README (archive notice).
- https://github.com/teoxoy/lua-in-js/commits/master.atom — last commit 2025-08-26.

---

## 6. Unverified / could not confirm

- **Continuum (JavaScript -> Lua compiler).** Only evidence: search-engine snippets of the JavaScript engines zoo (zoo.js.org) describing "Self-hosting JavaScript to Lua compiler with a runtime library and eval()", dated 2014-06-25, size 862K/22K, language JavaScript. The zoo.js.org page itself is rendered client-side and returned no entry content when fetched (https://zoo.js.org/?arch=amd64&v8=true), and GitHub repository searches, web searches and the castl/wizzard0 READMEs did not reveal a repository, author or licence. It is excluded from the verified counts.
- **michael79be/quickjs-lua.** A search summary listed "Lua bindings for QuickJS" at https://github.com/michael79be/quickjs-lua, but the URL returns HTTP 404. Not verified, excluded.
- **"lua-v8" / OpenResty V8 binding.** Frequently assumed to exist; multiple web and GitHub searches found no repository of that name. Not included.
- **Pure-Lua JavaScript interpreter or ES parser.** No project was found; GitHub code/repository searches and LuaRocks searches returned nothing. This is a negative search result, not proof that none exists in private or unindexed repositories.
- **spaceflint7/loulabelle.** Known only from a GitHub search-result listing (Lua 5.2 to JavaScript, 22 stars, last updated 2018); the repository page was not fetched, so licence and coverage are unverified.
- **lua.vm.js (Emscripten-compiled Lua in JavaScript).** Mentioned in search results; no primary source was fetched, so it is not listed in the table.
- **Phasis test262 result.** The 100% figure (53,616/53,616) is taken from the project's README and its own `COMPAT.md` snapshot dated 2026-10-31 at a pinned revision (`f3e9844a`; README cites `d53ebc8`). It was not independently reproduced. `COMPAT.md` notes that feature families configured in `config/support.php` can be skipped before execution (the snapshot says that section was empty) and that the run is manually triggered.
- **Uniter/phptojs licence, PHP version coverage, and exact last commit.** The organisation page and search listing were fetched (activity dates 2026-07-21 and later), but the `phptojs` repository page itself was not fetched (the org page did not expose a direct repo URL that resolved; the `uniter/uniter` URL returned 404).
- **niklasvh/php.js last commit date and release status.** Not visible on the repository page fetched.
- **mherkender/lua.js licence and last commit date.** Not shown on the repository page fetched.
- **Etiene/js2lua licence.** None shown.
- **Per-implementation test coverage** for `Roblox/js-to-lua`, `Grovvik/js2lua`, `phact-org/js2php`, `Utsav-Ladani/js-to-php-transpiler`, `jspicl/jspicl`, `workbunny/php-quickjs`, `wasm-php/quickjs`, `Lua-QuickJS` and `polyplug-loader-js`: none of these publish a feature matrix or test results on the pages fetched; descriptions of their coverage rely on README feature lists.
- **Per-binding QuickJS versions.** bellard.org/quickjs states that QuickJS "supports the ES2025 specification" for its current release (dated 2026-06-04), but the PHP and Lua bindings pin older engine releases and do not publish per-feature lists. In particular, the "ES2020+" wording in the `Skydimo-Team/Lua-QuickJS` README (Section 3.2.4) describes the 2025-09-13 QuickJS release that binding embeds, not the current upstream engine.
- **GitHub API metadata.** After the first successful API call (`api.github.com/repos/endel/js2php`), subsequent GitHub API calls returned HTTP 403 Forbidden (reason not stated; rate limiting suspected), so repository metadata for other projects was taken from HTML pages and Atom feeds instead. Star counts are as displayed on 2026-12-20.
- **npmjs.com package pages** returned HTTP 403; version and date data came from `registry.npmjs.org` JSON instead. **Packagist search HTML pages** returned no results to the fetcher (client-side rendering); the `packagist.org/search.json` endpoint was used instead.
- **endel/js2php PHP version requirement**: not stated in the README or package.json fetched.
- **pug-php/js-phpize latest version/date**: not visible on the repository page; only Packagist download counts were confirmed.
- **Standalone claim in standa/php-v8js README** that V8 14.x is unsupported upstream pending phpv8/v8js#546: reported as the wrapper's statement; the upstream issue itself was not fetched.
- **`endel/js2_php_`** appeared in a GitHub search listing with the same description and star count as `endel/js2php`; treated as a listing artefact for the same project, not verified separately.