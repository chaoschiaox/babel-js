# JavaScript to Python and JavaScript to Ruby: Converters, Embedded Engines, and Bridges

*Research snapshot: 2026-12-20. Versions, dates, and licences below were checked against fetched primary sources (GitHub pages and Atom feeds, PyPI JSON/HTML, RubyGems API, project READMEs and docs) on that date unless stated otherwise. Statements marked **[inference]** are the author's reasoning from the sources, not project claims.*

## 1. Summary

This document surveys implementations that (a) translate JavaScript source into Python or Ruby source, (b) run JavaScript inside a Python or Ruby process using an embedded engine, (c) interpret JavaScript in the host language itself, or (d) bridge Python/Ruby to JavaScript across a process boundary. It also lists the reverse direction (Python → JavaScript, Ruby → JavaScript) in one short subsection because those tools dominate search results and are frequently confused with the tools above.

**Counts (rows in the landscape tables in Section 2):**

| Area | Entries | Breakdown |
|---|---|---|
| Python | 18 | 1 source-to-source translator / pure-Python interpreter (Js2Py); 1 live SpiderMonkey embedding (PythonMonkey); 5 V8-based embedders (mini-racer, the legacy py-mini-racer, STPyV8, v8-cffi, PyV8); 1 V8 + browser-API embedder (iv8); 4 QuickJS-based embedders (dukpy, quickjs, quickjs-ng, quickjs-runtime); 1 Duktape embedder (pyduktape); 3 runtime abstractions (PyExecJS, PyExecJS2, exejs); 1 process bridge to Node.js (JSPyBridge / PyPI `javascript`); 1 polyglot runtime (MetaCall) |
| Ruby | 9 | 1 V8 embedder (mini_racer); 1 QuickJS embedder (quickjs.rb); 1 MicroQuickJS embedder (mquickjs-ruby); 1 dead V8 embedder (therubyracer); 1 Rhino embedder for JRuby (therubyrhino); 1 Duktape embedder (duktape.rb); 1 supporting V8-binary gem (libv8-node); 1 API-compatible Rust/V8 alternative (mini_racer_rs); 1 runtime abstraction (ExecJS) |
| JS → Ruby source transpilers | 3 curiosities, 0 real tools | A dropdown-based lookup website, an unreachable toy web page, and a regex-only converter gem. No JS → Ruby transpiler gem exists on RubyGems. |
| Reverse direction (listed briefly) | 10 | 7 Python → JS tools (Transcrypt, Brython, RapydScript-NG, JavaScripthon, pyjs, Skulpt, Pyodide) and 3 Ruby → JS tools (Opal, Ruby2JS, RubyJS-Vite) |

**Which approaches dominate.** Embedding a real engine dominates completely. In Python the live options are mini-racer (V8, maintained), PythonMonkey (SpiderMonkey, maintained), a cluster of QuickJS wrappers (quickjs-ng, quickjs-runtime, dukpy), and JSPyBridge (Node.js in a child process). STPyV8 was the other major V8 wrapper but its repository was archived on 2026-06-18. In Ruby the default is mini_racer (V8), usually driven through ExecJS, the runtime abstraction that Rails and the asset pipeline use; quickjs.rb and mquickjs-ruby are the small-engine alternatives.

**Source-to-source translation is the weak spot.** The only semantically serious JavaScript → Python translator is Js2Py (pure Python, ECMAScript 5.1, last release 0.74 on 2022-11-06, effectively unmaintained, and affected by CVE-2024-28397 with no patched release listed). Everything else in that direction is a toy or a rule-based partial converter. For JavaScript → Ruby there is no maintained transpiler at all.

**Honest state of the art.** Real-world modern JavaScript (ES2015 through ES2025 features: classes, generators, async/await, Promises, modules, Proxy, Reflect, BigInt, typed arrays, `Intl`, WebAssembly) does run in-process in Python and Ruby, because the embedded engines support it: V8 14.4 in Python's mini-racer 0.14.1, current V8 via libv8-node in Ruby's mini_racer 0.22.2, SpiderMonkey in PythonMonkey, QuickJS (upstream claims almost complete ES2025 support) in dukpy and quickjs.rb. The most complete options are therefore the V8 wrappers. What does *not* exist is a converter that turns real-world JavaScript into idiomatic, dependency-free Python or Ruby source. The embedded engines also do not give you a browser (no DOM) or Node.js APIs (no `fs`, `http`, npm) unless you bridge to a real Node.js process (JSPyBridge, ExecJS with the Node runtime, PyExecJS/exejs). Interop gaps remain for values that do not survive JSON or simple type mapping, for cross-language garbage collection (largely undocumented), for event loops (host `asyncio` / Ruby threads vs the JS job queue), and for sandboxing (no wrapper is a security boundary).

## 2. Landscape tables

Status notation: "release" = latest version and date from PyPI JSON API or RubyGems API; "commit" = date of the most recent commit in the repository's Atom feed (`/commits/<branch>.atom`) or GitHub page as stated. All checked 2026-12-20.

### 2.1 Python

| Name | Approach | Input (JS version / feature set) | Output | Licence | Status (release / commit; maintained?) | URL |
|---|---|---|---|---|---|---|
| **Js2Py** | Transpiler to Python source + pure-Python interpreter | ES5.1 claimed full except `with`; ES6 "experimental" via translating Babel to ES5; strict mode ignored | Python source (`translate_js`, `translate_file`) executed in-process; or direct `eval_js`/`EvalJs` execution | MIT | PyPI 0.74, 2022-11-06; commit 2022-11-06; **unmaintained** | https://github.com/PiotrDabkowski/Js2Py |
| **PythonMonkey** | Embedded engine (Mozilla SpiderMonkey, C++ extension) | Latest SpiderMonkey from mozilla-central; no ECMAScript edition stated; BigInt, Proxy, WeakRef, typed arrays, WebAssembly, Intl, ESM via `eval(..., module=True)` | In-process execution; live bidirectional Python/JS values | MIT | PyPI 1.5.1, 2026-11-13; commit 2026-12-08; **maintained** (Distributive) | https://github.com/Distributive-Network/PythonMonkey |
| **mini-racer** (PyMiniRacer) | Embedded engine (V8 14.4, ctypes-loaded native library) | "Latest ECMAScript support", ES6, WebAssembly, Intl | In-process execution; JS objects as `MutableMapping`, arrays as `MutableSequence`, promises awaitable | ISC | PyPI 0.14.1, 2026-02-01; commit 2026-02-01; **maintained** (bpcreech) | https://github.com/bpcreech/PyMiniRacer |
| **py-mini-racer** (legacy Sqreen PyMiniRacer) | Embedded engine (V8, ctypes) | Older V8 (8.9 series in 0.6.0 per changelog on mini-racer PyPI page) [as stated in changelog] | Same API family as mini-racer | ISC | PyPI 0.6.0, 2021-04-22; repo last push 2024-06-15; **superseded** by `mini-racer` | https://github.com/sqreen/PyMiniRacer |
| **STPyV8** | Embedded engine (V8, C++ extension with Boost.Python) | V8 version not stated in README ("latest Google V8 engine" at build); PyPI version 13.1.201.22 | In-process execution; JS functions/objects callable from Python; Python classes via `JSClass` exposed to JS | Apache-2.0 | PyPI 13.1.201.22, 2025-01-09; **archived by owner 2026-06-18** | https://github.com/cloudflare/stpyv8 |
| **v8-cffi** | Embedded engine (V8 4.9.385.33 via CFFI, prebuilt Linux-x64) | V8 4.9 (2016-era: ES5 plus partial ES6) [inference from V8 version] | In-process execution (context, load, run script) | MIT | No PyPI release seen; commit 2017-04-30; **archived 2024-11-24** | https://github.com/nitely/v8-cffi |
| **quickjs** (PetterS) | Embedded engine (QuickJS, C extension) | QuickJS C library (version not stated in README) | In-process execution; `Function`/`Context`, callables | MIT (repo `LICENSE`) | PyPI 1.19.4, 2023-11-19; README says repository **archived** for lack of maintenance; last feed entry 2026-01-01 | https://github.com/PetterS/quickjs |
| **quickjs-ng** | Embedded engine (quickjs-ng, C extension) | quickjs-ng, the maintained QuickJS fork; upstream "aims to support the latest ECMAScript specification" | In-process execution; bytecode; resource limits | MIT | PyPI 0.18.0.2, 2026-11-17; commit 2026-11-17; **maintained** (genotrance) | https://github.com/genotrance/quickjs-ng |
| **quickjs-runtime** | Embedded engine (QuickJS, C extension) | QuickJS | In-process execution | MIT | PyPI 0.2.6, 2026-03-31; commit 2026-11-08; maintained, small | https://github.com/jrialland/python-quickjs-runtime |
| **dukpy** | Embedded engine (currently QuickJS v0.11.0 vendored; originally Duktape) + built-in TypeScript/JSX/LESS compilers | Not stated in docs; vendored QuickJS v0.11.0 (upstream claims almost complete ES2025); CommonJS and ES modules via `require`/`run` | In-process execution; values cross as JSON | MIT | PyPI 0.6.0, 2026-07-23; commit 2026-07-23; **maintained** (Alessandro Molina); PyPI classifier "3 - Alpha" | https://github.com/amol-/dukpy |
| **pyduktape** | Embedded engine (Duktape) | Duktape (ES5.1 + partial ES2015/2016 per duktape.org) | In-process execution | GPL | PyPI 0.0.6, 2017-08-12; commit 2021-07-20; **stale** | https://github.com/stefano/pyduktape |
| **PyV8** (flier) | Embedded engine (V8, historical predecessor of STPyV8) | Very old V8 | In-process execution | Not checked | Commit 2017-03-11; **dead** | https://github.com/flier/pyv8 |
| **iv8** | Embedded engine (V8 + browser BOM/DOM/CSSOM written in C++) | Modern V8 with simulated browser environment | In-process execution with browser-like APIs | Proprietary (PyPI `license` field) | PyPI 0.1.4, 2026-07-15; commit 2026-07-15; active niche project; quality not independently verified | https://github.com/HanZzzzz000/iv8 |
| **javascript** (JSPyBridge) | Process bridge to Node.js (child process + IPC) | Whatever Node.js 18+ runs: modern ECMAScript + npm packages | Live proxies to Node objects from Python; `require()` of npm modules | MIT | PyPI `javascript` 1!1.2.6, 2025-09-25; commit 2025-09-25; maintained, README says "Work in progress" | https://github.com/extremeheat/JSPyBridge |
| **PyExecJS** | Runtime abstraction (spawns external JS runtimes) | ES3 reliable; ES5 varies by runtime | Subprocess execution; result parsed from JSON into Python objects | MIT | PyPI 1.5.1, 2018-01-18; commit 2020-04-04; **EOL, archived** | https://github.com/doloopwhile/PyExecJS |
| **PyExecJS2** | Runtime abstraction (fork of PyExecJS) | Same as PyExecJS | Same as PyExecJS | MIT | PyPI 1.6.1, 2022-04-29; fork | https://pypi.org/project/PyExecJS2/ |
| **exejs** | Runtime abstraction ("modern successor to PyExecJS") | Depends on detected runtime | Subprocess execution | Apache-2.0 (repo `LICENSE`) | PyPI 1.0.1, 2026-06-28; commit 2026-06-28 | https://github.com/UlionTse/exejs |
| **MetaCall** | Polyglot runtime (loaders for Node.js/JS, Python, Ruby, others) | JS through Node/vanilla JS loader | Cross-language function calls in one runtime | Apache-2.0 | PyPI 0.5.4, 2025-11-26; commit 2026-09-20 | https://github.com/metacall/core |

Note: `pyjsparser` (PyPI 2.7.1, 2019-04-21, MIT) is the esprima-port parser that Js2Py depends on; it is a component, not a converter, so it is not counted as a row.

### 2.2 Ruby

| Name | Approach | Input (JS version / feature set) | Output | Licence | Status (release / commit; maintained?) | URL |
|---|---|---|---|---|---|---|
| **mini_racer** | Embedded engine (V8 via C++ extension and `libv8-node` ~> 24.12.0.1) | Current V8 (from Node.js 24.12 V8 in libv8-node 24.12.0.1); Promises, BigInt, typed arrays, WebAssembly memory | In-process execution; two-way calls (`eval`, `call`, `attach`, `eval_await`); JS errors as Ruby exceptions | MIT | RubyGems 0.22.2, 2026-10-23; commit 2026-12-16; **maintained** (Discourse/Sam Saffron); Ruby >= 3.3 | https://github.com/discourse/mini_racer |
| **ExecJS** | Runtime abstraction (in-process or external runtimes, auto-detected) | ES3 reliable; ES5 varies; no CommonJS `require`, no timers | Result JSON-parsed into Ruby objects | MIT | RubyGems 2.10.2, 2026-08-12; commit 2026-08-12; **maintained** (Rails); Ruby >= 2.5.0 | https://github.com/rails/execjs |
| **quickjs** (quickjs.rb) | Embedded engine (QuickJS vendored as submodule from bellard/quickjs, C extension) | QuickJS; ES modules, async functions/await; upstream QuickJS claims almost complete ES2025 | In-process execution; values converted recursively; functions as `Quickjs::Function`; bytecode and module compilation | MIT | RubyGems 0.22.1, 2026-11-24; commit 2026-12-10; **maintained**; Ruby >= 3.2.0 | https://github.com/hmsk/quickjs.rb |
| **mquickjs** (mquickjs-ruby) | Embedded engine (MicroQuickJS, C extension) | "ES5-ish": no `let`/`const`, arrow functions, template literals, destructuring, spread, classes, Symbol/Map/Set, promises, async/await, modules, timers | In-process sandboxed execution; basic Ruby values via `set_variable` | MIT (gemspec) | No RubyGems listing found; commit 2025-12-31; new, small (1 GitHub star) | https://github.com/stefanoverna/mquickjs-ruby |
| **therubyracer** | Embedded engine (V8 3.16 via `libv8` ~> 3.16.14.15, C++ extension) | V8 3.16 (2013-era; ES5, no ES6) [inference from pinned V8 version] | In-process execution; JS objects bidirectionally manipulable | MIT | RubyGems 0.12.3, 2017-01-05; commit 2023-12-04; **unmaintained** (mini_racer README calls it "no longer maintained") | https://github.com/cowboyd/therubyracer |
| **therubyrhino** | Embedded engine (Mozilla Rhino, JRuby only) | Rhino's ECMAScript support (ES5-era) [inference] | In-process execution under JRuby | MIT | RubyGems 2.1.2, 2019-06-23; commit 2020-10-30; **stale**; JRuby only | https://github.com/cowboyd/therubyrhino |
| **duktape** (duktape.rb) | Embedded engine (Duktape 2.7.0, C extension) | Duktape: ES5.1 with some ES2015+ semantics, partial ES2015/ES2016 | In-process execution; `eval_string`, `call_prop`, `define_function` | MIT | RubyGems 2.7.0.0, 2023-02-12; commit 2026-06-05; maintained but low activity | https://github.com/judofyr/duktape.rb |
| **libv8-node** | Supporting binary gem (precompiled V8 used by mini_racer) | n/a (provides V8) | n/a | MIT | RubyGems 24.12.0.1, 2025-12-26; commit 2025-12-28; maintained | https://github.com/rubyjs/libv8-node |
| **mini_racer_rs** | Embedded engine (Rust + V8 15.2), API-compatible reimplementation of mini_racer | V8 15.2 | Same API as mini_racer 0.22.2 | MIT | RubyGems 1.8.0, 2026-10-24; not affiliated with mini_racer maintainers | https://github.com/andymai/mini_racer_rs |

JS → Ruby source-to-source tools (what exists):

| Name | Approach | Input | Output | Licence | Status | URL |
|---|---|---|---|---|---|---|
| **js2ruby.inspirnathan.com** ("JavaScript to ruby Helper") | Side-by-side lookup/reference, dropdown only (33 Array, 2 Object, 4 Promise/async, 24 String entries) | Selected method names, not arbitrary source | Ruby snippets | Not stated | Live website; no source link shown; educational | https://js2ruby.inspirnathan.com/ |
| **js-to-ruby.vercel.app** | Web page described by a search snippet as a "simplistic and naive" Babel-based compiler | JavaScript (claimed) | Ruby (claimed) | Unknown | **[unverified]** page timed out on fetch; source repo not located | https://js-to-ruby.vercel.app/ |
| **js_regex_to_ruby** (gem 0.1.3) | Regular-expression converter only | ECMAScript regex literals | Ruby regex literals | Not checked | Tiny gem, listed by RubyGems search | https://rubygems.org/gems/js_regex_to_ruby |

### 2.3 Reverse direction (brief, so it is not mistaken for JS → Python/Ruby)

| Name | Direction | What it is | Licence | Status | URL |
|---|---|---|---|---|---|
| **Transcrypt** | Python → JS | Python 3 transpiler to JS | Apache-2.0 | PyPI 3.9.5, 2026-06-20; commit 2026-06-20 | https://www.transcrypt.org/ |
| **Brython** | Python → (runs in) JS | Python 3 implementation written in JS; an interpreter in the browser, not a transpiler | BSD-3-Clause | PyPI 3.15.1, 2026-12-05; commit 2026-12-17 | https://github.com/brython-dev/brython |
| **RapydScript-NG** | Python-like → JS | Pythonic syntax to JS transpiler | BSD-2-Clause | PyPI 0.8.7, 2026-10-08; commit 2026-12-08 | https://github.com/kovidgoyal/rapydscript-ng |
| **JavaScripthon** (metapensiero.pj) | Python 3.5+ → ES6 | Python to ES6 translator | GPLv3+ | PyPI 0.13, 2024-07-04; commit 2024-07-04 | https://github.com/azazel75/metapensiero.pj |
| **pyjs** (new project) | Python → JS | "Write typed Python ... emits readable, tree-shaken JavaScript"; Python >= 3.14; distinct from the older Pyjamas-era pyjs [old project not verified] | BSD-3-Clause | PyPI 0.5.0, 2026-11-26; commit 2026-12-19 | https://github.com/pyjs/pyjs |
| **Skulpt** | Python (in JS) | Python interpreter implemented in JavaScript (not a transpiler) | MIT | Commit 2026-12-10 | https://github.com/skulpt/skulpt |
| **Pyodide** | Python (in WASM) | CPython compiled to WebAssembly (not a transpiler) | MPL-2.0 | Commit 2026-12-18 | https://github.com/pyodide/pyodide |
| **Opal** | Ruby → JS | Ruby to JavaScript compiler with corelib/runtime | MIT | RubyGems 1.8.3, 2026-05-01; commit 2026-09-11 | https://github.com/opal/opal |
| **Ruby2JS** | Ruby → JS | Extensible Ruby to modern JavaScript transpiler | MIT | RubyGems 5.1.2, 2024-05-11; commit 2026-04-30 | https://github.com/rubys/ruby2js |
| **RubyJS-Vite** | Ruby → JS | CLI that transpiles `.rb` files to JS (Vite-oriented) | MIT | RubyGems 2.0.2, 2024-10-16; **archived**; commit 2025-04-08 | https://github.com/filipvrba/ruby-js |

Also related and not a transpiler: `babel-transpiler` (RubyGems 0.7.0) bridges Ruby to the Babel JS compiler and compiles modern JavaScript to older JavaScript — it does not produce Ruby.

## 3. Per-implementation detail

### 3.1 Python

#### Js2Py — the only serious JavaScript → Python translator

- **What it is and who maintains it.** Js2Py is a JavaScript-to-Python translator and JavaScript interpreter written in pure Python, by Piotr Dabkowski (`PiotrDabkowski/Js2Py`). It is MIT-licensed. PyPI shows version 0.74 released 2022-11-06 and the repository's last commit is the same day; the project has been effectively dormant since. It is the project most people mean by "JavaScript to Python transpiler".
- **How it works.** The default path is source-to-source translation. `js2py.translate_js(js)` / `translate_file(js_path, py_path)` parse JavaScript with `pyjsparser` (a pure-Python port of esprima, PyPI 2.7.1, 2019), walk the esprima-compatible AST and emit Python source text; the generated module starts with the header `from js2py.pyjs import *` and is then imported or executed with Python's own `eval`/`exec` through `eval_js` or an `EvalJs` context. `translate_file('example.js', 'example.py')` produces an importable `.py` file. The repository contains a second, independent implementation — an experimental bytecode virtual machine in `js2py.internals.seval` — which the README calls "feature complete and faster than the translation based version" but not recommended for practical use.
- **How JS values are represented.** Everything is modelled in `js2py/base.py` by a class hierarchy rooted at `PyJs`: `PyJsNumber`, `PyJsString`, `PyJsBoolean`, `PyJsObject`, `PyJsArray`, `PyJsUndefined`, `PyJsNull`, plus `PyObjectWrapper`/`JsObjectWrapper` for host objects. `to_python()` converts a `PyJsNumber` to a Python `int` when the value is whole (the source comments that it is "better to assume its int/long when a whole number"), strings to Python `str`, arrays to lists via `to_list()` and objects to dicts via `to_dict()`; other JS objects come back as a `JsObjectWrapper` proxy. Python objects placed in the `EvalJs` scope (for example `EvalJs({'python_sum': sum})`) are wrapped and callable from JavaScript, and a `pyimport` statement lets JavaScript import Python modules directly.
- **Coverage.** README: "Full support for ECMAScript 5.1, ECMA 6 support is still experimental." The documented ES5.1 exception is the `with` statement. `strict mode` is ignored, and indirect `eval` is evaluated in local scope. The ES6 path (`eval_js6`) works by running Babel inside Js2Py: Babel compiles ES2015 to ES5 and Js2Py then translates the ES5; the README notes the translated Babel library is about 4 MB and importing it takes about 15 seconds. **[inference]** This means only features Babel can lower to ES5 are reachable; features that cannot be expressed in ES5 (for example `Proxy`, `Reflect`, and true generator/async semantics) are not natively provided. There is no documented support for ES2015+ generators, async/await, Promises, Proxy, Reflect, typed arrays, BigInt, Symbol, WeakMap or ES modules.
- **Semantics and interop.** Numbers follow JavaScript doubles and are converted to Python `int`/`float` on the way out; strings are Python `str` inside `PyJsString`; objects keep JavaScript prototype semantics inside the `PyJs` model rather than being plain dicts. Exceptions are wrapped (`JsToPyException`). Because it is pure Python it runs under the GIL, and there is no documented event loop, so timers, Promises and async functions are outside its model. Python-side garbage collection handles both Python objects and the `PyJs` wrappers; cross-boundary cycles are not discussed in the docs.
- **Build and usage.** `pip install js2py`. From the README:
  ```python
  >>> import js2py
  >>> add = js2py.eval_js('function add(a, b) {return a + b}')
  >>> add(1, 2) + 3
  6
  ```
  and `js2py.translate_file('example.js', 'example.py')`. `js2py.require('crypto-js')` is shown importing an npm package, and `EvalJs(enable_require=True)` enables CommonJS-style `require` inside a context. Python 2 and 3 are supported per the README.
- **Limitations and known issues.** `with` unsupported; strict mode ignored; indirect `eval` semantics wrong; JavaScript functions with hundreds of arguments fail because "python allows only 255"; "rare translation edge cases" in very large files. Security: GitHub advisory GHSA-h95x-26f3-88hr / CVE-2024-28397 (published 2024-06-20) says `js2py.disable_pyimport()` in versions `<= 0.74` can be bypassed by a crafted API call to achieve arbitrary code execution; CVSS v4 score 8.7 (High) and no patched version is listed. The package should not be used to evaluate untrusted JavaScript.
- **Status and licence.** MIT. PyPI 0.74 (2022-11-06); last commit 2022-11-06; unmaintained.
- **Sources.** https://github.com/PiotrDabkowski/Js2Py ; https://pypi.org/project/Js2Py/ ; raw `README.md`, `js2py/translators/translator.py`, `js2py/base.py`, `js2py/__init__.py` ; https://github.com/advisories/GHSA-h95x-26f3-88hr ; https://pypi.org/pypi/pyjsparser/json

#### PythonMonkey — SpiderMonkey embedded in CPython

- **What it is and who maintains it.** PythonMonkey (`Distributive-Network/PythonMonkey`) embeds Mozilla's SpiderMonkey JavaScript engine in the Python runtime, with Python supplying the JavaScript host environment. It is maintained by Distributive Corp. (PyPI author) and is MIT-licensed. The README and docs say the project reached MVP in September 2024. PyPI lists 1.5.1 released 2026-11-13 with wheels for CPython 3.8–3.15 on Windows, Linux (x86-64, ARM64) and macOS (x86-64, ARM64), plus an sdist; the repository's last commit is 2026-12-08. It requires Python >= 3.8, < 4.0.
- **How it works.** A C++ extension (CMake + Poetry build) hosts SpiderMonkey and CPython in one process, so calls cross directly without serialization or pipes. Strings share immutable backing stores when both engines use compatible Latin-1/UCS-2 layouts; typed arrays, buffers and `ctypes` share memory. Where sharing is impossible, wrappers make the original object the authority so mutations are visible on both sides; only immutable intrinsics are copied. JavaScript `Array`/`Object` methods are implemented on Python `list`/`dict` through the CPython C API, and the reverse through SpiderMonkey's C++ API.
- **How values are represented** (README and docs type table). Python → JS: `str`→string, `int`→number, `bool`→boolean, function→function, `dict`→object, `list`→Array, `datetime`→`Date`, awaitable→`Promise`, `Error`→Error object, `Buffer`→`ArrayBuffer`. JS → Python: string→`JSStringProxy`, number→`Float`, bigint→`pythonmonkey.bigint`, boolean→`Bool`, function→`JSFunctionProxy`/`JSMethodProxy`, object→`JSObjectProxy` (a `Dict` subclass), `Date`→`datetime.datetime`, Array→`JSArrayProxy` (a `List` subclass), `Promise`→awaitable, `ArrayBuffer`/typed arrays→`Buffer`, errors→Python `Error`. JS exceptions propagate to Python and Python errors map to JS errors.
- **Coverage.** Docs do not state an ECMAScript edition; builds use the "latest SpiderMonkey from Mozilla's central repository". Exposed standard classes/globals include `Array`, `Object`, `Promise`, `Proxy`, `WeakRef`, `WeakMap`, `WeakSet`, `FinalizationRegistry`, `BigInt`, typed arrays, `WebAssembly` and `Intl`. `eval()` supports SpiderMonkey-style options (`filename`, `lineno`, `column`, `mutedErrors`, `noScriptRval`, `strict`, `module`, `fromPythonFrame`); `module` parses ECMAScript modules. CommonJS is supported through `require`, `createRequire` and `runProgramModule`, with `.js`, `.py` and `.json` loaders (a Python module exports a dict named `exports`). Host additions: event loop (needs a running Python `asyncio` loop for `setTimeout` and Promise/awaitable coercion), `EventEmitter`, `XMLHttpRequest`, `console`, `atob`/`btoa`, and helpers `python.print`, `python.exec`, `python.eval`, `python.exit`, `python.getenv`, `python.paths`. Ships `pmjs` (Node-like REPL/shell) and `pmdb` (a gdb-like JS debugger triggered by `debugger;` or uncaught exceptions).
- **Semantics and interop.** Python `int` becomes a JS number and JS numbers come back as `Float`; BigInt maps to `pythonmonkey.bigint`. Garbage collection across the boundary is not described in the README or docs: the docs list `WeakRef`/`FinalizationRegistry` and discuss memory only in terms of shared backing stores; there is no documented ownership or cross-language cycle-collection design, so behaviour of reference cycles spanning Python and JS could not be confirmed. Async bridging relies on the host `asyncio` loop for Promises; the event loop is supplied by Python, not by SpiderMonkey.
- **Build and usage.** `pip install pythonmonkey` (npm is needed only at install time to populate JS dependencies). From the README:
  ```python
  from pythonmonkey import eval as js_eval
  js_eval("console.log")('hello, world')
  ```
  ```python
  import pythonmonkey as pm
  hello = pm.eval("() => {return 'Hello from Spidermonkey!'}")
  hello()
  ```
- **Limitations and known issues.** Only one program module should be run per JS context, and program modules must be JavaScript; CommonJS modules are singletons evaluated once; function declarations must be evaluated as expressions to return a function; a Python event loop is required for `setTimeout` and Promise coercion; the docs warn that Python 3.12's PEP 623 string-representation plan could break fast string sharing (as of July 2023 classic strings still worked in 3.12 beta); `selfHosting` option is experimental.
- **Status and licence.** MIT. PyPI 1.5.1 (2026-11-13); last commit 2026-12-08; actively maintained.
- **Sources.** https://github.com/Distributive-Network/PythonMonkey ; https://docs.pythonmonkey.io/ ; https://pypi.org/project/pythonmonkey/ ; raw `README.md` ; GitHub releases Atom feed (`/releases.atom`)

#### mini-racer (PyMiniRacer) — V8 for Python via ctypes

- **What it is and who maintains it.** `mini-racer` is "Minimal, modern embedded V8 for Python", maintained by Ben Creech (`bpcreech/PyMiniRacer`). It is the official continuation of Sqreen's original `py-mini-racer` (PyPI `py-mini-racer` 0.6.0, 2021-04-22, ISC; repo last push 2024-06-15), relaunched under a new package name in 2024. PyPI shows `mini-racer` 0.14.1 released 2026-02-01, licensed ISC, requiring Python >= 3.10 (docs say 3.10–3.14), with wheels for macOS, Windows, Linux glibc >= 2.27 and musl >= 1.2 and an sdist. The changelog on PyPI says 0.14.1 upgraded to V8 14.4 from 14.3.
- **How it works.** It is pure Python plus a prebuilt native shared library loaded through `ctypes`; the shared library bundles V8 and a small C++ frontend and does not use `Python.h`. Each `MiniRacer` instance owns a separate V8 isolate. V8 work is serialized onto the isolate's message-loop thread through an `IsolateManager`; operations are enqueued as tasks. The README says `asyncio` is used internally to manage V8: `MiniRacer()` and the `mini_racer()` context manager capture the running event loop, and outside async code the library starts its own background event-loop thread. Python values are exchanged through `ValueHandle` pointers for primitives and integer IDs into C++ maps for callbacks; Python wrappers keep the associated context alive. `wrap_py_function` (added in v0.12.0) exposes async Python functions to JavaScript.
- **Coverage.** README: "Latest ECMAScript support", "ES6 capable", WebAssembly support, Unicode, `Intl`, thread safety, reusable contexts, V8 sandbox enabled on all wheel platforms. V8 14.4 in 0.14.1. Promises are supported through `promise.get()` or `await`; `setTimeout`/`clearTimeout` shipped. A WASM test exists in `tests/test_wasm.py`. Synchronous evaluation accepts `timeout_sec`; async evaluation uses `eval_cancelable(...)` or `.cancelable()` with `asyncio.wait_for`.
- **Semantics and interop.** JavaScript objects and arrays are exposed as `MutableMapping` and `MutableSequence` instances (live views; the README shows mutating a Python-side list then observing `JSON.stringify` in JS); `null` maps to `None`, `undefined` maps to `JSUndefined`; JS functions returned from `eval` are callable from Python (`square = ctx.eval("a => a*a"); square(4)`). Promises can be awaited from async Python code. Exceptions from JS surface as Python exceptions (the changelog mentions `JSUndefined` and promise handling). The README does not document old PyMiniRacer's integer-only return restriction anymore, nor a BigInt mapping. Threading/GIL: the architecture page says V8 work is serialized on the message-loop thread and does not discuss the Python GIL or free-threaded builds. Memory: `heap_stats()` returns V8 heap figures including `heap_size_limit`; no user-configurable memory cap is described in the README.
- **Build and usage.** `pip install mini-racer`; the README's example imports the legacy module name:
  ```python
  from py_mini_racer import MiniRacer
  ctx = MiniRacer()
  ctx.eval("1+1")            # 2
  ctx.eval("var x = {company: 'Sqreen'}; x.company")  # 'Sqreen'
  square = ctx.eval("a => a*a")
  square(4)                  # 16
  ```
- **Limitations and known issues.** `timeout_sec` does not work for async evaluation — use `eval_cancelable`; only async Python callbacks are supported via `wrap_py_function`, and the docs warn that adding callbacks "may degrade the security properties of PyMiniRacer"; `undefined` returning `JSUndefined` may break code that assumed `None`; Alpine needs `gcompat` and `LD_PRELOAD`; environments without a wheel fall back to building V8 from source (hours per target). The architecture page states security goals are not guarantees (V8 vulnerabilities, slower patching than browsers, earlier PyMiniRacer bug CVE-2020-25489) and recommends gVisor-class isolation for high-security use; it also notes the raw `ValueHandle` pointer boundary is a knowingly weaker design.
- **Status and licence.** ISC. PyPI 0.14.1 (2026-02-01); last commit 2026-02-01; maintained.
- **Sources.** https://github.com/bpcreech/PyMiniRacer ; https://pypi.org/project/mini-racer/ ; https://bpcreech.com/PyMiniRacer/architecture/ ; raw `README.md` ; https://pypi.org/pypi/py-mini-racer/json ; https://github.com/sqreen/PyMiniRacer

#### dukpy — a C extension that now vendors QuickJS

- **What it is and who maintains it.** DukPy (`amol-/dukpy`) is "a simple JavaScript interpreter for Python without any external runtime dependency", maintained by Alessandro Molina. MIT-licensed. PyPI shows 0.6.0 released 2026-07-23 (Python >= 3.9, classifiers 3.9–3.14, Development Status "3 - Alpha"); last commit 2026-07-23. Despite the name, the README states the name "comes from DukPy's original Duktape-based implementation and is kept for package compatibility"; the current `setup.py` compiles `src/quickjs/quickjs-amalgam.c` and `src/quickjs/VERSION` reads `v0.11.0`, so the engine is QuickJS. When exactly the switch happened is not documented in a changelog in the repository (no changelog file was found).
- **How it works.** A C extension (`_dukpy`) embeds the vendored QuickJS runtime. `dukpy.evaljs(source)` creates a fresh interpreter, evaluates the script and returns the result "as far as it is possible to encode it in JSON"; failures raise `dukpy.JSRuntimeError`. `dukpy.JSInterpreter` is a persistent interpreter sharing globals across `evaljs` calls. `dukpy.run(path)` runs a file entry point: `.mjs` is treated as a native ES module, `.cjs` as CommonJS, and `.js` follows the nearest `package.json` `type`; an ambiguous `.js` file is first tried as CommonJS and then as an ES module. `require()` resolves modules through loader paths registered with `JSInterpreter.loader.register_path`. Arguments reach JavaScript through a global `dukpy` object and must be JSON-encodable. DukPy also bundles transpilers: `typescript_compile`, `jsx_compile` (JSX to React) and `less_compile`, each with a WebAssets filter, and an npm installer (`dukpy.install_jspackage`, `dukpy-install`).
- **Coverage.** DukPy's own documentation states no ECMAScript edition. **[inference]** Because the vendored engine is QuickJS v0.11.0, the language surface is whatever that engine implements; the upstream QuickJS project page (bellard.org/quickjs) claims "almost complete ES2025 support including modules, asynchronous generators" and "nearly 100%" of the ECMAScript Test Suite. DukPy's README demonstrates native ES modules and CommonJS module loading. No DukPy-specific feature matrix or Test262 results were found.
- **Semantics and interop.** The boundary is JSON only: return values and arguments are JSON-encoded/decoded, so JavaScript objects are copied, not exposed as live Python objects, and JavaScript functions cannot be passed out to Python. No API for calling Python from JavaScript is documented. Threads/GIL handling is not documented; QuickJS runtimes are single-threaded per isolate, and DukPy creates a fresh interpreter per `evaljs` call **[inference from design]**. Exceptions become `dukpy.JSRuntimeError`.
- **Build and usage.** `pip install dukpy`. From the README:
  ```python
  >>> import dukpy
  >>> dukpy.evaljs("var o = {'value': 5}; o['value'] += 3; o")
  {'value': 8}
  ```
- **Limitations and known issues.** The TypeScript compiler uses built-in options only; `install_jspackage` "is not able to resolve conflicting dependencies"; ES modules importing CommonJS files see only a minimal synthetic namespace (default is `module.exports`, named exports limited to `module`, `exports`, `require`; named exports are not inferred); TypeScript `import` resolution uses SystemJS, so browser use needs a SystemJS dependency.
- **Status and licence.** MIT. PyPI 0.6.0 (2026-07-23); last commit 2026-07-23; maintained.
- **Sources.** https://github.com/amol-/dukpy ; https://pypi.org/project/dukpy/ ; raw `README.rst`, `setup.py`, `pyproject.toml`, `src/quickjs/VERSION` ; https://bellard.org/quickjs/

#### quickjs-ng (and the archived quickjs)

- **What it is and who maintains it.** `quickjs-ng` (PyPI) is a thin C-extension wrapper around quickjs-ng, the maintained fork of Fabrice Bellard's QuickJS, maintained by Ganesh Viswanathan (`genotrance/quickjs-ng`). MIT. PyPI shows 0.18.0.2 released 2026-11-17 (version scheme `X.Y.Z.P` tracks upstream quickjs-ng `X.Y.Z`), requiring Python >= 3.10,< 4.0, with wheels for Linux glibc/musl (x86-64, i686, aarch64), Windows (AMD64, x86) and macOS arm64, abi3 plus PyPy wheels; last commit 2026-11-17. It is published as a "drop-in replacement for the archived quickjs package" so `import quickjs` works unchanged.
- **How it works.** Each `Context` owns an isolated QuickJS runtime; a single `Context` is not thread-safe and must not be shared across threads. Recommended patterns are a Context per thread (no lock, full parallelism) or the `Function` helper, which wraps a context in a dedicated worker thread and lock. The wrapper exposes `ctx.eval`, `ctx.get` for JS functions, `ctx.add_callable(name, fn)` to make Python callables callable from JS, `ctx.compile`/`eval_bytecode` for bytecode reuse, and resource limits `set_memory_limit`, `set_time_limit`, `set_max_stack_size`. Free-threaded CPython 3.13t/3.14t/3.15t is supported.
- **Coverage.** The wrapper README states no ECMAScript edition; upstream quickjs-ng's README says QuickJS "aims to support the latest ECMAScript specification". QuickJS features implied by the wrapper's API: async/Promises (bytecode and `Function`), modules not shown in the Python wrapper README, BigInt not discussed. No wrapper-level feature list or test results were reviewed beyond the README.
- **Semantics and interop.** `ctx.eval("1 + 2")` returns `3`; JS functions are retrieved with `ctx.get("add")` and called with Python arguments; Python callables registered with `add_callable` are callable from JS (`ctx.add_callable("py_add", lambda a, b: a + b)`). The README does not document how objects, arrays, `undefined`, BigInt or exceptions map; the archived predecessor documented simple-type conversion with dicts/lists through JSON for its `Function` class.
- **Limitations and known issues.** Bytecode is valid only for the same build and must never come from untrusted data; after `fork()`, create `Function` objects in the child (a child forked after first use inherits a dead worker thread and hangs); no wheels for macOS x86-64, Windows ARM or Linux ARMv7; building from source needs a C compiler; a shared `Context` is not thread-safe.
- **Status and licence.** MIT. PyPI 0.18.0.2 (2026-11-17); last commit 2026-11-17; maintained.
- **Archived predecessor: `quickjs` (PetterS).** PetterS/quickjs wraps the QuickJS C library and was, until archived, the standard Python QuickJS binding: PyPI 1.19.4 (2023-11-19), MIT (repo `LICENSE`), Python 3.7–3.10 wheels. Its README begins "# Archived — This repository has been archived due to lack of maintenance." It offered a thread-safe `Function` class (a `Context` may only be used from one thread), `set_memory_limit`, `set_time_limit`, `set_max_stack_size`, `add_callable`, `execute_pending_job`; simple types (int, float, string) convert directly and dicts/lists are converted via JSON by the `Function` class.
- **Sources.** https://github.com/genotrance/quickjs-ng ; https://pypi.org/project/quickjs-ng/ ; raw `README.md` ; https://github.com/quickjs-ng/quickjs (README) ; https://github.com/PetterS/quickjs ; https://pypi.org/project/quickjs/ ; https://bellard.org/quickjs/

#### javascript / JSPyBridge — Node.js in a child process

- **What it is and who maintains it.** JSPyBridge (`extremeheat/JSPyBridge`) provides two packages: the Python package `javascript` (PyPI, version `1!1.2.6`, 2025-09-25) to call Node.js from Python, and the npm package `pythonia` for the reverse. MIT. The README labels the project "Work in progress". Requires Node.js 18+ and Python 3.8+; last commit 2025-09-25.
- **How it works.** It is a process bridge, not an embedded engine: the docs say "By default, JSPyBridge spawns a single NodeJS process and all JavaScript calls are handled by it", and the process can be re-initialised manually to recover from crashes or clear memory. `require()` in Python is backed by Node's ES6 dynamic `import()` and supports both CommonJS and ES6 modules; module names are resolved and can be dependency-managed by the bridge. Objects on the other side are operated through proxies, so callbacks and arbitrary arguments cross the boundary rather than being serialized eagerly.
- **Coverage.** Whatever Node.js runs: current ECMAScript plus the npm ecosystem. The README example uses `chalk` and `fs`. The README's comparison table claims support for garbage collection, class extension (Python side), async and sync calls, callbacks, classes, iterators, inline eval, local file imports, error management and object inspection; it lists long-running async calls from Python as unsupported without manually creating a new thread, stdin passthrough as unsupported, and dependency management as Python-side-unsupported.
- **Semantics and interop.** Values are live proxies to the Node process; the README claims "Built-in garbage collection" across the bridge and lossless function calls "with the exception of floating points precision". There is no shared memory: every access crosses IPC to the Node process **[inference from the process architecture]**.
- **Build and usage.** `pip install javascript`. From the README:
  ```python
  from javascript import require, globalThis
  chalk, fs = require("chalk"), require("fs")
  print("Hello", chalk.red("world!"), "it's", globalThis.Date().toLocaleString())
  fs.writeFileSync("HelloWorld.txt", "hi!")
  ```
- **Limitations and known issues.** Needs a Node.js installation; "Work in progress"; long-running async calls from Python need manual threads (an `@AsyncTask` decorator is documented for spawning a thread); stdin is not piped to the bridge process.
- **Status and licence.** MIT. PyPI `javascript` 1!1.2.6 (2025-09-25); last commit 2025-09-25; maintained.
- **Sources.** https://github.com/extremeheat/JSPyBridge ; raw `README.md`, `docs/python.md` ; https://pypi.org/pypi/javascript/json

#### STPyV8 — V8 for Python 3, now archived

- **What it is and who maintains it.** STPyV8 (`cloudflare/stpyv8`) is "Python 3 and JavaScript interoperability. Successor To PyV8", a fork of the original PyV8 updated for Python 3 and current V8, hosted under the Cloudflare organisation. Apache-2.0. PyPI lists version 13.1.201.22 released 2025-01-09; Python 3.9+. The repository was archived by its owner on 2026-06-18 and is read-only (last push 2026-04-23).
- **How it works.** A C++ extension statically links V8; argument conversion uses Boost.Python for older versions (the README says Boost.Python installation is no longer required from v12.0.267.14, though building on macOS is documented with `boost-python3`). `STPyV8.JSContext()` is a context manager whose `eval()` returns JS values; JS functions become Python callables and JS objects/classes expose properties and methods (the README shows `new Circle(10)` returning an object whose `circle.area` getter is read from Python). Python functions, classes and objects are exposed to V8 via `STPyV8.JSClass` subclasses passed into the context; from JS they are accessed as `this`.
- **Coverage.** The README does not state a V8 version (only "the latest Google V8 engine" at build time). **[observation]** The PyPI version `13.1.201.22` follows V8's version-numbering pattern, which suggests it tracks V8 13.1, but this is not stated by the project. No dedicated feature list or limitations section appears in the README.
- **Semantics and interop.** Values are converted in native code in both directions via Boost.Python; no detailed type-mapping table is given. The README advises keeping interfaces "chunky" to minimise Python↔JavaScript transitions due to conversion overhead. Used in practice by the Thug client-side honeyclient (search result; not independently checked beyond the link).
- **Build and usage.** `pip install stpyv8`. From the README:
  ```python
  import STPyV8
  with STPyV8.JSContext() as ctxt:
      upcase = ctxt.eval("((lowerString) => lowerString.toUpperCase())")
      print(upcase("hello world!"))   # HELLO WORLD!
  ```
- **Status and licence.** Apache-2.0. PyPI 13.1.201.22 (2025-01-09); archived 2026-06-18; **unmaintained**.
- **Sources.** https://github.com/cloudflare/stpyv8 ; raw `README.md` ; https://pypi.org/pypi/stpyv8/json

#### v8-cffi — dead

- **What it is.** `nitely/v8-cffi` embeds V8 into Python through CFFI, originally for server-side React rendering. MIT. It shipped prebuilt V8 4.9.385.33 static files for Linux-x64 only, documented as compatible with Python 2.7, 3.4, 3.5 and PyPy 5.3, and exposes a minimal context/load/script API. Last commit 2017-04-30; archived by the owner on 2024-11-24. Not usable for modern JavaScript. **Sources:** https://github.com/nitely/v8-cffi

#### PyExecJS, PyExecJS2 and exejs — runtime abstractions

- **PyExecJS** is a Python port of Ruby's ExecJS: it auto-detects an installed JavaScript runtime and shells out to it. MIT. The README is headed "PyExecJS (EOL)" and says the library is no longer maintained, bugs will not be fixed, and suggests using another library or a fork; the repository is archived (last commit 2020-04-04, PyPI 1.5.1, 2018-01-18). First-class runtimes: PyV8, Node.js, PhantomJS, Nashorn; second-class: Apple JavaScriptCore, Windows Script Host (JScript), SlimerJS, Mozilla SpiderMonkey. The README itself notes the main drawback: "PyExecJS communicate JavaScript runtime by text and it is slow", and it "does not fully support runtime specific features". Usage: `import execjs; execjs.eval("'red yellow blue'.split(' ')")` → `['red', 'yellow', 'blue']`; `execjs.compile(...).call("add", 1, 2)`.
- **PyExecJS2** is a fork on PyPI (1.6.1, 2022-04-29, MIT) with the same interface; no repository verification beyond PyPI metadata.
- **exejs** (`UlionTse/exejs`) is a newer Python port of the same idea, described on PyPI as "the modern successor to PyExecJS" with "Zero dependencies · Multi-runtime auto-detection · Async-ready · No temp files · Timeout guard". Apache-2.0 (repo `LICENSE`), PyPI 1.0.1 (2026-06-28), last commit 2026-06-28. Its feature claims are the project's own; not tested here.
- **Sources.** https://github.com/doloopwhile/PyExecJS ; raw `README.rst` ; https://pypi.org/pypi/PyExecJS/json ; https://pypi.org/pypi/PyExecJS2/json ; https://pypi.org/project/exejs/ ; https://github.com/UlionTse/exejs

#### Smaller Python entries

- **quickjs-runtime** (`jrialland/python-quickjs-runtime`): "A lightweight Python binding for the QuickJS JavaScript Engine". MIT, PyPI 0.2.6 (2026-03-31, Python >= 3.12, < 3.15), last commit 2026-11-08. A small, actively touched alternative to quickjs-ng. **Sources:** https://pypi.org/project/quickjs-runtime/ ; https://pypi.org/pypi/quickjs-runtime/json ; https://github.com/jrialland/python-quickjs-runtime
- **pyduktape** (`stefano/pyduktape`): "Python integration for the Duktape Javascript interpreter". GPL, PyPI 0.0.6 (2017-08-12), last commit 2021-07-20. Legacy; Duktape itself claims ES5.1 plus partial ES2015/ES2016 (duktape.org). **Sources:** https://pypi.org/pypi/pyduktape/json ; https://github.com/stefano/pyduktape ; https://duktape.org/
- **PyV8** (`flier/pyv8`): the original V8-for-Python project, predecessor of STPyV8; last commit 2017-03-11; dead. **Source:** https://github.com/flier/pyv8 (commit Atom feed)
- **iv8** (`HanZzzzz000/iv8`): a V8-based Python extension that implements browser BOM/DOM/CSSOM APIs in C++ so browser-dependent JavaScript runs in Python without a browser; README says its Python/V8 interop layer was inspired by STPyV8. PyPI 0.1.4 (2026-07-15), Python 3.9–3.14, Windows/Linux/macOS wheels, `license` field on PyPI reads "Proprietary"; the repository offers a community edition and a Pro edition. Niche, documented mainly in Chinese; not evaluated. **Sources:** https://pypi.org/pypi/iv8/json ; https://github.com/HanZzzzz000/iv8
- **MetaCall** (`metacall/core`): "an extensible, embeddable, and interoperable cross-platform polyglot runtime" written in C/C++, Apache-2.0, PyPI 0.5.4 (2025-11-26), last commit 2026-09-20. It lists NodeJS, Vanilla JavaScript, TypeScript, Python, Ruby, C#, Java, WASM, Go, C, C++, Rust, D and Cobol support; its README shows a JavaScript file loading `./sum.py` with `require` and calling the exported Python `sum`. It is a general cross-language call runtime rather than a JavaScript-engine binding for Python. **Sources:** https://github.com/metacall/core ; https://pypi.org/pypi/metacall/json

### 3.2 Ruby

#### mini_racer — V8 embedded in Ruby

- **What it is and who maintains it.** MiniRacer is "Minimal, modern embedded V8 for Ruby", a small two-way bridge between V8 and Ruby created by Sam Saffron and maintained in the `discourse/mini_racer` repository (RubyGems `source_code_uri` points to `github.com/discourse/mini_racer/tree/v0.22.2`; `github.com/rubyjs/mini_racer` redirects to the same commit history). MIT. RubyGems lists 0.22.2 released 2026-10-23 with 37,455,080 total downloads, requiring Ruby >= 3.3; the repository's last commit is 2026-12-16. It depends on `libv8-node` `~> 24.12.0.1` (gemspec), which ships precompiled V8 binaries so V8 is not compiled from source; the README says it aims to depend on the latest stable libv8. It has an ExecJS adapter so it can serve as the Rails/ExecJS runtime. TruffleRuby is supported; JRuby and MinGW-built Ruby are not.
- **How it works.** A C++ extension (`ext/mini_racer_extension`) links against libv8-node's V8. Each `MiniRacer::Context` owns a V8 context; multiple `eval` calls share it, context usage is thread-safe, and the Ruby GVL is released while JavaScript executes so scripts can run in parallel. The bridge is deliberately minimal: `eval`, `load(path)`, `call(function, *args)`, `attach("name", proc)` to expose Ruby procs as JavaScript globals, `eval_await`/`call_await` to block on promises, `perform_microtask_checkpoint` to drain V8's microtask queue during a synchronous Ruby callback, snapshots (`MiniRacer::Snapshot`), `heap_stats`, `dispose`, and V8 flags via `Platform.set_flags!`. Errors from JS raise `MiniRacer::RuntimeError` (with file names in stack traces when `filename:` is passed) and `MiniRacer::V8OutOfMemoryError`.
- **Coverage.** V8 version is not stated numerically in the README; it follows the libv8-node dependency (`~> 24.12.0.1`, "Node.JS's V8 JavaScript engine"), so it is a current V8. The README demonstrates ES6 arrow functions, Promises (`eval_await`/`call_await`), `BigInt`, typed arrays (`Uint8Array` via `MiniRacer::Binary`), `SharedArrayBuffer`, `WebAssembly.Memory` accounting, `Date`, and snapshots. There is no per-feature ECMAScript table; coverage is V8's coverage.
- **Semantics and interop.** Ruby `Integer` and JS `BigInt` convert exactly up to a 16 MiB magnitude (about 134 million bits); larger individual values raise a serialization error rather than being truncated. Ruby `Date`/`DateTime` become JS `Date` via `to_time` (date-only `Date` means local midnight); JS dates return as Ruby `Time`. Ruby arrays/hashes and JS arrays/objects convert recursively (README example: a proc returning `{a: 1, b: [1, {a: 1}]}` comes back as `{"a" => 1, "b" => [1, {"a" => 1}]}`). `MiniRacer::Binary` returns raw bytes to JS as a `Uint8Array`. Attached Ruby procs are the only host objects exposed to JS. Async: `eval_await`/`call_await` block until the promise settles and raise on rejection; `perform_microtask_checkpoint` exists for callbacks; `eval_await`/`call_await` are not supported on TruffleRuby and cannot be nested recursively from a Ruby callback. Memory: `timeout:` (ms) interrupts long-running scripts and pending promises; `max_memory:` sets a V8 soft heap limit and, on CRuby, also tracks external backing-store memory for `ArrayBuffer`, `TypedArray`, fixed `SharedArrayBuffer` and non-shared `WebAssembly.Memory`, with documented overlapping-counter caveats (mixed fixed `SharedArrayBuffer` plus resizable/WebAssembly allocations are bounded within about 2x `max_memory`, and page-backed growable shared buffers are not tracked cumulatively).
- **Build and usage.** `gem install mini_racer`; needs a C++20 compiler (README cites gcc >= 12.2, Xcode >= 13). From the README:
  ```ruby
  context = MiniRacer::Context.new
  context.eval("var adder = (a,b)=>a+b;")
  puts context.eval("adder(20,22)")
  # => 42
  ```
  and `context.attach("math.adder", proc{|a,b| a+b})` then `context.eval("math.adder(20,22)")` → 42.
- **Limitations and known issues.** No JRuby or MinGW Ruby. Forking: V8 is not fork-safe by default; `MiniRacer::Platform.set_flags!(:single_threaded)` helps, but forks must happen only while MiniRacer is quiescent, pre-fork contexts can leak memory unless disposed, and snapshot scripts cannot use API callbacks, typed arrays or `Intl` (snapshots are architecture- and V8-version-specific and must be trusted). `max_memory` external-memory tracking has the edge cases noted above. Install failures are common enough that the README has a troubleshooting section (RubyGems/Bundler versions, `PLATFORMS`, reinstall after OS upgrades).
- **Status and licence.** MIT. RubyGems 0.22.2 (2026-10-23); last commit 2026-12-16; actively maintained.
- **Sources.** https://github.com/discourse/mini_racer ; raw `README.md`, `mini_racer.gemspec`, `lib/mini_racer/version.rb` ; https://rubygems.org/gems/mini_racer ; https://rubygems.org/api/v1/gems/libv8-node.json

#### ExecJS — the Ruby runtime abstraction

- **What it is and who maintains it.** ExecJS (`rails/execjs`, originally by Sam Stephenson, now in the Rails organisation) "lets you run JavaScript code from Ruby": it picks the best available runtime, evaluates the program, and returns the result as a Ruby object. MIT. RubyGems lists 2.10.2 released 2026-08-12 (427,731,593 total downloads) requiring Ruby >= 2.5.0; last commit 2026-08-12. It is the runtime layer behind the Rails asset pipeline (Uglifier, Terser, CoffeeScript, etc.).
- **How it works.** `lib/execjs/runtimes.rb` defines the runtimes in this autodetection order: `RubyRhino`, `GraalJS`, `Duktape`, `MiniRacer`, `Bun`, `Node`, `JavaScriptCore`, `SpiderMonkey` (marked deprecated), `JScript`, `V8`; `best_available` picks the first non-deprecated runtime that reports itself available, and `EXECJS_RUNTIME` or `ExecJS.runtime =` forces one. Four of these are in-process embeddings (RubyRhino, GraalJS, Duktape, MiniRacer); the rest are external executables (Node, Bun, `jsc`, `js`, `cscript`, `d8`) driven through runner scripts in `lib/execjs/support/`. For external runtimes, `lib/execjs/external_runtime.rb` shows the mechanism: `eval` wraps the source as a string, `compile`/`call` serialise arguments with `JSON.generate` (`"#{identifier}.apply(this, #{::JSON.generate(args)})"`), `compile` writes the source to a temp file, the runtime is invoked with `IO.popen`, and its JSON output is parsed back (`::JSON.parse(output)`) and returned.
- **Coverage.** README FAQ: only ES3 features should be counted on because older stock runtimes such as JavaScriptCore on macOS and JScript on Windows may lack ES5 (Node and current embedded engines support much more, but ExecJS's contract is the lowest common denominator). No CommonJS `require()`; `setTimeout`/`setInterval` and other timers are not defined; "shouldn't be used for any security related sandboxing". Return values must therefore be JSON-serialisable **[inference from the JSON round-trip in `external_runtime.rb`]**.
- **Semantics and interop.** Everything crossing the boundary goes through JSON: numbers become Ruby `Integer`/`Float` after parsing, strings Ruby `String`, objects `Hash`, arrays `Array`; no live JS objects, no callbacks, no shared memory. With in-process runtimes (MiniRacer, Duktape, RubyRhino, GraalJS) only the invocation path differs — the JSON contract is the same. Exceptions from the runtime are re-raised as ExecJS errors with the wrapped JavaScript stack.
- **Build and usage.** `gem install execjs`. From the README:
  ```ruby
  require "execjs"
  ExecJS.eval "'red yellow blue'.split(' ')"
  # => ["red", "yellow", "blue"]
  ```
  and `context = ExecJS.compile(source); context.call("CoffeeScript.compile", "square = (x) -> x * x", bare: true)`.
- **Limitations and known issues.** ES3-level language guarantee; no modules, no timers; not a sandbox; behaviour and performance vary with whichever runtime is detected. Historically, macOS Catalina broke JavaScriptCore detection (issue #88, 2020) and the common "Could not find a JavaScript runtime" error is resolved by installing Node.js or adding mini_racer to the Gemfile.
- **Status and licence.** MIT. RubyGems 2.10.2 (2026-08-12); last commit 2026-08-12; actively maintained.
- **Sources.** https://github.com/rails/execjs ; raw `README.md`, `lib/execjs/runtimes.rb`, `lib/execjs/external_runtime.rb` ; https://rubygems.org/gems/execjs

#### quickjs (quickjs.rb) — QuickJS for CRuby

- **What it is and who maintains it.** `quickjs.rb` (`hmsk/quickjs.rb`) is "A CRuby wrapper to run QuickJS in Ruby", published as the gem `quickjs` by Kengo Hamasaki (`hmsk`). MIT. RubyGems lists 0.22.1 released 2026-11-24 (64,722 total downloads) requiring Ruby >= 3.2.0; last commit 2026-12-10. The C extension vendors QuickJS as a git submodule from `github.com/bellard/quickjs` (not quickjs-ng).
- **How it works.** A native CRuby extension under `ext/quickjsrb` compiles the vendored QuickJS sources. `Quickjs.eval_code` is a one-shot evaluation; `Quickjs::VM` is a persistent VM; `VM#compile` returns bytecode-backed `Quickjs::Runnable`; `compile_module` returns an `Importable`; ES modules (`import`/`export`) work with a Ruby-defined `module_loader`. Ruby → JS: `define_function` exposes Ruby blocks as JS functions; `define_const`/`define_let`/`define_var` inject Ruby values; arguments to `VM#call` are converted; `VM#call` awaits async JS functions. JS → Ruby: numbers, strings, booleans, `nil`, arrays and hashes convert recursively; functions become `Quickjs::Function`; `undefined` and `NaN` have constants; `on_log` captures console output; `on_unhandled_rejection` handles unhandled promise rejections. Resource controls: `memory_limit` (default 1 GB), `max_stack_size` (default 1 MB), `timeout_msec` (default 100 ms), stack-trace `filename`. Polyfills: `std`/`os` modules, `setTimeout`/`setInterval`, W3C File, Encoding, URL and Web Crypto APIs. Memory management: `memory_usage`, `gc!`, `memory_poisoned?`, `poisoned?`, `dispose!`.
- **Coverage.** The README does not state an ECMAScript edition; the engine is Bellard's QuickJS, whose project page claims almost complete ES2025 support. The gem's own README demonstrates ES modules, `import`/`export`, persistent values and functions, async functions with `call`, and top-level-await limitations for polyfills.
- **Semantics and interop.** Conversion is recursive for basic Ruby types; `Rational`, `Complex`, `BigDecimal` and arbitrary Ruby objects are rejected by `define_*`; large integers "silently lose precision" in JavaScript (README); deep nesting is stack-dependent; serialization is bounded by `memory_limit`. Threading/GVL: `eval_code` and `Runnable#run` can release the GVL when no Ruby bridge is registered; concurrent use of one VM from two threads is refused with `ThreadError`; once a Ruby bridge is registered, GVL release is unavailable. Promise jobs: QuickJS does not auto-drain the job queue after synchronous evaluation (unlike V8/mini_racer), so queued `.then` callbacks need `drain_jobs!`.
- **Build and usage.** `gem install quickjs`. From the README:
  ```ruby
  require "quickjs"
  Quickjs.eval_code("const fn = (n, p) => n ** p; fn(2, 8);") # => 256
  vm = Quickjs::VM.new
  vm.eval_code('const a = { b: "c" };')
  vm.eval_code("a.b;") # => "c"
  ```
- **Limitations and known issues.** No auto-drain of promise jobs; `define_*` limited to basic types; big-integer precision loss; bytecode caches are tied to the QuickJS build (include the gem version); preloaded/registered modules bypass `module_loader` authorisation; `define_var` cannot protect against prior JS having modified `globalThis`; polyfills cannot use top-level `await`; `os.signal` and `os.ttySetRaw` are unsafe across concurrent VMs; disposing a VM during evaluation raises `ThreadError`.
- **Status and licence.** MIT. RubyGems 0.22.1 (2026-11-24); last commit 2026-12-10; actively maintained.
- **Sources.** https://github.com/hmsk/quickjs.rb ; raw `.gitmodules`, `quickjs.gemspec` ; https://rubygems.org/gems/quickjs ; https://bellard.org/quickjs/

#### mquickjs (mquickjs-ruby) — a MicroQuickJS sandbox

- **What it is and who maintains it.** MQuickJS (`stefanoverna/mquickjs-ruby`, by Stefano Verna) is "a JavaScript Sandbox for Ruby" built on MicroQuickJS, Fabrice Bellard's minimal QuickJS-derived engine, via a native C extension. The gemspec declares the name `mquickjs`, MIT licence, and Ruby >= 2.7.0; GitHub's licence API reports "NOASSERTION" (the gemspec and README say MIT). The repository's last commit is 2025-12-31 and it has 1 star. No RubyGems listing was found for `mquickjs` or `mquickjs-ruby` (RubyGems API returned 404 and the gem search returned nothing), so installation appears to be from source despite the README's "From RubyGems" section.
- **How it works.** A build step compiles a host tool that generates the JavaScript standard-library header, then compiles the Ruby extension against it. `MQuickJS.eval(code)` runs one-shot; `MQuickJS::Sandbox.new(memory_limit:, timeout_ms:, console_log_max_size:, http:)` creates an isolated global scope with no filesystem, process, module or DOM access; network access is only through an opt-in Ruby-controlled `fetch()` with URL allow/deny lists, private-IP blocking with DNS-rebinding checks, port/method allowlists, per-eval request limits, size caps and timeouts. `set_variable` accepts nil, booleans, numbers, strings, symbols, arrays and hashes and values persist across evaluations; results convert back to Ruby with console output attached. Error classes: `SyntaxError`, `JavascriptError`, `TimeoutError`, `MemoryLimitError`, `HTTPBlockedError`, `HTTPLimitError`, `HTTPError`.
- **Coverage.** The README is unusually explicit: "ES5-ish". Supported: ES5-era syntax and a minimal standard library. Not supported: `let`/`const`, arrow functions, template literals, destructuring, spread, classes, `Symbol`/`Map`/`Set`, promises, async/await, timers, modules, Node/browser APIs, and `new Date()` (though `Date.now()` works).
- **Semantics and interop.** Fixed memory allocation (default 50 KB, minimum 10 KB), execution timeouts, bounded console output; values cross as plain Ruby data, not live objects; no `eval()` and no file I/O inside JS. The README itself warns the engine is "young and minimal", that the sandbox is defense-in-depth only, and that untrusted code needs container/VM isolation.
- **Build and usage.** README: `result = MQuickJS.eval('2 + 2'); result.value # => 4`.
- **Status and licence.** MIT per gemspec. Not published on RubyGems as far as could be verified; last commit 2025-12-31; experimental.
- **Sources.** https://github.com/stefanoverna/mquickjs-ruby ; raw `README.md`, `mquickjs.gemspec` ; RubyGems gem API and search API ; https://bellard.org/mquickjs/ (linked from the README)

#### therubyracer — the abandoned V8 bridge

- **What it is.** therubyracer (`cowboyd/therubyracer`) was the long-standing V8-binding gem: "Call JavaScript code and manipulate JavaScript objects from ruby. Call ruby code and manipulate ruby objects from javascript" (RubyGems description). MIT. RubyGems: 0.12.3 released 2017-01-05, 59,928,291 total downloads; last commit 2023-12-04. Its gemspec depends on `libv8 ~> 3.16.14.15`, i.e. a 2013-era V8 built from source; the `libv8` repository is itself archived (last push 2023-12-04).
- **Status.** The maintainers of mini_racer describe therubyracer as "no longer maintained"; the READMEs and issue trackers of downstream projects treat `therubyracer`/`libv8` as dead and recommend removing it (ExecJS can use Node.js) or migrating to mini_racer. Building `libv8` 3.16 fails on modern toolchains and Apple Silicon (several Stack Overflow and GitHub issue reports surfaced in search). **[inference]** Its JavaScript coverage is that of V8 3.16: ES5-era, no ES2015 features.
- **Sources.** https://rubygems.org/gems/therubyracer ; https://github.com/cowboyd/therubyracer (gemspec, commit Atom feed) ; https://github.com/rubyjs/libv8 ; https://github.com/discourse/mini_racer (README)

#### Smaller Ruby entries

- **duktape (duktape.rb)** (`judofyr/duktape.rb`): "Bindings to the Duktape JavaScript interpreter", a C extension. MIT, RubyGems 2.7.0.0 (2023-02-12; the version tracks Duktape 2.7.0), last commit 2026-06-05. API: `Duktape::Context.new`, `exec_string`, `eval_string`, `get_prop`, `call_prop`, `define_function` (Ruby block callable from JS). Numbers come back as Ruby floats (`eval_string('1 + 1') # => 2.0`). JS runtime errors become `Duktape::Error` with Ruby-equivalent subclasses for `SyntaxError`, `TypeError`, etc.; interpreter faults raise `Duktape::InternalError`. It is one of ExecJS's built-in in-process runtimes. Duktape supports ES5.1 with some ES2015+ semantics and partial ES2015/ES2016 (duktape.org). **Sources:** https://github.com/judofyr/duktape.rb ; raw `README.md` ; https://rubygems.org/api/v1/gems/duktape.json ; https://duktape.org/
- **therubyrhino** (`cowboyd/therubyrhino`): embeds Mozilla Rhino in JRuby with bidirectional object access (RubyGems description). MIT, RubyGems 2.1.2 (2019-06-23), last commit 2020-10-30; JRuby only. It is the first runtime in ExecJS's detection list and is usable only on JRuby. **Sources:** https://rubygems.org/api/v1/gems/therubyrhino.json ; https://github.com/cowboyd/therubyrhino ; https://github.com/rails/execjs
- **libv8-node** (`rubyjs/libv8-node`): "Node.JS's V8 JavaScript engine for multiplatform goodness", the precompiled V8 binary gem that mini_racer depends on (24.12.0.1, 2025-12-26; MIT; last commit 2025-12-28). It is a support component, not an interpreter API. **Sources:** https://rubygems.org/api/v1/gems/libv8-node.json ; https://github.com/rubyjs/libv8-node
- **mini_racer_rs** (`andymai/mini_racer_rs`): "provides the same MiniRacer Ruby API as mini_racer 0.22.2 using Rust and V8 15.2", MIT, RubyGems 1.8.0 (2026-10-24), precompiled native gems for Linux and macOS plus a source gem; explicitly not affiliated with the mini_racer maintainers. It uses a newer V8 (15.2) than mini_racer's libv8-node-derived V8, which makes it worth watching, but its maturity was not assessed. **Sources:** https://rubygems.org/api/v1/gems/mini_racer_rs.json
- **johnson**: a historical SpiderMonkey embedding for Ruby ("Johnson wraps JavaScript in a loving Ruby embrace. It embeds the Mozilla SpiderMonkey JavaScript engine", RubyGems search result, version 1.2.0). Listed for completeness; its release date and maintenance status were not checked. **Source:** https://rubygems.org/api/v1/search.json?query=johnson

### 3.3 JavaScript → Ruby source transpilers

This survey found no maintained JavaScript-to-Ruby transpiler. RubyGems searches for `js2ruby`, `js2rb`, `js-to-ruby` and `javascript-to-ruby` returned no transpiler gem (only `js_regex_to_ruby`, which converts ECMAScript regular expressions, and Ruby wrappers around Babel or Uglify/Terser, which produce JavaScript). Web searches surfaced two web tools:

- **JavaScript to ruby Helper** (https://js2ruby.inspirnathan.com/) is a dropdown-based reference tool: the user picks a JavaScript method and sees the JavaScript and Ruby snippets side by side. The selector lists 33 Array entries, 2 Object helpers, 4 Promise/async items and 24 String entries; there is no free-form source input, so it is a teaching aid rather than a converter. No source link or licence is shown.
- **js-to-ruby.vercel.app** is indexed as a "JavaScript to Ruby Compiler" described as a "simplistic and naive compiler"; the page timed out on fetch and no source repository was located. It is marked **[unverified]**.

### 3.4 Toy and adjacent JavaScript → Python converters

These were discovered during the search and are listed for completeness; none is production-usable.

- **JSConvert** (`JonBoynton/JSConvert`): a Python 3 tool "for transpiling JavaScript ES6 source into other languages", principally Python and JavaScript. It is a rules engine built around `CodeRule` classes (`jsconvert.pyrules` for Python); unsupported features pass through rather than fail; the README lists gaps in `for` loops, `do...while`, promises, typed variables, arrays and imported libraries. Apache-2.0, 32 commits, 10 stars, last commit 2022-06-08. The parser is not identified in the README. **Sources:** https://github.com/JonBoynton/JSConvert ; commit Atom feed
- **thu-js-to-py-compiler** (`metalboyrick/thu-js-to-py-compiler`): "An ANTLR based simple JavaScript to Python transpiler". An ANTLR4 grammar (`Js2Py.g4`) generates a Python lexer/parser; a listener (`Js2PyCodeGenListener.py`) emits Python; `main.py yourfile.js` writes `output.py`. No ECMAScript version is claimed; examples are `palindrome.js` and `quicksort.js`; no licence text displayed; 31 commits, 6 stars, last commit 2021-01-04. **Sources:** https://github.com/metalboyrick/thu-js-to-py-compiler ; commit Atom feed
- **convert-js2py** (`PB2204/Convert-JavaScript-To-Python`): an npm package and CLI (`js-to-python test.js output`) exposing `translateJSToPython(jsCode)`. The README's only example converts `console.log("Hello, World!")` and states "This can't convert a complex JavaScript code into a Python code now". The conversion method is not documented. MIT (repository sidebar), 9 commits, 33 stars, last commit 2023-09-25. **Sources:** https://github.com/PB2204/Convert-JavaScript-To-Python ; commit Atom feed
- **ccxt/ast-transpiler** (adjacent, TypeScript input): a TypeScript-to-many-languages transpiler built on the TypeScript compiler API and type checker, targeting Python, PHP, C#, Go, Java and Rust (the repository description also mentions C++). It handles classes, functions, loops, async/await and common built-ins, leaves import/export statements to the host, and uses types to disambiguate (for example `.length` → `len` vs `count`). Marked "WORK IN PROGRESS" and **archived by the owner on 2026-12-15**; MIT; 4,858 commits. It is the most developed multi-target transpiler found, but it takes TypeScript and is no longer maintained. **Source:** https://github.com/ccxt/ast-transpiler
- **Werewolf** (`barbalet/werewolf`) occasionally appears in "JS to Ruby/Python" searches: it transpiles a subset of **C** to Java, JavaScript, Ruby, Rust and Python and is explicitly framed as a satire; it is not a JavaScript converter. **Source:** https://github.com/barbalet/werewolf

## 4. Gaps and observations

### 4.1 What no implementation does well

- **Translating modern JavaScript into readable Python or Ruby source.** Nothing maintained does this. Js2Py is the only semantically serious JavaScript → Python translator, it stopped at ECMAScript 5.1 (with an experimental ES6 path that works by translating Babel's ES2015-to-ES5 output, at a cost of about 15 seconds of import time), it has had no release or commit since 2022-11-06, and its `disable_pyimport()` sandbox escape (CVE-2024-28397) has no patched version on the advisory. For JavaScript → Ruby, this survey found no transpiler gem at all: only a dropdown-based lookup website, an unreachable web page, and a regex-only converter gem. The small converters that exist (JSConvert, thu-js-to-py-compiler, convert-js2py) are incomplete experiments; the most developed one (ccxt/ast-transpiler) takes TypeScript and was archived in December 2026.
- **A shared runtime abstraction in Python that is alive.** Ruby has had ExecJS continuously since the Rails asset pipeline era (2.10.2, August 2026). Python's equivalent, PyExecJS, is explicitly EOL and archived; two forks (PyExecJS2 from 2022 and exejs from 2026) attempt to replace it, but neither has ExecJS's reach.
- **A pure-language JavaScript interpreter.** Js2Py is the only notable pure-Python interpreter and it is unmaintained; this survey found no pure-Ruby JavaScript interpreter at all. Every actively maintained Ruby option is a C extension (mini_racer, quickjs.rb, mquickjs-ruby, duktape.rb, therubyrhino) or an external process (ExecJS with Node/Bun/JavaScriptCore/JScript/V8).
- **Sandboxing.** No binding reviewed is a security boundary. Js2Py has an unpatched RCE advisory; ExecJS says outright it should not be used for sandboxing; PyMiniRacer's architecture page lists V8 vulnerabilities and a past PyMiniRacer CVE and recommends gVisor-class isolation for hostile code; mquickjs-ruby's README says the same and warns the engine is young. Engine-level limits (mini_racer `timeout:`/`max_memory:`, quickjs.rb `memory_limit`/`timeout_msec`, quickjs-ng limits, PythonMonkey's separate process-free design) reduce accidental resource exhaustion but are not isolation.
- **Browser or Node.js environments.** Embedded engines give you ECMAScript (plus WebAssembly and `Intl`); they do not give you the DOM, `fetch` (except mquickjs-ruby's opt-in HTTP), `fs`, or npm. The only ways to get those are to bridge to real Node.js (JSPyBridge) or have ExecJS/exejs/PyExecJS detect a Node.js executable, or to use a browser-emulation layer such as iv8 (unassessed).

### 4.2 Common failure modes across embedded engines

- **Lossy value marshalling.** The simplest bridges cross through JSON (dukpy, ExecJS, PyExecJS), so only JSON-serialisable data survives and live objects/functions are lost. Richer bridges expose live views (PythonMonkey's `JSObjectProxy`/`JSArrayProxy` as `dict`/`list` subclasses; PyMiniRacer's `MutableMapping`/`MutableSequence`; JSPyBridge's cross-process proxies) but normally still do not preserve prototype chains, symbols, property descriptors/getters or object identity in the host's native types; PythonMonkey's README explicitly says JS objects are represented through a `Dict` subclass for compatibility and only own properties are coerced.
- **`undefined` vs `null` vs `None`/`nil`.** This is handled differently everywhere: PyMiniRacer maps `null` to `None` and `undefined` to a `JSUndefined` sentinel (a breaking change noted in its docs); Js2Py maps both `PyJsUndefined` and `PyJsNull` to `None` in `to_python()`; PythonMonkey lists intrinsics `null`/`undefined` as passed by value. Ruby bindings generally return `nil`; the READMEs do not draw a distinction.
- **Numbers.** JS has one double type; Python separates `int` and `float`; Ruby separates `Integer` and `Float`. Each binding papers over this differently: Js2Py converts whole-number doubles to Python `int`; PythonMonkey reports JS numbers as `Float` and Python `int` as JS number, with BigInt as `pythonmonkey.bigint`; duktape.rb returns `2.0` for `1 + 1`; mini_racer converts `Integer`/`BigInt` exactly up to 16 MiB and rejects larger values; quickjs.rb warns that large integers silently lose precision in JavaScript. `NaN`, `±Infinity`, `-0`, integers beyond 2^53 and JS 32-bit bitwise semantics are not documented as handled by any wrapper.
- **Garbage collection and reference cycles across the boundary.** None of the READMEs or docs fetched (PythonMonkey, PyMiniRacer, mini_racer, quickjs.rb, dukpy, ExecJS) describes a cross-language cycle collector or ownership protocol. PythonMonkey's docs list `WeakRef`/`FinalizationRegistry` but contain no dedicated GC design discussion; PyMiniRacer keeps the context alive from the Python wrapper and manages callback lifetimes with integer IDs on the C++ side; mini_racer and quickjs.rb offer explicit `dispose`/`dispose!` and context-level limits. A JS object referencing a Python object referencing that JS object is therefore the classic leak hazard, and its behaviour is undocumented rather than solved.
- **Async and event loops.** JavaScript's job queue does not run by itself in a host process: PythonMonkey requires a running Python `asyncio` loop for `setTimeout` and Promise coercion; PyMiniRacer uses `asyncio` internally and requires `await` or `promise.get()`; mini_racer blocks with `call_await`/`eval_await`; quickjs.rb requires explicit `drain_jobs!` because QuickJS (unlike V8) does not drain promise jobs after synchronous evaluation; ExecJS has no timers at all. There is no general mapping between JS microtasks and Python/Ruby concurrency.
- **Threading and the GIL/GVL.** Embeddings differ sharply. mini_racer releases the Ruby GVL while JavaScript runs; quickjs.rb can release the GVL only while no Ruby bridge is registered and refuses concurrent use of one VM; quickjs-ng (Python) makes each `Context` single-thread-only and offers a `Function` helper thread; dukpy, PythonMonkey and PyMiniRacer's Python-side GIL behaviour are not documented in the pages fetched (PyMiniRacer serialises all V8 work onto one message-loop thread); Js2Py is pure Python and so bound by the GIL. Free-threaded CPython is explicitly addressed only by quickjs-ng.

### 4.3 Language-specific observations

- **Ruby:** the ecosystem has standardised on ExecJS as the runtime abstraction, with Node.js as the usual external runtime and mini_racer as the usual in-process runtime. The in-process runtime choices are V8 (mini_racer, mini_racer_rs), QuickJS (quickjs.rb), MicroQuickJS (mquickjs-ruby) and Duktape (duktape.rb); therubyracer (V8 3.16) and therubyrhino (JRuby/Rhino) are legacy. JRuby has no supported V8 binding; ExecJS's GraalJS runtime and therubyrhino are the JRuby/TruffleRuby paths. V8 is obtained as a precompiled binary through libv8-node, which avoids the source-build failures that killed libv8 3.16.
- **Python:** QuickJS bindings are fragmented — `quickjs` (archived), `quickjs-ng` (active, drop-in), `quickjs-runtime` (active, small), `python-quickjs-ng` (PyPI 0.15.1.1, 2026-06-25, same homepage as quickjs-ng; relationship unconfirmed) and dukpy (vendored QuickJS). V8 bindings that were once standard (PyV8, v8-cffi, STPyV8, Sqreen's py-mini-racer) are archived or superseded, leaving bpcreech's `mini-racer` as the maintained V8 option, PythonMonkey as the maintained SpiderMonkey option, and JSPyBridge as the maintained Node.js-process option.
- **Ecosystem drift is visible in dates.** Several widely cited projects are dead or archived: PyV8 (2017), v8-cffi (archived 2024), PyExecJS (EOL, archived), therubyracer (last release 2017), quickjs for Python (archived), STPyV8 (archived June 2026), ccxt/ast-transpiler (archived December 2026), RubyJS-Vite (archived). Any recommendation that pre-dates 2025 should be re-checked.

### 4.4 What a new JS → Python or JS → Ruby converter would have to solve

1. **A modern front end.** Parse full ECMAScript 2025 (or reuse an existing parser such as Babel, Acorn/ESTree, oxc, or the TypeScript compiler API as ccxt/ast-transpiler does). Writing an ANTLR grammar over a subset (thu-js-to-py-compiler) or reusing an esprima-era parser (pyjsparser, last released 2019) cannot cover modern syntax. Keeping a source map back to JavaScript matters if the output is meant to be debugged.
2. **Semantics, not just syntax.** The hard part is the runtime model: JavaScript doubles and 32-bit bitwise operators, UTF-16 strings and `.length`, prototype chains, getters/setters, property enumeration order, `this` binding rules, `new`, closures and hoisting, `var` vs `let`/`const` temporal dead zone, classes with private fields and static blocks, `Symbol`, iterators and generators, `Proxy`/`Reflect`, typed arrays and `ArrayBuffer`, `BigInt`, `Map`/`Set`/`WeakMap`, regular-expression dialect differences, `Intl`, and strict mode. A translator must either emit code against a JavaScript-semantics runtime library in the host language (Js2Py's `PyJs*` classes) or rewrite each construct into host idioms and accept semantic drift.
3. **Async, honestly.** Promises, `async`/`await`, generators, async generators, `queueMicrotask`, timers and the microtask/macrotask ordering have no direct Python or Ruby equivalent. The converter must either build an event loop on top of `asyncio`/Ruby threads or restrict the supported subset and say so.
4. **Dynamic code.** `eval`, `new Function`, `with`, and runtime `Proxy` handlers cannot be statically translated. Js2Py resolves this by shipping an interpreter for the whole language, which is why it exists as both translator and interpreter; a new converter must either embed an engine for those cases or reject them explicitly.
5. **Modules.** ES modules and CommonJS (`require`, `module.exports`) need a module-resolution strategy; ccxt/ast-transpiler leaves import/export to the host and returns them as metadata, and dukpy and PythonMonkey delegate module loading to their engines.
6. **Host interop.** Exposing Python/Ruby objects and functions to translated JavaScript, mapping exceptions and stack traces, and deciding how host concurrency interacts with JS execution.
7. **Verification.** No JavaScript → Python/Ruby transpiler found publishes a Test262 run or a differential test suite against a real engine. A credible new converter would need Test262 subsets and differential testing against V8/SpiderMonkey, plus an honest feature-coverage table, because documented claims have historically lagged reality (Js2Py's "virtually any JavaScript code" on PyPI versus its ES5.1 scope).
8. **A realistic alternative.** For most use cases the productive answer is not to convert source at all: embed an engine and accept native binaries (mini-racer, PythonMonkey, quickjs-ng for Python; mini_racer, quickjs.rb for Ruby), or bridge to Node.js when the npm/browser ecosystem is needed (JSPyBridge; ExecJS with Node; exejs/PyExecJS). A new converter should be justified by a need that embedding does not meet — for example, static analysis, migration of a small ES5 codebase to readable Python, or an environment where native extensions are forbidden and pure-Python/Pure-Ruby output is mandatory (in which case Js2Py-style engine-free translation is the only precedent, and its ES5.1 ceiling is the bar to beat).

## 5. Sources

All pages were fetched on 2026-12-20. "Atom feed" refers to GitHub's `.atom` commit/release/tag feed for the repository, used to read the latest commit or release date.

**Python — Js2Py and supporting parser**
- https://github.com/PiotrDabkowski/Js2Py — README: translation approach, ES5.1 coverage, limitations, usage, ES6-via-Babel, Python 2/3
- https://raw.githubusercontent.com/PiotrDabkowski/Js2Py/master/README.md — same, raw text
- https://raw.githubusercontent.com/PiotrDabkowski/Js2Py/master/js2py/translators/translator.py — `pyjsparser` import, `DEFAULT_HEADER = "from js2py.pyjs import *"`, `translate_js`
- https://raw.githubusercontent.com/PiotrDabkowski/Js2Py/master/js2py/base.py — `PyJs*` classes, `to_python()` conversion
- https://raw.githubusercontent.com/PiotrDabkowski/Js2Py/master/js2py/__init__.py — module docstring, feature notes
- https://pypi.org/project/Js2Py/ and https://pypi.org/pypi/js2py/json — version 0.74, 2022-11-06, MIT, description
- https://github.com/PiotrDabkowski/Js2Py/commits/master.atom — last commit 2022-11-06
- https://github.com/advisories/GHSA-h95x-26f3-88hr — CVE-2024-28397, affected `<= 0.74`, CVSS v4 8.7, no patch listed, published 2024-06-20
- https://pypi.org/pypi/pyjsparser/json — pyjsparser 2.7.1, 2019-04-21, MIT

**Python — PythonMonkey**
- https://github.com/Distributive-Network/PythonMonkey — README: architecture, features, value table, limitations
- https://raw.githubusercontent.com/Distributive-Network/PythonMonkey/main/README.md — same, raw text (data interchange, roadmap, type transfer)
- https://docs.pythonmonkey.io/ — docs: value proxies, `eval` options, limitations, absence of GC discussion
- https://pypi.org/project/pythonmonkey/ and https://pypi.org/pypi/pythonmonkey/json — 1.5.1, 2026-11-13, MIT, Python >= 3.8,< 4.0, wheel matrix
- https://github.com/Distributive-Network/PythonMonkey/releases.atom — v1.5.1/v1.5.0 dates
- https://github.com/Distributive-Network/PythonMonkey/commits/main.atom — last commit 2026-12-08

**Python — PyMiniRacer / mini-racer**
- https://github.com/bpcreech/PyMiniRacer — README: features, asyncio/ctypes description, history, Python versions
- https://raw.githubusercontent.com/bpcreech/PyMiniRacer/main/README.md — usage examples, MutableMapping/MutableSequence, JS functions
- https://pypi.org/project/mini-racer/ and https://pypi.org/pypi/mini-racer/json — 0.14.1, 2026-02-01, ISC, Python >= 3.10, V8 14.4, changelog, wheel platforms, `JSUndefined`, `wrap_py_function`
- https://bpcreech.com/PyMiniRacer/architecture/ — isolate/message-loop architecture, ValueHandle, callbacks, security caveats
- https://pypi.org/pypi/py-mini-racer/json — legacy 0.6.0, 2021-04-22, ISC
- https://github.com/sqreen/PyMiniRacer — legacy project; GitHub API metadata (last push 2024-06-15)
- https://github.com/bpcreech/PyMiniRacer/releases.atom and /commits/main.atom — dates

**Python — dukpy and QuickJS**
- https://github.com/amol-/dukpy — README: evaljs/JSRuntimeError, docs links
- https://raw.githubusercontent.com/amol-/dukpy/master/README.rst — transformations, module loading, limitations, usage
- https://raw.githubusercontent.com/amol-/dukpy/master/setup.py — compiles `src/quickjs/quickjs-amalgam.c`
- https://raw.githubusercontent.com/amol-/dukpy/master/pyproject.toml — version 0.6.0, Python >= 3.9, classifiers, MIT
- https://raw.githubusercontent.com/amol-/dukpy/master/src/quickjs/VERSION — `v0.11.0`
- https://pypi.org/project/dukpy/ and https://pypi.org/pypi/dukpy/json — 0.6.0, 2026-07-23, MIT, "3 - Alpha"
- https://github.com/amol-/dukpy/commits/master.atom and /releases.atom — dates (0.6.0, 0.5.1, 0.5.0)
- https://bellard.org/quickjs/ — upstream QuickJS claims (almost complete ES2025, MIT, Bellard/Gordon)
- https://github.com/genotrance/quickjs-ng and https://raw.githubusercontent.com/genotrance/quickjs-ng/main/README.md — wrapper features, threading, limitations, licence
- https://pypi.org/project/quickjs-ng/ and https://pypi.org/pypi/quickjs-ng/json — 0.18.0.2, 2026-11-17, Python >= 3.10, wheels, limitations
- https://github.com/genotrance/quickjs-ng/releases.atom and /commits/main.atom — dates
- https://github.com/quickjs-ng/quickjs — raw README (aims to support latest ECMAScript specification)
- https://github.com/PetterS/quickjs and https://raw.githubusercontent.com/PetterS/quickjs/master/README.md — "Archived" notice, API, type conversion, limits
- https://raw.githubusercontent.com/PetterS/quickjs/master/LICENSE — MIT
- https://pypi.org/project/quickjs/ and https://pypi.org/pypi/quickjs/json — 1.19.4, 2023-11-19, wheel tags
- https://github.com/PetterS/quickjs/commits/master.atom — feed dates 2026-01-01 and 2025-08-22
- https://pypi.org/project/quickjs-runtime/ and https://pypi.org/pypi/quickjs-runtime/json — 0.2.6, 2026-03-31, MIT, Python >= 3.12
- https://github.com/jrialland/python-quickjs-runtime/commits/main.atom — last commit 2026-11-08
- https://pypi.org/pypi/python-quickjs-ng/json — 0.15.1.1, 2026-06-25, homepage same as quickjs-ng

**Python — other V8 / Duktape bindings**
- https://github.com/cloudflare/stpyv8 and https://raw.githubusercontent.com/cloudflare/stpyv8/master/README.md — what it is, usage examples, Python 3.9+, Boost.Python, build requirements
- https://pypi.org/pypi/stpyv8/json — 13.1.201.22, 2025-01-09, Apache-2.0
- GitHub API `https://api.github.com/repos/cloudflare/stpyv8` — archived `true`, pushed 2026-04-23, Apache-2.0
- https://github.com/nitely/v8-cffi — README: V8 4.9.385.33, Linux-x64, Python 2.7/3.4/3.5, PyPy 5.3, MIT
- GitHub API `https://api.github.com/repos/nitely/v8-cffi` — archived `true`, pushed 2017-04-30
- https://github.com/flier/pyv8 — commit Atom feed (2017-03-11); named as origin in STPyV8 README
- https://pypi.org/pypi/pyduktape/json — 0.0.6, 2017-08-12, GPL
- https://github.com/stefano/pyduktape/commits/master.atom — 2021-07-20
- https://duktape.org/ — ES5.1 with partial ES2015/ES2016 claim, MIT
- https://pypi.org/pypi/iv8/json — 0.1.4, 2026-07-15, Proprietary, Python >= 3.9, "Run JavaScript with full browser APIs in Python, powered by V8"
- https://raw.githubusercontent.com/HanZzzzz000/iv8/main/README.md — architecture, STPyV8 inspiration, community/Pro editions, Python 3.9–3.14
- https://github.com/HanZzzzz000/iv8/commits/main.atom — 2026-07-15

**Python — runtime abstractions, Node.js bridge, polyglot runtime**
- https://github.com/doloopwhile/PyExecJS and https://raw.githubusercontent.com/doloopwhile/PyExecJS/master/README.rst — EOL notice, runtimes, speed/text caveat, usage
- https://pypi.org/pypi/PyExecJS/json — 1.5.1, 2018-01-18, MIT
- GitHub API `https://api.github.com/repos/doloopwhile/PyExecJS` — archived `true`, pushed 2020-04-04
- https://pypi.org/pypi/PyExecJS2/json — 1.6.1, 2022-04-29, MIT
- https://pypi.org/project/exejs/ — 1.0.1, 2026-06-28, description
- https://raw.githubusercontent.com/UlionTse/exejs/main/LICENSE — Apache-2.0
- https://github.com/UlionTse/exejs/commits/main.atom — 2026-06-28
- https://github.com/extremeheat/JSPyBridge and https://raw.githubusercontent.com/extremeheat/JSPyBridge/master/README.md — features, comparison table, usage, requirements, "Work in progress"
- https://raw.githubusercontent.com/extremeheat/JSPyBridge/master/docs/python.md — NodeJS process spawning/control
- https://pypi.org/pypi/javascript/json — `javascript` 1!1.2.6, 2025-09-25
- GitHub API `https://api.github.com/repos/extremeheat/JSPyBridge` — pushed 2025-09-25, MIT
- https://github.com/extremeheat/JSPyBridge/releases.atom — Release 1.2.6, 2025-09-25
- https://github.com/metacall/core — languages, JS `require('./sum.py')` example, Apache-2.0, stars/commits
- https://pypi.org/pypi/metacall/json — 0.5.4, 2025-11-26, Apache-2.0
- https://github.com/metacall/core/commits/master.atom — 2026-09-20

**Ruby — mini_racer and ExecJS**
- https://github.com/discourse/mini_racer and https://raw.githubusercontent.com/discourse/mini_racer/main/README.md — features, GVL release, timeouts, memory limits, type conversion, snapshots, fork safety, limitations
- https://raw.githubusercontent.com/discourse/mini_racer/main/mini_racer.gemspec — `libv8-node` dependency, Ruby >= 3.3, MIT
- https://raw.githubusercontent.com/discourse/mini_racer/main/lib/mini_racer/version.rb — VERSION 0.22.2, LIBV8_NODE_VERSION "~> 24.12.0.1"
- https://rubygems.org/gems/mini_racer — 0.22.2, 2026-10-23, Ruby >= 3.3, MIT, downloads, source URI
- https://github.com/discourse/mini_racer/releases.atom and /commits/main.atom — dates (v0.22.2 2026-10-23; last commit 2026-12-16)
- https://github.com/rails/execjs and https://raw.githubusercontent.com/rails/execjs/master/README.md — runtime list, FAQ (ES3, no CommonJS/timers, no sandboxing), usage, MIT
- https://raw.githubusercontent.com/rails/execjs/master/lib/execjs/runtimes.rb — autodetect order, deprecated SpiderMonkey, external runtime definitions
- https://raw.githubusercontent.com/rails/execjs/master/lib/execjs/external_runtime.rb — JSON serialisation, tempfile, IO.popen, JSON.parse of output
- https://rubygems.org/gems/execjs — 2.10.2, 2026-08-12, Ruby >= 2.5.0, MIT, downloads
- https://github.com/rails/execjs/releases.atom and /commits/master.atom — dates

**Ruby — quickjs.rb, mquickjs-ruby, therubyracer, others**
- https://github.com/hmsk/quickjs.rb — features, type conversion, threading/GVL, limitations, usage
- https://raw.githubusercontent.com/hmsk/quickjs.rb/main/.gitmodules — QuickJS submodule from bellard/quickjs
- https://raw.githubusercontent.com/hmsk/quickjs.rb/main/quickjs.gemspec — name `quickjs`, MIT, Ruby >= 3.2.0
- https://rubygems.org/gems/quickjs — 0.22.1, 2026-11-24, downloads
- https://github.com/hmsk/quickjs.rb/releases.atom and /commits/main.atom — dates
- https://github.com/stefanoverna/mquickjs-ruby and https://raw.githubusercontent.com/stefanoverna/mquickjs-ruby/main/README.md — sandbox features, ES5-ish coverage list, security notice, usage
- https://raw.githubusercontent.com/stefanoverna/mquickjs-ruby/main/mquickjs.gemspec — name `mquickjs`, MIT, Ruby >= 2.7.0
- https://github.com/stefanoverna/mquickjs-ruby/commits/main.atom — 2025-12-31; GitHub API metadata (NOASSERTION licence, 1 star)
- https://rubygems.org/api/v1/gems/mquickjs.json and https://rubygems.org/api/v1/search.json?query=mquickjs — 404 / no results
- https://rubygems.org/gems/therubyracer and https://rubygems.org/api/v1/gems/therubyracer.json — 0.12.3, 2017-01-05, MIT, downloads
- https://raw.githubusercontent.com/cowboyd/therubyracer/master/therubyracer.gemspec — `libv8 ~> 3.16.14.15`
- https://github.com/cowboyd/therubyracer/commits/master.atom — 2023-12-04
- GitHub API `https://api.github.com/repos/rubyjs/libv8` — archived `true`, pushed 2023-12-04
- https://rubygems.org/api/v1/gems/therubyrhino.json — 2.1.2, 2019-06-23, MIT
- https://github.com/cowboyd/therubyrhino/commits/master.atom — 2020-10-30
- https://rubygems.org/api/v1/gems/duktape.json — 2.7.0.0, 2023-02-12, MIT, homepage github.com/judofyr/duktape.rb
- https://raw.githubusercontent.com/judofyr/duktape.rb/master/README.md — API, exceptions, `2.0` example, `define_function`
- https://github.com/judofyr/duktape.rb/commits/master.atom — 2026-06-05
- https://rubygems.org/api/v1/gems/libv8-node.json — 24.12.0.1, 2025-12-26, MIT; https://github.com/rubyjs/libv8-node/commits/main.atom — 2025-12-28
- https://rubygems.org/api/v1/gems/mini_racer_rs.json — 1.8.0, 2026-10-24, MIT, V8 15.2
- https://rubygems.org/api/v1/search.json?query=johnson — johnson 1.2.0 description; other RubyGems searches (duktape, therubyrhino, libv8-node, mini_racer, quickjs, execjs, js2ruby, js2rb, js-to-ruby, javascript-to-ruby, rubyjs-vite)

**JS → Ruby tools and toy converters**
- https://js2ruby.inspirnathan.com/ — dropdown lookup tool, entry counts, no source link
- https://js-to-ruby.vercel.app/ — fetch timed out (ETIMEDOUT); only search-result description used
- https://rubygems.org/api/v1/search.json?query=js-to-ruby — `js_regex_to_ruby` 0.1.3 listing; no JS → Ruby transpiler gem
- https://github.com/JonBoynton/JSConvert — README, rules engine, gaps, Apache-2.0, stars; commit Atom feed 2022-06-08
- https://github.com/metalboyrick/thu-js-to-py-compiler — README, ANTLR grammar, codegen listener; commit Atom feed 2021-01-04
- https://github.com/PB2204/Convert-JavaScript-To-Python — README, `convert-js2py`, limitation quote; commit Atom feed 2023-09-25
- https://github.com/ccxt/ast-transpiler — README, output languages, TypeScript compiler API, archived 2026-12-15, MIT
- https://github.com/barbalet/werewolf — C-to-multiple-languages satire, not a JavaScript converter

**Reverse direction (Python/Ruby → JavaScript)**
- https://pypi.org/pypi/transcrypt/json — 3.9.5, 2026-06-20, Apache 2.0; https://www.transcrypt.org/ (homepage); https://raw.githubusercontent.com/QQuick/Transcrypt/master/LICENSE — Apache-2.0; https://github.com/QQuick/Transcrypt/commits/master.atom — 2026-06-20
- https://pypi.org/pypi/brython/json — 3.15.1, 2026-12-05; https://raw.githubusercontent.com/brython-dev/brython/master/LICENCE.txt — BSD-3-Clause; https://github.com/brython-dev/brython/commits/master.atom — 2026-12-17
- https://pypi.org/pypi/rapydscript-ng/json — 0.8.7, 2026-10-08, BSD-2-Clause; https://github.com/kovidgoyal/rapydscript-ng/commits/master.atom — 2026-12-08
- https://pypi.org/pypi/javascripthon/json — 0.13, 2024-07-04, GPLv3+; https://raw.githubusercontent.com/azazel75/metapensiero.pj/master/README.rst — Python 3.5+ to ES6; https://github.com/azazel75/metapensiero.pj/commits/master.atom — 2024-07-04
- https://pypi.org/pypi/pyjs/json — 0.5.0, 2026-11-26, Python >= 3.14, description; https://raw.githubusercontent.com/pyjs/pyjs/main/LICENSE — BSD-3-Clause (2025, Lex Berezhny); https://github.com/pyjs/pyjs/commits/main.atom — 2026-12-19
- https://github.com/skulpt/skulpt — LICENSE (MIT-style), commit Atom feed 2026-12-10
- https://github.com/pyodide/pyodide — LICENSE (MPL-2.0), commit Atom feed 2026-12-18; https://pypi.org/pypi/pyodide/json — stub 0.0.2
- https://rubygems.org/api/v1/gems/opal.json and /versions/opal.json — 1.8.3, 2026-05-01, MIT; https://github.com/opal/opal/commits/master.atom — 2026-09-11
- https://rubygems.org/api/v1/gems/ruby2js.json and /versions/ruby2js.json — 5.1.2, 2024-05-11, MIT; https://github.com/rubys/ruby2js/commits/master.atom — 2026-04-30
- https://rubygems.org/api/v1/gems/rubyjs-vite.json — 2.0.2, 2024-10-16, MIT; https://raw.githubusercontent.com/filipvrba/ruby-js/main/README.md — archived notice; https://github.com/filipvrba/ruby-js/commits/main.atom — 2025-04-08

## 6. Unverified / could not confirm

- **js-to-ruby.vercel.app** — the page timed out (`connect ETIMEDOUT`); only the search-result description ("simplistic and naive compiler", Babel-based) is known, and no source repository was located. Treated as unverified.
- **PythonMonkey garbage collection and cross-language reference cycles** — neither the README nor docs.pythonmonkey.io describes ownership, rooting or cycle collection across the Python/SpiderMonkey boundary. Not confirmed.
- **PythonMonkey ECMAScript edition** — not stated by the project; only "latest SpiderMonkey from mozilla-central" is claimed. No Test262 or feature-matrix results were reviewed.
- **PyMiniRacer (mini-racer) GIL behaviour, BigInt/number mapping and user-configurable memory limits** — not documented in the README or architecture page fetched. The architecture page does not discuss asyncio or cancellation details either (the asyncio/cancelable details come from the README and PyPI page).
- **dukpy** — the exact moment and version when the engine switched from Duktape to QuickJS is not documented in the repository (no changelog file found); ECMAScript coverage of the vendored QuickJS v0.11.0 was not tested here; threading/GIL behaviour is undocumented.
- **STPyV8 V8 version** — not stated in the README; the inference that PyPI version 13.1.201.22 follows V8 numbering is an observation only.
- **mquickjs-ruby** — not found on RubyGems (API 404; search empty) despite the README's "From RubyGems" section; GitHub's licence API reports NOASSERTION while the gemspec says MIT; Ruby compatibility (gemspec says >= 2.7.0) was not tested.
- **iv8** — only the PyPI metadata and the Chinese README were reviewed; code quality, licence scope (PyPI says Proprietary; community and Pro editions are described) and behaviour were not assessed.
- **exejs** — the claims "Async-ready", "No temp files", "Timeout guard" are the project's own PyPI description and were not tested.
- **QuickJS wrapper coverage (quickjs-ng, quickjs-runtime, quickjs.rb, dukpy)** — the ECMAScript edition is inferred from upstream QuickJS/quickjs-ng claims, not from wrapper tests; wrapper-specific type conversion for objects/arrays/BigInt is undocumented or only partially documented.
- **Transcrypt repository** — the association with github.com/QQuick/Transcrypt was inferred from a matching commit date (2026-06-20) and was not cross-checked on transcrypt.org.
- **Old Pyjamas/pyjs project** — not verified in this session; the PyPI name `pyjs` 0.5.0 belongs to a new 2025–2026 project.
- **johnson gem** — only RubyGems search metadata (version 1.2.0, SpiderMonkey embedding) was seen; dates and status were not checked.
- **python-quickjs-ng** (PyPI 0.15.1.1, 2026-06-25) — shares its homepage with genotrance/quickjs-ng; whether it is an older distribution name or a distinct package was not confirmed.
- **RubyJS-Vite** — the documentation site fetch returned no body text; details come from the README and RubyGems metadata only.
- **Ruby2JS** — RubyGems latest is 5.1.2 (2024-05-11) while the repository has commits in April 2026; whether a newer release exists elsewhere was not investigated.
- **CVE-2024-28397** — the NVD page failed to render; the GitHub advisory GHSA-h95x-26f3-88hr was used instead, and distro patch status (for example SUSE's) was not verified.
- **PyPI HTML pages for stpyv8 and PyExecJS** — returned a "Client Challenge" page; metadata was taken from the PyPI JSON API instead.
- **MetaCall** — engine internals and Python/Node loader details were not verified beyond the repository README and PyPI metadata.
- **Secondary claims from search results** (therubyracer build failures on Apple Silicon, Thug's use of STPyV8, js2py's ES6 path being exercised in practice) were not independently reproduced.