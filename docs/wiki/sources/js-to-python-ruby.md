---
title: JavaScript to Python and Ruby
type: source
summary: 18 Python and 9 Ruby entries; embedding V8, SpiderMonkey or QuickJS dominates, Js2Py is the only serious JS-to-Python translator, and no JS-to-Ruby transpiler exists.
tags: [converters, engine, transpiler]
sources: [raw/converters/js-to-python-ruby.md]
updated: 2026-12-20
---

# JavaScript to Python and Ruby

Covers implementations that translate JavaScript to Python or Ruby source, run JavaScript inside a Python or Ruby process, interpret it in the host language, or bridge to Node.js. The raw document has six sections.

## What was found

| Area | Entries | Breakdown |
|---|---|---|
| Python | 18 | Js2Py (translator and pure-Python interpreter); PythonMonkey (SpiderMonkey); 5 V8 embedders (mini-racer, legacy py-mini-racer, STPyV8, v8-cffi, PyV8); iv8 (V8 plus browser APIs); 4 QuickJS embedders (dukpy, quickjs, quickjs-ng, quickjs-runtime); pyduktape; 3 runtime abstractions (PyExecJS, PyExecJS2, exejs); JSPyBridge (Node.js process); MetaCall |
| Ruby | 9 | mini_racer (V8); quickjs.rb; mquickjs-ruby; therubyracer; therubyrhino; duktape.rb; libv8-node; mini_racer_rs; ExecJS |
| JS → Ruby transpilers | 0 real tools | A lookup website, an unreachable toy page and a regex-only gem; no JS → Ruby transpiler gem exists on RubyGems |
| Reverse direction | 10 | Transcrypt, Brython, RapydScript-NG, JavaScripthon, pyjs, Skulpt, Pyodide; Opal, Ruby2JS, RubyJS-Vite |

## The state of the art

- **Embedding a real engine dominates completely.** Python's live options are mini-racer (V8 14.4 in 0.14.1), PythonMonkey (SpiderMonkey), QuickJS wrappers and JSPyBridge. Ruby's default is mini_racer, usually driven through ExecJS. STPyV8 was archived on 2026-06-18.
- **Js2Py is the only semantically serious JavaScript → Python translator**: pure Python, ECMAScript 5.1, last release 0.74 on 2022-11-06, unmaintained, and affected by CVE-2024-28397 (`disable_pyimport()` sandbox escape) with no patched version listed.
- **What does not exist** is a converter that turns real-world JavaScript into idiomatic, dependency-free Python or Ruby source.
- **Embedded engines give you ECMAScript, not a browser or Node.js**: no DOM, `fetch`, `fs` or npm unless you bridge to a real Node.js process.

## Common failure modes of the embedded engines

- **Lossy value marshalling.** JSON-only bridges lose live objects and functions; richer bridges still do not preserve prototype chains, symbols, property descriptors or object identity.
- **`undefined` vs `null` vs `None`/`nil`** is handled differently everywhere.
- **Numbers.** JavaScript has one double type; Python and Ruby separate integers and floats. `NaN`, `±Infinity`, `-0`, integers beyond 2^53 and 32-bit bitwise semantics are not documented as handled by any wrapper.
- **Garbage collection across the boundary** is undocumented; a JS object referencing a Python object referencing that JS object is "the classic leak hazard".
- **Async and event loops.** The JavaScript job queue does not run by itself; each binding requires a different host loop or drains jobs explicitly.
- **Threading and the GIL/GVL** differ sharply between bindings.
- **Sandboxing.** No binding reviewed is a security boundary.

## Related pages

- [Converter landscape](../analyses/converter-landscape.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)
- [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [Embedded engines](../concepts/embedded-engines.md)
- [JavaScript engines](../entities/javascript-engines.md) · [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md)

## Sources

- [raw/converters/js-to-python-ruby.md](../../raw/converters/js-to-python-ruby.md) — §1 summary, §2 landscape tables, §3 detail, §4 gaps, §6 unverified.

## Unverified

- **CVE-2024-28397**: the NVD page failed to render; the GitHub advisory GHSA-h95x-26f3-88hr was used instead.
- **PythonMonkey**: garbage collection across the boundary and its ECMAScript edition are not documented.
- **PyMiniRacer**: GIL behaviour, BigInt and number mapping, and memory limits are undocumented.
- **dukpy**: when it switched from Duktape to QuickJS, and the coverage of its vendored QuickJS, are undocumented.
- **mquickjs-ruby** is not found on RubyGems despite its README; its licence is reported inconsistently.
- **QuickJS wrappers' ECMAScript edition** is inferred from upstream claims, not from wrapper tests.
- **iv8** was reviewed only from PyPI metadata and a Chinese README.
