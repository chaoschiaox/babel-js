---
title: JavaScript to PHP and Lua
type: source
summary: 14 PHP and 9 Lua transpiler entries plus 6 Lua embeddings; every transpiler is ES5-era, a subset, abandoned or brand new, and embedding a real engine is the only way to run modern JavaScript in PHP.
tags: [converters, engine, transpiler]
sources: [raw/converters/js-to-php-lua.md]
updated: 2026-12-20
---

# JavaScript to PHP and Lua

Covers implementations that take JavaScript into PHP or Lua, by translation or by running it. The reverse directions (PHP in the browser, Lua in JavaScript) are listed because they are healthier and often confused with the forward direction. The raw document has six sections.

## What was found

| Area | Entries | Breakdown |
|---|---|---|
| PHP, forward | 14 | 4 transpilers (endel/js2php, jakubkulhan/js2php, phact-org/js2php, Utsav-Ladani/js-to-php-transpiler); 8 embedded native engines (phpv8/v8js, PECL `v8`, PECL `spidermonkey`, four QuickJS-based projects, veewee/ext-wasm); 2 pure-PHP interpreters (inline0/phasis, hiltonjanfield/js4php5); plus the parser mck89/peast and the wrapper standa/php-v8js |
| Lua, forward | 9 transpilers + 6 embeddings | castl, Roblox/js-to-lua (Luau), wizzard0/js2lua, the Colony line, Etiene/js2lua, babel-lua, jspicl (PICO-8), Grovvik/js2lua; Lua-QuickJS, polyplug-loader-js, lua-v7, luaduk, lv8, luv8 |
| Lua, pure-Lua interpreters | 0 found | A negative search result, not proof none exists |
| Reverse direction | 12 | PHP (6): Uniter (`uniter/phptojs`), niklasvh/php.js, glayzzle/php-transpiler, locutusjs/locutus, WordPress Playground php-wasm, PeachPie; Lua (6): fengari, wasmoon, mherkender/lua.js, basicer/lua2js, teoxoy/lua-in-js, spaceflint7/loulabelle |

## The state of the art

- **No production-grade, general-purpose JavaScript → PHP or JavaScript → Lua source-to-source converter exists.** Every transpiler found is ES5-era, a subset, abandoned, academic, or first published in the last twelve months.
- **PHP**: the only long-lived, widely used option is `v8js` (V8 via a PECL extension). A cluster of 2025–2026 QuickJS bindings is emerging. The most complete transpiler, `endel/js2php`, says in its own README: "This is an experiment. Please do not use it." The only modern pure-PHP alternative, `phasis`, claims ES2024+ and 100% of a pinned test262 revision, has 2 GitHub stars, and states it is about 100× slower than V8 on dispatch-bound code.
- **Lua**: the most complete transpiler is CASTL (ES5 directly, ES6 only via a Babel pre-pass, Lua 5.2 or LuaJIT 2, no release since 2017). The most modern pipeline, Roblox/js-to-lua, emits Luau rather than Lua and was archived in October 2026. Embedding QuickJS in a C module (`Skydimo-Team/Lua-QuickJS`, 7 commits) is the only current route to real JavaScript inside Lua.
- **The reverse direction is healthier**: Fengari (2.0k stars) and wasmoon (721 stars in the raw landscape table; the raw narrative loosely calls both "thousands of stars") provide mature Lua-in-JavaScript options.

## Where JavaScript semantics collide with PHP and Lua

The raw document's §4.2 works through each of these with the projects that document the limitation:

- **Numbers**: one JavaScript double against PHP's separate int and float, and Lua 5.3+'s integer/float split; 32-bit bitwise coercion needs explicit emulation.
- **Strings**: UTF-16 code units against byte strings in both hosts; no transpiler found documents UTF-16 emulation.
- **Objects and prototypes**: no PHP prototypes; Lua metatables can model them but per-property attributes need side tables.
- **Arrays**: PHP arrays copy on assignment; Lua tables cannot distinguish an array from a dictionary and are 1-based.
- **Closures**: PHP anonymous functions capture by value unless `use (&$x)` is used.
- **Exceptions**: PHP exceptions must be `Throwable`; Lua has no try/catch, only `pcall`/`xpcall`.
- **`eval` and `Function`** need a parser at runtime, which only the engines have.
- **Regular expressions** are not Lua patterns; PCRE is close to JavaScript but not identical.
- **Async and generators**: PHP has no event loop (Fibers could help); Lua coroutines fit but no transpiler implements them.
- **Garbage collection and object identity**: PHP arrays are values; weak references cannot be emulated faithfully on hosts without weak tables.

## Related pages

- [Converter landscape](../analyses/converter-landscape.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)
- [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [Embedded engines](../concepts/embedded-engines.md)
- [JavaScript engines](../entities/javascript-engines.md) · [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md)

## Sources

- [raw/converters/js-to-php-lua.md](../../raw/converters/js-to-php-lua.md) — §1 summary, §2 landscape tables, §3 detail, §4 gaps, §6 unverified.

## Unverified

- **Phasis's 100% figure** (53,616 / 53,616) is the project's own, on a pinned revision with a manually triggered run; feature families can be configured to be skipped.
- **wizzard0/js2lua's 3,659 / 11,725** is self-reported.
- **Continuum** (a JavaScript → Lua compiler) could not be tied to a repository and is excluded.
- **No pure-Lua JavaScript interpreter was found**; this is a negative search result.
- **Per-binding QuickJS versions**: the bindings pin older engine releases and do not publish per-feature lists. The "ES2020+" wording in the Lua-QuickJS README describes the 2025-09-13 QuickJS release it embeds, not current upstream (ES2025 per bellard.org/quickjs).
- **GitHub API** calls returned HTTP 403 after the first; npmjs.com package pages returned 403.
