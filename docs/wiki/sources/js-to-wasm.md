---
title: JavaScript to WebAssembly
type: source
summary: 17 implementations; in production "JavaScript to Wasm" means packaging a real engine inside Wasm, while direct AOT compilation is a research frontier.
tags: [converters, wasm, engine, aot]
sources: [raw/converters/js-to-wasm.md]
updated: 2026-12-20
---

# JavaScript to WebAssembly

Covers implementations that take JavaScript (or a JavaScript/TypeScript-like language) to WebAssembly or run JavaScript on a Wasm runtime, plus the Wasm specifications and runtimes that matter to a converter. The raw document has eight sections.

## What was found

17 implementations in three approaches:

1. **Ship a real engine inside Wasm** (8 entries; the dominant production approach): Javy (QuickJS via `rquickjs`; used for Shopify Functions), ComponentizeJS + StarlingMonkey (SpiderMonkey compiled to Wasm, Wizer snapshot, WASI 0.2 component), quickjs-emscripten, wasm-jseval, wasmedge-quickjs, Extism's JS PDK, QuickJS-ng (Wasm builds), and Boa (Wasm playground/target).
2. **AOT-compile JavaScript/TypeScript to Wasm or C** (6 entries): JS² / js2wasm (Loopdive; WasmGC; standalone with no host imports), Jawsm, Static Hermes (via C and Emscripten, with an embedded interpreter for `eval`), Speedy.js, Perry, plus Porffor (JS → IR → C; included in the raw survey for comparison though it has no documented Wasm target).
3. **TypeScript-like languages that are not JavaScript** (3 entries): AssemblyScript, Wasmnizer-ts, Walt. They require static types and have different semantics.

Supporting tools and runtimes: Wizer, jco, Emscripten; Wasmtime, Wasmer, WasmEdge, WAMR, wasm3, wazero, Chicory, Extism.

## The state of the art

- **For arbitrary real-world JavaScript, the only production-grade route is engine-on-Wasm.** You get a real engine's coverage (QuickJS claims ES2025; SpiderMonkey is a browser engine) at the cost of an interpreter (Wasm has no JIT), a multi-hundred-KB to multi-MB payload, and deliberately small host APIs.
- **For small, engine-free Wasm from real JavaScript, nothing is production-ready.** The best conformance figure found is JS²'s 42,488 / 48,232 = 88.1% on Test262's standard + Annex B tests, and it calls itself "an early-stage research prototype".
- **When it is useful**: isolating untrusted JavaScript, running JavaScript on non-JS or WASI hosts, deterministic execution, and memory density or cold start on servers. It is not mainly a speed play.

## Wasm specifications that matter

| Specification | Status as fetched (2026-12-20) |
|---|---|
| Wasm Core 1.0 | W3C Recommendation, 5 December 2019 — the only W3C "Standard" |
| Wasm Core 2.0 | W3C Candidate Recommendation Draft, 16 June 2025 |
| Wasm Core 3.0 (living spec) | "Release 3.0 (2026-12-11)"; W3C TR index lists `wasm-core-2` as Candidate Standard, 11 December 2026 |
| Features in 3.0 | Tail call, extended constant expressions, typed function references, **garbage collection**, multiple memories, relaxed SIMD, custom annotation syntax, branch hinting, **exception handling**, **JS String Builtins**, Memory64 |
| Not finished | Stack switching (Phase 3), JS Promise Integration (Phase 5), Component Model (Phase 1 on the tracker, though WASI previews ship on it) |
| WASI | 0.1 (witx, POSIX-influenced), 0.2 (WIT, Component Model), 0.3 ("async is now native to WebAssembly Components"; v0.3.3 on 8 December 2026) |

## What no implementation does well

- **Real JavaScript needs an engine, and engines in Wasm cannot JIT.**
- **Conformance stops at Test262**, which does not cover Web APIs, Node.js behaviour or npm packages. Gaps cluster in dynamic code, `Proxy`/`Reflect`, weak references, shared memory, `Temporal`/`Intl`, regex, sloppy mode and async.
- **The host boundary is where most projects spend their design effort**; strings (UTF-16 against UTF-8 bytes) are the recurring pain point.
- **Garbage collection has three answers**: Wasm GC, the engine's own GC inside Wasm, or a runtime GC over linear memory.
- **Size and startup**: Javy static "at least 869 KB" vs 1–16 KB dynamic; ComponentizeJS "around 8MB" per component.

## Related pages

- [Converter landscape](../analyses/converter-landscape.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)
- [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [AOT compilers](../concepts/aot-compilers.md) · [Embedded engines](../concepts/embedded-engines.md)
- [JavaScript engines](../entities/javascript-engines.md) · [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md)
- [JavaScript to C and C++](js-to-c-cpp.md) — Static Hermes and Porffor also appear there.
- [WebAssembly and machine code in formal verification](wasm-and-machine-code.md) · [Formal verification for a JavaScript-to-C++/C# converter](../analyses/formal-verification-for-js-converters.md)

## Sources

- [raw/converters/js-to-wasm.md](../../raw/converters/js-to-wasm.md) — §1 summary, §2 landscape table, §3 detail, §4 Wasm specifications, §5 runtimes, §6 gaps, §8 unverified.

## Unverified

- **Porffor's WebAssembly output**: the docs do not document a Wasm target and list WebAssembly among missing Web APIs; a search snippet says it "targets only C", but that post was not fetched.
- **JS² repository naming**: the website says `loopdive/js2wasm`, the org page lists `loopdive/js2`; the npm package and numbers are from `loopdive/js2`.
- **StarlingMonkey's production-use claim** (Fastly, Fermyon) is the README's own statement.
- **Wasm 3.0 W3C status**: whether 3.0 is a formal Recommendation was not confirmed; the TR index lists only 1.0 as "Standard".
- **Third-party Test262 pass rates** (test262.fyi) could not be read because the page's data did not render.
- **Static Hermes** release dates and versions were not fetched.
- **Perry's WASI support** is undocumented; sources disagree.
