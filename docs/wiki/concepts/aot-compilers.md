---
title: AOT compilers
type: concept
summary: Ahead-of-time compilers turn JavaScript into native code, IL, bytecode or Wasm before it runs; they either accept a typed subset or ship a JavaScript runtime, and they give up eval and usually Proxy.
tags: [converters, aot, transpiler, wasm, csharp, cpp]
sources: [raw/converters/js-to-c-cpp.md, raw/converters/js-to-csharp.md, raw/converters/js-to-java.md, raw/converters/js-to-wasm.md, raw/converters/js-to-go-rust.md, raw/lifetime-management/javascript-lifetime-management.md, raw/lifetime-management/aot-compilers-and-dotnet-bridges.md]
updated: 2026-12-26
---

# AOT compilers

An ahead-of-time compiler takes JavaScript (or TypeScript) and produces something a target runtime can execute without a JavaScript parser: native code, LLVM IR, C, C++, .NET IL, JVM bytecode or WebAssembly. It is the approach that comes closest to "converting" JavaScript, and it is where most active converter work is happening.

## Two kinds

| | Typed-subset compilers | Full-language compilers with a runtime |
|---|---|---|
| Input | TypeScript or JavaScript whose types are statically known, or a documented feature list | Arbitrary JavaScript |
| What it emits | Native code, LLVM IR, C++ or Wasm | Native code, C, IL, JVM bytecode or Wasm **plus a runtime library** |
| Unsupported constructs | Rejected at build time, sometimes with a boxed "dynamic" fallback | Rare; `eval` is handled by an embedded interpreter or refused |
| Examples | scriptc, Perry, tslang (TypeScriptCompiler), TypeScript2Cxx, geatsc, ts2c, NectarJS/Nerd | Static Hermes, Porffor, oseo, JROC, Rhino's `jsc`, GaltaJS; Nashorn's bytecode compiler (runs on JVM + Nashorn runtime); JS² (standalone WasmGC, separate interpreter only for `eval`) |
| Output a person would maintain? | Only for the small source-to-source tools (ts2c, jspp, JS-CMP) | No: JROC ships `JavaScriptRuntime.dll`; GaltaJS emits Java that calls its own runtime; Static Hermes's C is compiler IR |

## What the active projects claim (as of 2026-12-20)

| Project | Target | Status | Notes |
|---|---|---|---|
| Static Hermes (`shermes`) | C → native or Wasm via clang/LLVM | Active; native compilation labelled experimental | Full ES2015+ language; embedded interpreter for `eval` |
| Porffor | JS → IR → C → native | Active, alpha | No runtime code generation; `Error.stack` has no frames; no documented Wasm target |
| scriptc (Vercel Labs) | TS/JS → typed IR → LLVM IR | Active, experimental | Ships a `coverage` command because the compilable fraction varies per program |
| Perry | TS/JS → LLVM → native | Active | Project claims a 97% pass rate on Node's test suite (unverified) |
| oseo | JS/TS → native code | Active, early | Compiles every function ahead of time using type annotations as guarded hints |
| tslang (TypeScriptCompiler) | TS → LLVM/MLIR | Active | TypeScript input with C/C++ interop |
| JROC (formerly js2il) | JS → .NET IL | Active | Reports 96.82% of a pinned test262 corpus; `eval` unsupported |
| YantraJS | JS → .NET IL | Active | Its README and `UNSUPPORTED.md` disagree on generators and `async`/`await` |
| Rhino `jsc` | JS → JVM `.class` files | Active | Part of Rhino 1.9.3 |
| GaltaJS | JS → Java source | Active, "prototyping library" | Claims zero failing test262 files in three modes (unverified) |
| JS² (js2wasm) | JS/TS → WasmGC | Active, research prototype | Reports 88.1% on Test262; standalone with no host imports |
| Jawsm | JS → Wasm GC | Dormant since 2025-04-06 | About 25% of Test262 per its README |

## What they give up

The same gaps appear across projects:

- **Dynamic code.** `eval`, `new Function` and `node:vm`.
- **Meta-programming.** `Proxy` and `Reflect` are missing in JS², a named gap in Perry, partial in Porffor.
- **Weak references, shared memory, `Temporal`, full `Intl`, sloppy mode** — each missing in at least one project.
- **Node.js and npm compatibility.** None of the typed-subset or Wasm AOT compilers has a Node library story; Porffor targets Node compatibility directly (28 of 50 core modules by its own count).
- **A JIT.** Wasm has none, so AOT compilers speculate with type feedback and emit guards; none is complete.

## When an AOT compiler is the right choice

- You need a **native binary** or a **Wasm module** and the input is typed or small.
- You need **deterministic execution** or a **hard sandbox boundary** (Javy, ComponentizeJS).
- You need **JavaScript compiled to a Java-callable or .NET-callable artefact** and accept that it ties the output to its own runtime.

When the input is arbitrary real-world JavaScript, the converter documents point to [embedding an engine](embedded-engines.md) instead.

## Update (2026-12-26): what these compilers do about memory

The lifetime series read the memory management of several projects on this page from their sources, as of 2026-12-26.

| Project | Memory management, as read | Limit the project documents |
|---|---|---|
| Static Hermes | The Hades collector with precise roots; each natively compiled function links an `SHLocals` record into the runtime's root list | The runtime's C++ must follow a rooting discipline |
| Porffor (alpha-28) | Its own non-moving generational collector in the emitted C runtime, with a conservative stack scan; a bump allocator as an option | False roots need mitigation |
| tslang | Four modes: the Boehm collector (default), reference counting, no freeing, and inferred ownership (in development) | The counting mode "does not collect reference cycles" |
| scriptc | Reference counting plus a cycle collector; arenas where it can prove that a group is released together | In compiled code a `WeakRef` never clears and a `FinalizationRegistry` never calls back |
| ts2c | `malloc` and `free` placed by static escape analysis | Values it cannot bound are kept on a program-wide list |

Compilers that target WebAssembly GC (JS², Wasmnizer-ts) leave reclamation to the host, which offers reachability and nothing else: no finalizers and no weak references. Among the projects the series surveyed, every one that changed strategy moved from reference counting to tracing, and none moved the other way.

This narrows the Static Hermes item under "Unverified": its collector has now been read, and its string internals and flag set have not. See [JavaScript lifetime management for compilers](../sources/javascript-lifetime-management.md) and [Lifetime strategy for a JavaScript compiler](../analyses/lifetime-strategy-for-a-js-compiler.md).

## Related pages

- [Lifetime strategy for a JavaScript compiler](../analyses/lifetime-strategy-for-a-js-compiler.md) — which memory strategy each compile target invites.
- [Why JavaScript-to-X is hard](why-js-to-x-is-hard.md) — the semantic list these projects confront.
- [Embedded engines](embedded-engines.md) · [Test262 and conformance claims](test262-and-conformance-claims.md)
- [Converter landscape](../analyses/converter-landscape.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)
- Source pages: [C/C++](../sources/js-to-c-cpp.md) · [C#](../sources/js-to-csharp.md) · [Java](../sources/js-to-java.md) · [WebAssembly](../sources/js-to-wasm.md)
- [Formal assurance levels](formal-assurance-levels.md) · [Mechanised semantics](mechanised-semantics.md) · [Verified program transformations](verified-transformations.md) — what these compilers do not claim.

## Sources

- [raw/converters/js-to-c-cpp.md §1, §3, §4](../../raw/converters/js-to-c-cpp.md) — Static Hermes, Porffor, scriptc, Perry, oseo, tslang, ts2c and the rest.
- [raw/converters/js-to-csharp.md §1, §3.6, §4](../../raw/converters/js-to-csharp.md) — JROC, YantraJS, Jurassic, IronJS.
- [raw/converters/js-to-java.md §1, §3, §4.1](../../raw/converters/js-to-java.md) — GaltaJS, Rhino `jsc`, Nashorn bytecode.
- [raw/converters/js-to-wasm.md §1, §3, §6](../../raw/converters/js-to-wasm.md) — JS², Jawsm, Static Hermes, Porffor, Wasmnizer-ts.
- [raw/converters/js-to-go-rust.md §1](../../raw/converters/js-to-go-rust.md) — Godzilla and ts2go as the near-absence of the approach in Go.
- [raw/lifetime-management/aot-compilers-and-dotnet-bridges.md](../../raw/lifetime-management/aot-compilers-and-dotnet-bridges.md) — key questions 1, 2 and 5; and [raw/lifetime-management/javascript-lifetime-management.md](../../raw/lifetime-management/javascript-lifetime-management.md) — section "Without a host collector, four strategies coexist" (the 2026-12-26 update).

## Unverified

- Every conformance and performance figure is a project claim.
- Static Hermes's string internals and its full flag set were not verified. Its collector was read for the 2026-12-26 update, from headers and internal documents only.
- Porffor's per-feature Test262 percentages were not transcribed; its overall pass rate is not published.
- YantraJS's generator and `async` support is contradicted by its own documents.
