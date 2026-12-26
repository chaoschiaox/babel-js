---
title: Lifetime strategy for a JavaScript compiler
type: analysis
summary: A decision guide for the memory side of a JavaScript compiler — what the standard leaves free, what it fixes, which strategy each target invites, what the measurements say about counting against tracing, and what verification can and cannot say about a collector.
tags: [javascript, converters, aot, csharp, cpp, wasm, engine]
sources: [raw/lifetime-management/javascript-lifetime-management.md, raw/lifetime-management/ecmascript-lifetime-semantics.md, raw/lifetime-management/aot-compilers-and-dotnet-bridges.md, raw/lifetime-management/reference-counting-and-ownership-inference.md, raw/lifetime-management/verified-memory-management.md, raw/formal-verification/verified-runtimes-and-gc.md]
updated: 2026-12-26
---

# Lifetime strategy for a JavaScript compiler

This page turns the [lifetime research](../sources/javascript-lifetime-management.md) into a guide for someone who compiles JavaScript, or a typed subset of it, to C#, C++, native code or WebAssembly. Facts are as of 2026-12-26 and come from the raw documents cited at the end. The recommendations are the research report's reasoning, not a source's statement, and are marked `[inference]`.

## First question: what can a program observe?

A compiler is free wherever the program cannot look. The standard draws that line more generously than most converter authors assume.

| Behaviour | Is it lifetime? | Can a program observe it? | Consequence for a compiler |
|---|---|---|---|
| Reclaiming unreachable objects | Yes | No. ECMA-262 guarantees no reclamation at all | Free choice: never free, count, or trace |
| `WeakRef`, `FinalizationRegistry` | Yes | Yes, and not deterministically | Refuse them, or accept that one run is no longer a reference for another |
| `WeakMap`, `WeakSet` | Entries only | No: a key cannot be observed without presenting it | A strong identity-keyed table behaves the same apart from memory use |
| `using` and `Symbol.dispose` | No: it releases resources, not memory | Yes, deterministically | Ordinary control flow with a fixed order |
| Per-iteration `let` bindings, capture by reference, the temporal dead zone | No: scope | Yes | Must stay explicit in any intermediate form |
| Detaching or transferring an `ArrayBuffer`, revoking a proxy | No: usability | Yes, synchronously | Checks at the operations that can invalidate |
| Running out of heap or stack | The residue | Yes, and differently in every engine | State which treatment the compiler's claim uses |

Two points follow `[inference]`.

- **Excluding `WeakRef` and `FinalizationRegistry` makes every memory strategy correct**, and it keeps differential testing valid: with finalizers or weak tables the source semantics is non-deterministic. The same conclusion was reached from the verification side in [Verified runtimes and garbage collection](../sources/verified-runtimes-and-gc.md), which says a converter's contract must either forbid weak references or leave their behaviour unproved.
- **"No lifetime in the language" does not mean "no scope semantics".** The loop rule is the sharpest case: a plain loop in the target language that shares one variable among closures gives a different result from JavaScript's `for (let …)`.

## Second question: what does the target offer?

| Target | Strategy the evidence points to | Why | What to watch |
|---|---|---|---|
| C# and .NET | The CLR collector | Jint, Jurassic and YantraJS all rely on it and none ships a second collector; one heap means cycles are the collector's problem | Emit no finalizers and nothing that depends on weak-reference timing |
| WebAssembly with GC | Host-managed structs and arrays | WebAssembly GC offers reachability and nothing else: no finalizers, no weak references | A runtime with its own heap in linear memory cannot scan the value stack and pays with a shadow stack or an equivalent |
| C++ or native code whose emitted functions carry no root information | Reference counts plus a pass that finds cycles from the counts | It is the only complete scheme surveyed that needs no stack maps, handle scopes or conservative scan | The cost of the whole-heap pass has no published comparison; cascading frees need an explicit work list |
| C++ or native code that can carry root information, or accept a conservative stack scan | A tracing collector | The projects that aim at full JavaScript semantics on native code all carry one, and verified tracing collectors exist | Each pays for roots differently: a root record per function (Static Hermes), a shadow stack (AssemblyScript), or a conservative scan with false roots (Porffor); every precise moving engine pairs its rooting discipline with a checker |
| Short-lived programs | Never free | AssemblyScript, tslang and Porffor each offer such a tier, and Javy skips teardown | Memory is unbounded by design |
| Generated code next to another runtime's heap | A handle table with proxies and explicit disposal | Every .NET bridge examined is built this way | Cycles that cross the two heaps are not collected `[inference]` |

The six routes from JavaScript to C++ or C#, and what each project does with memory, are in [JavaScript to C++ and C#: the conversion path](js-to-cpp-csharp-path.md).

## What the measurements say

- **Counting against tracing.** One controlled study, on Java benchmarks, measures trial deletion about 70% worse than its base algorithm and cycle tracing about 20% better, and finds 20% of allocated bytes to be cyclic garbage on average. The line of work that made counting competitive (deferred counting, RC Immix, LXR) depends on root maps, write barriers and a copying heap, so it does not transfer to a design chosen for needing none of them.
- **The direction of change.** AssemblyScript, Kotlin/Native, Static TypeScript and PrimJS each started on counting and moved to tracing. No project in the survey moved the other way.
- **Static elision.** In Lean 4's ablation the large gain comes from reuse of uniquely owned immutable values, which a language of shared mutable objects cannot assume; borrow inference alone is worth about 2%. Escape and ownership analyses remove a minority of allocations or count operations in the studies found.
- **`std::shared_ptr`** adds a control block, a second pointer per handle and atomic counts, all of which an intrusive count removes. Cycle leaks and recursive destruction remain under either representation.
- **What is missing.** No measurement on a JavaScript-like language compiled ahead of time was found, and none of the whole-heap subtraction pass against a root-based trace.

All figures are the cited papers' or projects' own reports.

## What verification can say

- **A verified collector proves that a collection preserves the root-reachable graph.** CertiGC and CakeML's collector are the reference points; see [Verified runtimes and garbage collection](../sources/verified-runtimes-and-gc.md). CertiGC's specification, by its authors' own statement, promises neither that the collector returns nor that all garbage is collected, and none of the collector papers read mentions weak references, ephemerons or finalizers.
- **A machine-checked proof is as good as its specification.** CertiGC's 2019 proof was checked and the collector still had bugs that a stronger specification exposed in 2026.
- **Exhaustion has two honest treatments.** CompCert assumes allocation never fails and leaves memory consumption out of observable behaviour. CakeML allows the target to stop with a resource-limit outcome after a prefix of the source's output, and needs a separate argument that this does not happen at once.
- **Checking every collection at run time** is a certifying computation: the collector is untrusted and a simpler checker is trusted. No published system uses it as its correctness argument. It covers only the collections that run, and a checker that is handed the collector's own roots shares its blind spot `[inference]`.
- **Counting has library-level proofs and no compiler-level ones.** No mechanized proof of a cycle collector or of a complete counting-insertion pass was found.

How these fit the wider picture of what a JavaScript converter could prove is in [Formal verification for a JavaScript-to-C++/C# converter](formal-verification-for-js-converters.md).

## What would change the answer

`[inference]`, from the report's closing section:

1. Admitting `WeakRef` or `FinalizationRegistry` makes the semantics non-deterministic.
2. Adding threads makes counts atomic, which Lean measured at a factor of about 1.5, and puts the design where CPython, Kotlin/Native and Nim's thread-safe collector ran into trouble.
3. A boundary to another runtime's heap brings cross-heap cycles, for which explicit disposal is the only remedy every bridge documents.
4. Targeting WebAssembly changes the economics, because WebAssembly GC supplies exactly the reachability-only collection an unobservable-lifetime language needs.

## Related pages

- [JavaScript lifetime management for compilers](../sources/javascript-lifetime-management.md) — the source page for the six raw documents
- [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [AOT compilers](../concepts/aot-compilers.md) · [JavaScript engines](../entities/javascript-engines.md)
- [The trusted computing base of a verified compiler](../concepts/compiler-trust-base.md) · [Choosing a JavaScript converter](choosing-a-js-converter.md)

## Sources

- [raw/lifetime-management/javascript-lifetime-management.md](../../raw/lifetime-management/javascript-lifetime-management.md) — sections "ECMA-262 sets a floor on what stays alive and no ceiling on what is kept", "Compilers borrow the host collector where one exists…", "Counting with a cycle collector is proven in production and loses the controlled measurements", "Verified collectors prove graph preservation…" and "The decision holds on semantics; the C++ runtime carries the open risk".
- [raw/lifetime-management/ecmascript-lifetime-semantics.md](../../raw/lifetime-management/ecmascript-lifetime-semantics.md) — §1, §2, §3, §4, §5.
- [raw/lifetime-management/aot-compilers-and-dotnet-bridges.md](../../raw/lifetime-management/aot-compilers-and-dotnet-bridges.md) — key questions 1, 2, 3 and 5.
- [raw/lifetime-management/reference-counting-and-ownership-inference.md](../../raw/lifetime-management/reference-counting-and-ownership-inference.md) — key questions 1 to 4.
- [raw/lifetime-management/verified-memory-management.md](../../raw/lifetime-management/verified-memory-management.md) — §1, §2, §4, §5.
- [raw/formal-verification/verified-runtimes-and-gc.md](../../raw/formal-verification/verified-runtimes-and-gc.md) — §2.1 verified collectors; §4.3 item 7 on weak references.

## Unverified

- Every recommendation on this page is `[inference]` from the research report; no compiler was built or measured to test it.
- The comparison of counting with tracing rests on Java virtual machines. Its transfer to compiled JavaScript-like code is unverified.
- That cycles crossing a JavaScript heap and the CLR heap leak is inferred; no vendor states it.
- The absence of mechanized proofs for cycle collectors and counting passes, and of a published per-collection validation scheme, rests on the searches that were run.
- The remaining items are listed on the [source page](../sources/javascript-lifetime-management.md).
