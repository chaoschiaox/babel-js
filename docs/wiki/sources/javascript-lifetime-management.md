---
title: "JavaScript lifetime management for compilers"
type: source
summary: Six documents of 25–26 December 2026 — ECMA-262 guarantees no reclamation and makes collection visible only through WeakRef and FinalizationRegistry; the browser engines and Hermes trace while QuickJS counts; every JavaScript system on .NET that was examined uses the CLR collector; native compilers split four ways; counting with a cycle pass runs in production and loses the one controlled measurement found; verified collectors prove graph preservation, and verified compilers assume infinite memory or allow a resource-limit outcome.
tags: [javascript, spec, engine, aot, converters, csharp, cpp, wasm]
sources: [raw/lifetime-management/javascript-lifetime-management.md, raw/lifetime-management/ecmascript-lifetime-semantics.md, raw/lifetime-management/engine-memory-management.md, raw/lifetime-management/aot-compilers-and-dotnet-bridges.md, raw/lifetime-management/reference-counting-and-ownership-inference.md, raw/lifetime-management/verified-memory-management.md]
updated: 2026-12-26
---

# JavaScript lifetime management for compilers

A research series on how long JavaScript objects live: what the standard requires, what engines do, what ahead-of-time compilers and .NET bridges do, how reference counting compares with tracing, and what verified collectors prove. It was written to ground the lifetime part of the `babel-js` compiler design ([Phase 7 design, Part V](../../verification-plan/07-hub-ir-zero-sidecar-lens.md)).

**Snapshot date: 26 December 2026.** This series is six days newer than the rest of the corpus (20 December 2026). Version numbers, pull-request states and release dates below are as of 2026-12-26.

| Raw document | What it covers |
|---|---|
| [javascript-lifetime-management.md](../../raw/lifetime-management/javascript-lifetime-management.md) | The synthesis report, titled "JavaScript never promises to free anything": five evidence sections, a section on what the evidence means for a compiler design, and a conclusion |
| [ecmascript-lifetime-semantics.md](../../raw/lifetime-management/ecmascript-lifetime-semantics.md) | Notes on ECMA-262 and TC39: liveness, `WeakRef`, `FinalizationRegistry`, `WeakMap`, explicit resource management, scopes and closures, detach and transfer |
| [engine-memory-management.md](../../raw/lifetime-management/engine-memory-management.md) | Notes on V8, JavaScriptCore, SpiderMonkey, Hermes, QuickJS and XS: collectors, closure retention, handle APIs, limits and failure behaviour |
| [aot-compilers-and-dotnet-bridges.md](../../raw/lifetime-management/aot-compilers-and-dotnet-bridges.md) | Notes on ahead-of-time compilers, WebAssembly GC, and bridges between a JavaScript heap and the CLR |
| [reference-counting-and-ownership-inference.md](../../raw/lifetime-management/reference-counting-and-ownership-inference.md) | Notes on cycle collection, counting optimizations, counting with backup tracing, and static ownership, escape and region analyses |
| [verified-memory-management.md](../../raw/lifetime-management/verified-memory-management.md) | Notes on verified collectors, memory in verified-compiler theorems, formal treatments of weak references, run-time checks of collections, and proofs about counting |

The five notes files end each section with a "Gaps" list. The report was written from the notes and adds statements about the `babel-js` repository, which it marks "repository".

## Headline findings

- **The standard requires no reclamation.** ECMA-262 §9.9.1 says the specification "does not make any guarantees that any object or symbol will be garbage collected". Its one lifetime rule, §9.9.2, is a lower bound on what must stay alive, and a note to the clause calls liveness undecidable and says engines approximate it by reachability.
- **Collection is visible through two features only.** `WeakRef.prototype.deref` and `FinalizationRegistry` callbacks are the window, and every step through it is optional: an implementation may never clear a weak reference and may omit any cleanup callback. `WeakMap` and `WeakSet` are different: the current text only forbids observing a key without presenting it, so a strong identity-keyed table behaves the same apart from memory use.
- **The rule is still moving.** Pull request tc39/ecma262 #3974, opened 2026-09-13 and open on 2026-12-26, would change which objects the kept-alive list tracks. Engines already differ inside the current text and all conform.
- **`using` is deterministic and is not collection.** Explicit Resource Management reached Stage 4 on 2026-05-19, was merged into the draft on 2026-06-24, is absent from ECMAScript 2026 and is listed for the 2027 edition. Disposal runs in reverse order on every exit from the owning scope and never frees memory.
- **Scope behaviour is fixed even though lifetime is not.** Closures capture bindings, and `for (let …)` copies its bindings once before the first test and again after each body, before the increment. Where a closure captures the loop variable the copy is observable.
- **The large engines all trace.** V8, JavaScriptCore and SpiderMonkey run generational, incremental, partly concurrent tracing collectors, and Hermes a generational one; of the small engines, QuickJS counts references and adds a whole-heap cycle pass, and XS uses mark-sweep. They differ in whether objects move, how native-stack roots are found, and how much a closure retains (one environment per scope in the three browser engines, one cell per captured variable in QuickJS and XS).
- **No failure behaviour is portable.** Stack overflow is a `RangeError` in V8, JavaScriptCore, Hermes and QuickJS-ng, an `InternalError` in SpiderMonkey and Bellard's QuickJS, and an abort in XS. Heap exhaustion ends execution in V8, Hermes and XS and raises a catchable error in QuickJS.
- **On .NET nobody ships a second collector.** Jint, Jurassic and YantraJS leave script objects to the CLR collector; the only lifetime code they write is for weak semantics.
- **Without a host collector, four strategies coexist**: an own tracing collector with a root discipline, reference counting with or without cycle handling, never freeing, and compile-time ownership inference with a fallback. Every project in the survey that changed strategy moved from counting to tracing (AssemblyScript, Kotlin/Native, Static TypeScript, PrimJS); none moved the other way.
- **Bridges between two heaps do not collect cycles that cross them.** Blazor, `[JSImport]`/`[JSExport]`, ClearScript and node-api-dotnet all use a handle table with proxies. That such a cycle leaks until someone disposes is the report's inference; no vendor states it.
- **The one controlled comparison favours a backup trace.** Frampton's thesis, on 17 Java benchmarks, reports cycle tracing about 20% better than its base algorithm and trial deletion about 70% worse, with 43% of allocated bytes statically acyclic and 20% cyclic garbage on average. No comparable measurement was found for a JavaScript-like language compiled ahead of time.
- **Static elision pays where data is immutable.** Lean 4's own ablation gives a geometric-mean run time of 1.24 for the full system, 1.27 without borrow inference, 1.74 without reuse and 1.89 with atomic counts; the report reads that as about 2% for borrow inference, about 40% for reuse and a factor of about 1.5 for atomic counts. A PACT 2018 study puts reference counting at 32% of run time in optimized Swift programs. Escape and ownership analyses remove a minority of the work where aliasing is free.
- **Verified collectors prove one thing.** CertiGC, CakeML's collector and others prove that a collection preserves the root-reachable graph, in one of three equivalent shapes. CertiGC's authors state that their specification does not promise termination or that garbage is collected. Its 2019 proof was machine-checked and the collector still had bugs, because the specification was too weak.
- **Verified compilers keep memory out of the theorem.** CompCert assumes that allocation never fails. CakeML lets the target stop with a resource-limit outcome after a prefix of the source's output, and its authors concede that this alone would admit a compiler whose output always runs out of memory at once.
- **No published system justifies its collector by a check at every collection.** The nearest precedents are diagnostic heap verifiers (V8, HotSpot, .NET, MMTk, Go) and Hawblitzel and Petrank, who ran their collector specification as run-time assertions and report that it led them to five specification bugs.
- **No mechanized proof of a cycle collector was found**, and no complete one of a counting-insertion pass. The notes call this absence of evidence.

## The landscape, condensed

### Engines

| Engine | Collector | Objects move | Native-stack roots | Closure capture |
|---|---|---|---|---|
| V8 | Parallel scavenger; incremental, concurrent mark-sweep with selective compaction | Yes | Precise handles; conservative scanning off in the default build | One `Context` per scope |
| JavaScriptCore | Riptide: concurrent, generational through sticky mark bits | No | Conservative scan | One `JSLexicalEnvironment` per scope |
| SpiderMonkey | Incremental, generational, parallel; compaction rare | Yes | Exact rooting, enforced by static analysis | Environment objects per scope; stack slots where possible |
| Hermes, Static Hermes | Hades: generational, old generation concurrent on 64-bit | Young generation; old generation compacted one segment at a time | Precise (`Locals`, `SHLocals`) | Heap environments addressed by depth and slot |
| QuickJS | Reference counting plus a whole-heap cycle pass | No | None needed | One `JSVarRef` per captured variable |
| XS | Mark-sweep over fixed slots and compacted chunks | Chunks only | `xsVars`, `xsRemember` | Per variable |

### Native compilers without a host collector

| Project | Strategy | Cost or limit the project documents |
|---|---|---|
| AssemblyScript 0.28 | Incremental mark-sweep with a shadow stack; a `minimal` and a `stub` runtime | Replaced reference counting in 2021; the author records that the shadow stack inhibits optimization of locals |
| Porffor alpha-28 | Own non-moving generational collector; conservative stack scan | False roots need mitigation |
| Static Hermes | Hades with precise roots; each native function links an `SHLocals` record | Typed mode is documented as "not ready for use" |
| tslang | Boehm collector by default; counting, none, or inferred ownership as options | Its counting mode "does not collect reference cycles" |
| scriptc | Counting plus a cycle collector; arenas where proved | `WeakRef` never clears, by its own documentation |
| ts2c | `malloc` and `free` placed by escape analysis | Values it cannot bound go to a program-wide list |
| jsxx, TypeScript2Cxx | `std::shared_ptr` | jsxx's author: cyclic structures "will never get freed" |
| Static TypeScript | Precise, non-compacting mark-sweep | Its paper reports the earlier counting runtime 64% to 165% slower |
| PrimJS | Tracing collector replacing QuickJS counting | All QuickJS code had to adopt handle scopes |

### Production reference-counting systems

| System | Cycle handling | When cyclic garbage is reclaimed |
|---|---|---|
| CPython (default build) | Subtract internal references over tracked containers, by generation | At generation thresholds |
| PHP | Trial deletion from a root buffer | When 10,000 candidate roots accumulate; the threshold adapts |
| QuickJS | Whole-heap decrement, scan, free | When allocated bytes cross a threshold that starts at 256 KiB |
| Nim ORC | Trial deletion from registered roots; `.acyclic` prunes it | Without a stop-the-world phase, by the authors' account |
| Swift, Objective-C ARC; Rust `Rc` | None; weak references | Never: cycles leak |

Project figures in these tables and in the raw documents (PHP's 7% slowdown, tslang's memory numbers, Lobster's 95%, Nim's benchmark, LXR's comparison with G1 and Shenandoah) are the projects' or papers' own reports. Nothing was built or measured for this research.

## What it means for a JavaScript compiler

The report's last section weighs a four-part design decision against the evidence. It is the report's own reasoning, so everything here is `[inference]`.

| Part of the decision | Verdict | Condition or counter-evidence |
|---|---|---|
| Lifetime is unobservable (no weak references, no finalizers) | Supported | Resource exhaustion stays observable and differs by target and by engine |
| No lifetime syntax in the intermediate form | Supported with a condition | Per-iteration bindings, capture by reference and disposal order are semantics and must stay explicit |
| The CLR collector for a C# target | Supported | Nothing found against it; cross-heap rules return only if generated code holds objects of another runtime |
| Counting plus a cycle collector for C++ and native code | Contested | Needs no root information in emitted code; loses the controlled measurement; every project that changed strategy left counting; no mechanized proof |
| Elision of counting only where a checker validates it | Right shape, modest payoff | Small measured gain outside immutable languages; the checker must rule out interfering writes; no shipped compiler has a proven one |

- The report restates the native question: what decides the design is whether emitted code carries root information. Without it, complete reclamation means counts plus a pass that works from the counts. With it, a tracing collector is the smaller implementation and the one with mechanized precedents.
- It reads the whole-heap pass of CPython and QuickJS as a backup trace in structure that needs no root maps, and says no measurement compares that pass with a root-based trace.
- It lists four changes that would reopen the decision: admitting `WeakRef` or `FinalizationRegistry`, adding threads, adding a boundary to another runtime's heap, and targeting WebAssembly.
- The owner of `babel-js` has since decided the native part: counting as the baseline, and the choice between a cycle pass and a tracing collector deferred to the design of the C++ leg (decision Q16 in the Phase 7 design document).

## Related pages

- [Verified runtimes, garbage collectors and allocators, 2024–2026](verified-runtimes-and-gc.md) · [Formal methods in JavaScript engines and JIT compilers, 2024–2026](javascript-engines-and-jit-verification.md) · [ECMAScript specification (ECMA-262)](ecmascript-spec.md)
- [JavaScript to C and C++](js-to-c-cpp.md) · [JavaScript to C#](js-to-csharp.md) · [JavaScript to WebAssembly](js-to-wasm.md)
- [Lifetime strategy for a JavaScript compiler](../analyses/lifetime-strategy-for-a-js-compiler.md) · [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [AOT compilers](../concepts/aot-compilers.md) · [JavaScript engines](../entities/javascript-engines.md)

## Sources

- [raw/lifetime-management/javascript-lifetime-management.md](../../raw/lifetime-management/javascript-lifetime-management.md) — the five evidence sections ("ECMA-262 sets a floor…", "Production engines all trace…", "Compilers borrow the host collector…", "Counting with a cycle collector…", "Verified collectors prove graph preservation…"), the section "The decision holds on semantics; the C++ runtime carries the open risk", and the conclusion.
- [raw/lifetime-management/ecmascript-lifetime-semantics.md](../../raw/lifetime-management/ecmascript-lifetime-semantics.md) — §1 reclamation, §2 weak references and finalization, §3 explicit resource management, §4 scopes and closures, §5 detach and transfer, §6 other points, §7 TC39 design notes.
- [raw/lifetime-management/engine-memory-management.md](../../raw/lifetime-management/engine-memory-management.md) — §1 collector designs, §2 QuickJS counting, §3 closure retention, §4 embedder APIs, §5 weak references and `using`, §6 limits and failure behaviour, §7 cross-heap cycles.
- [raw/lifetime-management/aot-compilers-and-dotnet-bridges.md](../../raw/lifetime-management/aot-compilers-and-dotnet-bridges.md) — key questions 1 to 5: strategies per project, WebAssembly GC, .NET interop, JavaScript-to-C/C++ compilers, stated lessons.
- [raw/lifetime-management/reference-counting-and-ownership-inference.md](../../raw/lifetime-management/reference-counting-and-ownership-inference.md) — key questions 1 to 6: cycle collection, counting optimizations, backup tracing, static approaches, validation and proofs, JavaScript-like languages compiled to native code.
- [raw/lifetime-management/verified-memory-management.md](../../raw/lifetime-management/verified-memory-management.md) — §1 verified collectors, §2 memory in compiler theorems, §3 formal semantics of the heap and weak references, §4 run-time checkable correctness, §5 proofs about counting.

## Unverified

- **What JavaScriptCore and SpiderMonkey do on real heap exhaustion** was not verified; only message tables were read.
- **The Bacon–Rajan 2001 paper was not obtained.** Its algorithm is described through the PHP manual and Frampton's thesis, and its complexity bound is unverified.
- **No measurement on a JavaScript-like language compiled ahead of time** was found; every figure on counting against tracing comes from Java virtual machines.
- **The cross-heap cycle leak in .NET bridges** is `[inference]` from sources and general statements, not a vendor statement.
- **The cycle algorithm of the legacy Kotlin/Native manager** was not confirmed from a primary source. One of the two notes files could read the JetBrains posts only as search snippets; the other read them directly.
- **Absence claims** (no mechanized proof of a cycle collector or of a counting-insertion pass, no verified escape analysis, no formalization of ECMA-262 liveness, no published per-collection validation of a collector) rest on the searches that were run.
- **The properties of the CLR collector** (precise, moving, generational) were taken as general knowledge and not read from primary sources.
- **The outcome of tc39/ecma262 #3974 and #3957** at the TC39 meeting of 29 September to 1 October 2026 could not be verified; the notes were not published on 2026-12-26.
- **The V8 version that first enabled `using` by default** is inconsistent across the sources read.
- **The report's reading of the whole-heap subtraction pass as a backup trace** is its own interpretation, and it says so.
- **The report's "repository" statements** describe the `babel-js` checkout on 2026-12-26 and are not findings of the cited research.
