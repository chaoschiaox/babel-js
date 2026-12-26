---
title: "Verified runtimes, garbage collectors and allocators, 2024–2026"
type: source
summary: 40 table entries — CertiGC (2026) is a Rocq/VST-verified multi-generation collector with mutable references; CakeML and OCaml have verified collectors; StarMalloc and Verified Sequential Malloc/Free are verified allocators; SafeJIT proves a JS-subset runtime safe; no mechanised ECMAScript promises, event loop, WeakRef or Wasm GC was found.
tags: [javascript, wasm, engine, converters, cpp]
sources: [raw/formal-verification/verified-runtimes-and-gc.md]
updated: 2026-12-20
---

# Verified runtimes, garbage collectors and allocators, 2024–2026

What is formally verified in the runtime layer that a JavaScript converter or engine depends on: garbage collectors, memory allocators, runtimes and schedulers, async/promise/event-loop semantics, and WebAssembly GC, threads and stack switching. The raw document has five landscape tables (40 rows: §2.1 verified and formally analysed garbage collectors, 10; §2.2 verified memory allocators, 6; §2.3 verified runtimes, interpreters, schedulers and stack-switching semantics, 8; §2.4 async, promises, event loop, 7; §2.5 WebAssembly GC, threads and relaxed memory, 9) and twelve narrative sections (§3.1–3.12), with gaps in §4. Labels as elsewhere: **verified**, **validated**, **certifying**, **tested**.

## Headline findings

- **CertiGC (2026) is the main new event: a Rocq/VST-verified, multi-generation copying garbage collector written in C, with mutable references and updatable arrays, compatible with OCaml data layout, serving the C back end of CertiRocq.** Wang, Stark, Appel, "Verification of a Generational Garbage Collector" (arXiv:2609.13186, v1 2026-07-31, v2 2026-12-08, 55 pp.). The proof, in Rocq with the Verified Software Toolchain over CompCert's C semantics and the CertiGraph library, yields `garbage_collect_isomorphism` (the collector preserves the root-reachable object graph up to isomorphism) and verifies that the client-facing API specification is strong enough to prove client ("mutator") programs correct. **verified**. Trusted: seven logical axioms, four `malloc` axioms, four assumed C functions (`malloc`, `test_int_or_ptr`, `Is_from`, `abort_with`). CertiGC is the `CertiGraph/CertiGraph` repository (v3.1, commit `dd1e5ae`).
- **Strengthening the specification exposed real bugs that testing had not found** — a missing no-scan guard in the depth-first branch of `forward`, a `q`-for-`p` typo in `forward_remset`, and a bug in `mutable_update`. The paper stresses "specification must come before verification". The proof is 30,211 lines of Rocq for 272 lines of stripped C; a four-line loop body needed 452 lines of proof script.
- **The completion of the mutable-reference CertiGC proofs was heavily AI-assisted, under human adjudication.** "AI-Assisted Completion of CertiGC Proofs: An Experience Report" (Wang, arXiv:2606.21167, 2026-06-19): OpenAI Codex proposed and formalised the replacement invariant `no_unrecorded_backward_edge` and completed the proof in 51 commits (22 Apr–3 May 2026; +13,340/−3,557 lines; PR 30 merged 2026-05-03), with 415 human prompts, 13,305 tool calls, 2,096 Rocq MCP calls and 59.3 active hours. The Rocq kernel remained the checker; theorem statements were human-guarded.
- **Earlier verified collectors remain the reference points.** **CakeML's generational copying collector** (Sandberg Ericsson, Myreen, Åman Pohjola, ITP 2017; JAR 2019): proved in HOL4 and integrated into the bootstrapped CakeML compiler; a simulation argument reduces a partial (generational) collection to a full collection on part of the heap; mutable references and arrays are segregated at the top of the heap and treated as roots; no nested nurseries; configurable `--gc=none/simple/gensize`. **Verified OCaml GC** (Shamsu et al., JAR 69:11, 2025): an F*/Low* stop-the-world mark-and-sweep collector extracted to C by KaRaMeL, integrated with the OCaml 4.14.1 bytecode runtime, proved against an abstract graph-reachability specification; incremental and copying extensions are only conjectured; an unverified Rust next-fit allocator remains; one benchmark is about 6× slower.
- **SafeJIT (2026)** is a small JavaScript engine with a speculating baseline JIT, deoptimisation, on-stack replacement and a ~100-line mark-sweep GC, with a Lean 4 theorem that its RISC-V and x86-64 binaries never get stuck on any input (`BinarySafe`, `NotStuck`). The proof covers the parser, bytecode compiler, interpreter, inline caches, GC (with "GC epochs" ghost state and a `gc_spec`), runtime and a freestanding libc. It is **safety, not functional correctness**: it does not say the engine implements ECMAScript, terminates, or does not leak memory. See [JavaScript engines and JIT compilers](javascript-engines-and-jit-verification.md).
- **Verified memory allocators exist for both the sequential and the concurrent, hardened case.** **Verified Sequential Malloc/Free** (Appel & Naumann, ISMM 2020, DOI 10.1145/3381898.3397211; VST/Coq, array of bins, for verified clients) and **StarMalloc** (Reitz, Fromherz, Protzenko, arXiv:2403.09435; PACMPL 2024, DOI 10.1145/3689773; F*/Steel, concurrent, security-oriented, produced as a C artifact, a drop-in replacement used in projects including Firefox, compared against 10 allocators). SafeJIT also proves the `malloc`/`free` specs of its size-class allocator.
- **Async, promises and the event loop remain the weakest area: no proof-assistant mechanisation of ECMAScript promises, the job/microtask queue or a JavaScript event loop was found.** The closest 2026 work is "A Design Space Exploration of Async/Await" (Gray, Krishnamurthi, Crichton, PACMPL 2026, DOI 10.1145/3839519, arXiv:2608.20677): an executable Redex operational semantics of seven async systems (including JavaScript/ECMAScript 2025), fuzz-tested against real runtimes — **tested**, not verified. Earlier, the ECOOP 2020 "trusted infrastructure" of Sampaio et al. gives tested reference implementations of JavaScript Promises and async/await over a Core Event Semantics (JaVerT.Click). WasmFX (OOPSLA 2023) has paper Preservation/Progress theorems for typed continuations, not a mechanisation.
- **Wasm 3.0 (2025) includes garbage collection, but no mechanised semantics of Wasm GC instructions was found.** WasmCert-Rocq formalises Wasm 2.0 plus subtyping (from the funcref/GC proposals) and tail calls, not the GC instructions. The nearest verified work is **RichWasm** (2024, Coq type safety for a GC-capable typed Wasm-based IR). SpecTec is reported as integrated into the WebAssembly specification ("Wasm-SpecTec"); P4-SpecTec (ASE 2026) is a related tooling paper.
- **Wasm threads and relaxed memory have a paper formal model and proof but no proof-assistant mechanisation found**: "Weakening WebAssembly" (Watt, Rossberg, Pichon-Pharabod, OOPSLA 2019) — formal concurrent Wasm semantics, an axiomatic memory model covering memory growth, an SC-DRF proof and an SMT litmus tool; Watt's 2025 ACM Queue survey "Concurrency in WebAssembly" describes the shared-everything-threads draft. Stack switching: WasmFX has a paper formal spec; "Evaluating Stack Switching in WebAssembly" (arXiv:2612.03634, 2026-12-02) measures WasmFX backends in V8, Wasmtime and Wizard; the stack-switching and JSPI proposals are active. No mechanised semantics found.
- **Verified runtimes for managed languages**: SafeJIT (JavaScript, safety only); CakeML's verified runtime with GC; the CertiRocq runtime boundary — **VeriFFI** (Korkut, Stark, Appel, POPL 2025, a verified FFI between Coq and C) plus CertiGC; WasmRef-Isabelle and WasmCert-Rocq as verified Wasm interpreters; the OCaml verified GC in the 4.14.1 bytecode runtime; seL4's verified kernel (functional correctness includes the scheduler). No verified event-loop or task scheduler for a managed language was found.
- **Verified garbage collection for JavaScript semantics (`WeakRef`, `FinalizationRegistry`): nothing found.** SafeJIT's collector is outside the ECMAScript semantics and proves memory safety only.

## The landscape, condensed

### Verified garbage collectors (§2.1, condensed)

| Work (venue) | What it covers | Assurance |
|---|---|---|
| CertiGC (Wang, Stark, Appel, 2026) | Multi-generation copying GC in C, mutable references and arrays, OCaml data layout, for CertiRocq | verified (Rocq/VST over CompCert C; axioms listed); `garbage_collect_isomorphism` |
| CakeML generational copying GC (ITP 2017; JAR 2019) | Generational copying GC integrated in the CakeML compiler | verified (HOL4); partial→full simulation |
| Verified OCaml GC (Shamsu et al., JAR 2025) | Stop-the-world mark-and-sweep GC for OCaml 4.14.1 bytecode runtime | verified (F*/Low* → C via KaRaMeL); incremental/copying only conjectured |
| SafeJIT GC (Ebner, 2026) | ~100-line non-moving mark-sweep collector in a small JS engine | verified (Lean 4); memory safety only |
| CertiGraph/CertiGC v2.0 (OOPSLA 2019) | Earlier effectively-immutable generational copying collector | verified (Coq/VST); its API spec was later found too weak for client proofs |
| Gammie et al. 2015; Hawblitzel & Petrank 2010 | On-the-fly concurrent mark-sweep (Isabelle/HOL over x86-TSO); mark-sweep and Cheney copying in x86 assembly (Boogie/Z3) | verified models/assembly |
| TypeDis (POPL 2026); Sotoudeh (OOPSLA 2025); Yatapanage (SETTA 2026) | Task-local GC type system (Rocq soundness); reachability-based GC theory; rely/guarantee case study | verified (soundness); paper proofs |

### Verified allocators and runtimes (§2.2, §2.3, condensed)

| Work | What it covers | Assurance |
|---|---|---|
| Verified Sequential Malloc/Free (ISMM 2020) | Single-threaded `malloc`/`free`, array of bins | verified (VST/Coq) |
| StarMalloc (arXiv:2403.09435; PACMPL 2024) | Concurrent, hardened, security-oriented allocator; C artifact; used with Firefox; compared against 10 allocators | verified (F*/Steel; Z3 trusted) |
| SafeJIT allocator (2026) | Size-class allocator in a freestanding libc | verified (Lean 4) |
| VeriFFI (POPL 2025) | Verified FFI between Coq and C | verified |
| WasmRef-Isabelle; WasmCert-Rocq | Verified WebAssembly interpreters | verified |
| OCaml verified GC in the bytecode runtime | GC only; allocator and root marking unverified | verified (F*/Low*) |
| seL4 | Verified microkernel; functional correctness includes the scheduler | verified (Isabelle/HOL) |
| WasmFX (OOPSLA 2023) | Stack switching via typed continuations/effect handlers | paper proofs (Preservation, Progress) |

### Async, promises and Wasm (§2.4, §2.5, condensed)

| Work | What it covers | Assurance |
|---|---|---|
| A Design Space Exploration of Async/Await (PACMPL 2026) | async/await in JavaScript, C#, Swift, Python, Rust; Redex model, 9 dimensions, fuzzer | tested |
| Trusted infrastructure for event-driven web apps (ECOOP 2020) | JS Promises, async/await, Core Event Semantics; JaVerT.Click | tested |
| Yarrow (2026) | Algebraic effects + region-based memory management (Iris/Rocq) | verified (logic soundness) |
| Mechanised ECMAScript job queue / microtask semantics | — | none found |
| WebAssembly 3.0 spec (2025) | Core spec incl. GC, function references, exceptions, tail calls | specification; no mechanised proof of GC instructions found |
| WasmCert-Rocq | Wasm 2.0 + subtyping + tail calls | verified; no GC instructions |
| RichWasm (2024) | Wasm-based typed IR for GC'd and ownership languages | verified (Coq type safety) |
| Weakening WebAssembly (OOPSLA 2019) | Formal concurrent Wasm semantics and relaxed memory model | paper proof of SC-DRF; litmus-tested |
| shared-everything-threads; stack-switching; JSPI | Draft/proposal repositories | no mechanised semantics found |

## Gaps

- **No verified collector for a JavaScript-semantics heap**: no treatment of `WeakRef`, `FinalizationRegistry`, finalisation ordering, or "object identity + GC timing" observability; no verified collector for a dynamically typed, cycle-collecting heap with generators/async frames.
- **No mechanised model of ECMAScript async**: promise resolve/reject reaction jobs, `Await` suspension, microtask FIFO ordering, async function state machines, the embedder event loop.
- **No mechanised Wasm GC, threads/relaxed memory, stack switching or JSPI semantics** was found.
- **No verified concurrent/generational collector for a multi-threaded JS runtime**; CertiGC's future work puts OCaml 5's concurrent collector and safe points beyond the proof; SafeJIT's collector is stop-the-world at a safepoint in `vm_call`.
- **No verified scheduler for a managed-language event loop**; verified scheduling exists in an OS kernel (seL4).
- **No verified JavaScript semantics at all for ES2015+**, so a JS runtime GC proof has no mechanised source-language semantics to attach to.

## What it means for a JavaScript → C++/C# converter `[inference]`

The raw document's §4.3, all `[inference]`:

1. **The runtime remains the unverified part of a converter, but the building blocks now exist.** A JS→C converter that emits C with an embedded runtime could use a verified collector with a similar data model (CertiGC is compatible with OCaml-style tagged data; CakeML's collector is ML-style; the OCaml GC has an abstract graph-reachability spec) — but none implements JavaScript's observable object model (prototypes, property descriptors, `Proxy`), weak references or finalisation; adopting one needs a verified representation invariant linking JS values to the collector's graph.
2. **Memory allocation can be delegated to a verified allocator** — StarMalloc (concurrent, C, Firefox) or Verified Sequential Malloc/Free; a C# target has no comparable verified allocator or runtime in the fetched sources.
3. **SafeJIT is the closest model for verifying a JS runtime's memory safety, and shows the price**: a small subset, ~75× the C code in Lean, a bespoke freestanding libc, safety only; reusable ideas are "GC epochs" ghost state and the Sail-to-logic bridge. NaN-boxing and pointer tagging require axiomatising non-standard C semantics (as CertiGC does for low-bit tests).
4. **Async semantics must be supplied by the converter's runtime and is unverified**: the 2026 design-space model shows specified async/await ordering differs across languages and is subtle; JavaScript's static-suspension guarantee and FIFO microtask ordering are observable; no mechanised promise/event-loop semantics exists to state a proof against. WasmFX typed continuations are a formal route only on paper.
5. **If the target is WebAssembly with GC, the target semantics is not mechanised** — WasmCert-Rocq stops at subtyping; RichWasm shows a Coq-verified typed GC-capable IR is feasible.
6. **Wasm threads/relaxed memory and stack switching are unmechanised** — paper models only.
7. **No verified GC semantics for JavaScript observables** — GC is observable only through `WeakRef`/`FinalizationRegistry` and memory exhaustion; neither is mechanised. A converter's contract must either forbid weak references or leave their behaviour unproved.
8. **Bottom line**: the verified-runtime evidence supplies reusable verified collectors and allocators, one worked example of verifying a JS engine's runtime and JIT for memory safety (SafeJIT), and formal-but-unmechanised Wasm-boundary models; it supplies no verified handling of ECMAScript promises, microtasks, the event loop, weak references or finalisation, and no mechanised Wasm GC or threads semantics.

## Related pages

- [Formal assurance levels](../concepts/formal-assurance-levels.md) · [The trusted computing base of a verified compiler](../concepts/compiler-trust-base.md) · [Mechanised semantics](../concepts/mechanised-semantics.md) · [Verified transformations](../concepts/verified-transformations.md)
- [JavaScript engines and JIT compilers, 2024–2026](javascript-engines-and-jit-verification.md) · [Verified compilation and mechanised semantics, 2025–2026](latest-verified-compilers-2026.md) · [LLM-assisted translation, validation and proof writing](llm-assisted-translation-and-verification.md)
- [Verified source-to-source translation, 2024–2026](verified-source-to-source-latest.md) · [The CompCert family and derivatives](compcert-family-deep-dive.md) · [WebAssembly and machine code](wasm-and-machine-code.md) · [JavaScript formal semantics](javascript-formal-semantics.md)
- [Formal verification for a JavaScript-to-C++/C# converter](../analyses/formal-verification-for-js-converters.md)
- [JavaScript lifetime management for compilers](javascript-lifetime-management.md) — a later series (2026-12-26) on what these collector proofs state about termination, completeness and exhaustion, and on reference counting. · [Lifetime strategy for a JavaScript compiler](../analyses/lifetime-strategy-for-a-js-compiler.md)

## Sources

- [raw/formal-verification/verified-runtimes-and-gc.md](../../raw/formal-verification/verified-runtimes-and-gc.md) — §1 summary, §2 landscape tables, §3.1–3.12 per-topic detail, §4 gaps and observations, §5 sources, §6 unverified.

## Unverified

- **CertiGC's repository activity after v3.1** was not checked; `github.com/CertiRocq/CertiGC` and `github.com/PrincetonUniversity/certigraph` are 404 (the code is in `CertiGraph/CertiGraph`).
- **Whether SpecTec currently generates a mechanisation of Wasm 3.0 including GC** is unverified; the generated artefacts were not inspected. **WasmCert-Rocq or any other mechanisation covering Wasm GC instructions (2025–2026)** was not found.
- **A proof-assistant mechanisation of "Weakening WebAssembly", Wasm threads/relaxed memory, WasmFX or JSPI** was not found; WasmFX's theorems are paper proofs.
- **StarMalloc's detailed evaluation figures and trusted-base section**, **SafeJIT sections 9–12**, **the StarMalloc Zenodo PhD artifact**, and several metadata-only items (the 2025 Wasm GC optimisation papers, "Concurrency in WebAssembly: Experiments", OOPSLA 2020 "Handling bidirectional control flow", the "Designing Formally Verified JITs" / "Formally Verified Speculative Optimizations" 2025 chapters) were not read in full.
- **The SafeJIT "no sorry / standard axioms" claim** is the paper's own statement; the Lean developments were not inspected. **CertiGC's AI-assistance statistics** are self-reported.
- **No mechanised ECMAScript event loop, promises, microtasks, WeakRef or FinalizationRegistry** is a negative search result under a degraded search channel (Google SERP rate-limited; scholarly providers gated), not a proof of absence.
- **No verified allocator or runtime for C#/.NET** was found in this pass.
