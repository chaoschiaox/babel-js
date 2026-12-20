---
title: "Formal methods in JavaScript engines and JIT compilers, 2024–2026"
type: source
summary: 44 table entries — SafeJIT's Lean 4 safety proof for a JavaScript-subset engine with a speculating JIT is the 2026 headline; before it VeRA, Icarus, TurboTV, Optimuzz and CoreJIT were component- or model-level; V8 Turboshaft/Maglev, SpiderMonkey Ion, JavaScriptCore and Hermes have no formal work found.
tags: [javascript, engine, transpiler, wasm, converters]
sources: [raw/formal-verification/javascript-engines-and-jit-verification.md]
updated: 2026-12-20
---

# Formal methods in JavaScript engines and JIT compilers, 2024–2026

What formal methods exist — and do not exist — inside JavaScript engines and their JIT compilers, plus the adjacent JIT-verification ecosystems (Linux eBPF, Cranelift/Wasmtime). The raw document has three landscape tables (44 rows: §2.1 formal-methods work in engines and JITs, 16; §2.2 testing and fuzzing, 14; §2.3 engine-by-engine coverage, 14) and fifteen narrative sections (§3.1–3.15), with gaps in §4. It extends the round-1 [JavaScript formal semantics](javascript-formal-semantics.md) and [WebAssembly and machine code](wasm-and-machine-code.md) documents, which flagged engines and JITs as largely unsearched. Labels as elsewhere: **verified**, **validated**, **certifying**, **tested**.

## Headline findings

- **SafeJIT (2026) is the first end-to-end, machine-checked proof about a JavaScript engine with a speculating JIT, down to machine code.** Gabriel Ebner (Microsoft Research), arXiv:2611.28436 (v1 2026-11-21, v2 2026-12-06). A small JavaScript engine (about 6,500 lines of C by the abstract's count; the size table gives 6,808 lines of C and about 502k lines of Lean across both architectures) with a **speculating baseline JIT** — type-feedback guards, guard elimination, loop type facts, register allocation with deoptimisation metadata, hidden-class inline caches, deoptimisation, on-stack replacement — plus a Lean 4 proof (Iris separation logic, `iris-lean`) that its statically linked RISC-V and x86-64 ELF executables **never crash on any input**. The theorem is `NotStuck`, in a model of a Linux user process executed instruction-by-instruction on Sail ISA models (the official Sail RISC-V model; a Sail x86-64 model). **verified** (Lean 4 kernel; trusted base: the Sail models, the author's Linux-process and syscall model, the ELF loader, Lean's kernel, the LRAT checker of `bv_decide`; the C compiler, assembler, linker and floating point are not trusted).
- **SafeJIT proves safety, not ECMAScript correctness, and covers a small subset.** No closures, exceptions, `eval`, regular expressions, typed arrays or concurrency; **no optimising tier**; single-threaded; no reclamation of JIT code. The proof covers parser, interpreter, GC, runtime, libc and every instruction the JIT can emit for any program and feedback. Two bugs were found during verification (an unchecked instruction-cache flush; an address-space bound above 2^47). The author reports the engine, proofs and report were written by AI coding agents guided by one researcher in about four weeks ("about 180 prompts"; 1,395 of 1,411 non-merge commits carry an agent session id).
- **Before SafeJIT, formal work on JavaScript JITs was component-level or model-level.**
  - **VeRA** (PLDI 2020): SMT-verified range-analysis *flow functions* for Firefox's JavaScript JIT (a C++ subset, Z3); 137/159 conditions proved or refuted on 21 routines; found a six-year-old Firefox `Math.ceil` bug; verified routines re-integrated into Firefox 72.0a1 (621 lines of C++, 147,322 JS tests pass). **validated**.
  - **Icarus** (SOSP 2024): verifies the inline-cache *stub generators* of SpiderMonkey's CacheIR by "symbolic meta-execution" into a Boogie meta-program checked by SMT; verified generators converted to C++ and linked into Firefox. **validated** (abstract only; full text not read).
  - **CoreJIT / FM-JIT** (Barrière, Blazy, Flückiger, Pichardie, Vitek, POPL 2021; POPL 2023; a 2025 ACM book "Formal Verification of Just-in-Time Compilation"): Coq-verified *model* JITs for a small IR (CoreIR) with speculation, deoptimisation, on-stack replacement and CompCert-backed x86-64 code generation. **verified** (primitives and assembler step trusted).
- **TurboTV (ICSE 2024) is the only SMT-based translation validator for a production JavaScript JIT found.** It encodes V8's TurboFan Sea-of-Nodes IR (V8 11.7.2) in Z3, validates loop-free, intraprocedural optimisation "reductions" with a two-stage UB-then-equivalence check, covers 306 of 914 TurboFan operators in 12,000 lines of OCaml, detected all 9 benchmark TurboFan bugs, validated 13,402 IRs and 13,572 reductions with 0 EQ-checker false positives, and — coupled to Alive2 via Wasm — found a miscompilation in LLVM's Wasm backend. **validated** (Z3 checker not verified; deoptimisation, loops and interprocedural optimisations excluded).
- **Optimuzz (PLDI 2025)** couples optimisation-directed fuzzing to translation validation: 23/24 LLVM bugs and 4/6 TurboFan bugs reproduced, 55 new LLVM miscompilation bugs (13 patched at the time); the undirected Fuzzilli baseline reproduced 0 TurboFan bugs in 6 h. **validated + tested**.
- **No formal specification, mechanised IR semantics, translation validator or proof was found for the other production engines or tiers**: V8's Turboshaft, Maglev and Torque type system; SpiderMonkey's IonMonkey/Warp; JavaScriptCore's DFG/B3/FTL; Hermes/Static Hermes. "None found", not proof of absence.
- **Testing and fuzzing remain the dominant assurance**: OptFuzz (USENIX Security 2024; 36 unknown bugs), DUMPLING (NDSS 2025; 8 new V8 bugs; $11,000), Apollo (SOSP 2023/TOCS 2025; 4 miscompilations in JavaScriptCore and SpiderMonkey in 7 days), Mad-Eye (ICSE 2026; 21 vulnerabilities in V8, SpiderMonkey and JavaScriptCore, 18 fixed). V8's own V8 Sandbox blog: 60% of in-the-wild Chrome exploits 2021–2023 were V8 bugs.
- **eBPF is the most mature verified-JIT ecosystem found**: Jitterbug (OSDI 2020; 16 bug fixes in five deployed JITs, a verified 32-bit RISC-V BPF JIT), Agni (CAV 2023; eBPF verifier range analysis for 16 kernel versions), a CAV 2024 end-to-end mechanised proof of a JIT-accelerated eBPF VM for RIOT, a Sail formalisation of the Linux eBPF ISA (eBPF'26), a Lean 4 eBPF semantics (SBLP 2026), Proof-Carrying-BPF (eBPF'26; certifying) and BPF-Ext (ATC 2026; Lean 4-verified extension interface). BVF (EuroSys 2024) found 11 eBPF vulnerabilities by testing.
- **Cranelift/Wasmtime**: VeriISLE (ASPLOS 2024; OOPSLA 2025) is an SMT verifier (cvc5, Z3) for ISLE instruction-selection and mid-end `simplify` rule chains, with AArch64 specs derived from Arm's ASL via ASLp; its README reports a full mid-end sweep of 5,134/5,134 expansions passed, 0 failed; x86-64 coverage is partial. **validated**. Whisk is a self-certifying Wasm-to-Wasm optimiser (**certifying**). CLIR (PACMSE 2026) is a Cranelift fuzzing paper known only as a record.
- **JavaScript semantics in 2024–2026 is still not a full-language mechanisation**: ESMeta remains the current-ECMA-262 executable extraction (v0.8.2, 2026-11-09, ES2026 re-audit), JISET (ASE 2020) its precursor, and the only new Rocq mechanisation is the 2026 PACMPL paper on JavaScript regular expressions (Barrière, Deng, Pit-Claudel; POPL 2026 distinguished paper; DOI 10.1145/3776710).

## The landscape, condensed

### Formal-methods work in JavaScript engines and JIT compilers (§2.1, condensed)

| Work (venue) | What it covers | Assurance |
|---|---|---|
| SafeJIT (2026) | JS-subset engine: parser, bytecode compiler, interpreter, speculating baseline JIT, GC, runtime; RISC-V and x86-64 ELF binaries on Sail models | verified (Lean 4); safety (`NotStuck`), not ECMAScript conformance |
| CoreJIT / FM-JIT (POPL 2021, POPL 2023; 2025 book) | Model JIT (CoreIR) with speculation, deoptimisation, OSR, CompCert backend | verified (Coq); primitives and assembler trusted |
| VeRA (PLDI 2020) | Firefox range-analysis flow functions | validated (Z3); 137/159 conditions; 621 lines C++ in Firefox 72.0a1 |
| Icarus (SOSP 2024) | SpiderMonkey CacheIR inline-cache stub generators | validated (Boogie/SMT); abstract only |
| TurboTV (ICSE 2024) | V8 TurboFan IR reductions, loop-free and intraprocedural | validated (Z3); 306/914 operators; 12k lines OCaml |
| Optimuzz (PLDI 2025) | Optimisation-directed fuzzing + Alive2 (LLVM) / TurboTV (TurboFan) | validated + tested; 55 new LLVM bugs |
| VeriISLE (ASPLOS 2024; OOPSLA 2025) | Cranelift ISLE instruction selection and mid-end rules | validated (cvc5, Z3); 5,134/5,134 mid-end expansions |
| Whisk | Wasm-to-Wasm self-certifying optimiser | certifying (validator unverified) |
| Jitterbug (OSDI 2020); Agni (CAV 2023) | Linux BPF JITs; eBPF verifier range analysis | validated (SMT) |
| CAV 2024 rBPF VM; Proof-Carrying-BPF; Sail eBPF ISA; Lean 4 eBPF semantics; BPF-Ext | eBPF: verified JIT-accelerated VM; proofs for the verifier; ISA model; semantics; extension interface | verified; certifying; specification; verified; verified (Lean 4) |
| Jitawa, Jitk, CakeML, Islaris (via SafeJIT's related work) | Adjacent verified JIT/runtime lines | not re-fetched |

### Engine-by-engine coverage (§2.3, condensed)

| Engine / tier | Formal work found | What remains unverified |
|---|---|---|
| V8 TurboFan | TurboTV (per-reduction SMT validation); Optimuzz (fuzzing + TV) | loops, deopt, interprocedural and JS-layer operators; validator unverified |
| V8 Turboshaft, Maglev; V8 Torque builtins | none found | whole tier; the Torque type system |
| SpiderMonkey range analysis | VeRA | rest of the analysis and the JIT |
| SpiderMonkey CacheIR stubs | Icarus | IonMonkey/Warp passes, deopt, engine |
| JavaScriptCore DFG/B3/FTL; Hermes / Static Hermes | none found | whole engine |
| Cranelift (Wasmtime) | VeriISLE | register allocation, other passes; x86-64 partial |
| Linux eBPF | Jitterbug, Agni, CAV 2024, Sail, Lean 4, Proof-Carrying-BPF, BPF-Ext | different points on the spectrum |
| SafeJIT subset | SafeJIT | ECMAScript correctness; closures, exceptions, eval, regexp, typed arrays; optimising tier; concurrency |

## Gaps and observations

- **Three shapes of "verified JIT" exist in 2026** (raw §4.4): (1) prove the engine binary safe for every input — SafeJIT; (2) prove a model JIT semantically correct through CompCert — CoreJIT/FM-JIT; (3) check each generated artefact or compilation with an unverified SMT/certificate checker — Icarus, VeRA, TurboTV, VeriISLE, Jitterbug, Proof-Carrying-BPF, Whisk. None reaches a production optimising tier.
- **Trust bases** (raw §4.3): every SMT-based check trusts its solver and encoding (Z3, cvc5, Boogie, Rosette); SafeJIT trusts the Sail ISA models, its Linux-process model and Lean's kernel; CoreJIT trusts audited primitives and stops at CompCert assembly.
- **What is not a proof** (raw §4.7): fuzzing and differential testing; a single validated reduction (TurboTV is bounded by operator coverage, approximations of memory/NaN/calls, timeouts); VeRA verifies flow functions under a paper-level abstract-interpretation argument; Icarus verifies stub generators against a modelled macro-assembler; ESMeta/JISET are executable semantics tested against Test262.
- **Cost** (raw §4.6): ~502k lines of Lean for 6.8k lines of C (about 74:1; 63:1 excluding generated code); the JIT proof is 51k (RISC-V) and 117k (x86-64) lines; TurboTV is 12k lines of OCaml for 306/914 operators; the common pattern is cheap SMT checks per construct (in CI or a fuzzing loop) versus whole-engine proofs for a small engine.
- **The research gap**: no verified JavaScript JIT optimising tier, no mechanised TurboFan/Turboshaft/Ion/B3 semantics, no ECMAScript mechanisation covering closures/exceptions/eval/async, no JavaScript→C++/C# translation validator.

## What it means for a JavaScript → C++/C# converter `[inference]`

The raw document's §4.5, all `[inference]`:

1. **No verified JavaScript converter exists, and this work does not change that** — the 2024–2026 results are about JIT back ends inside engines, not source-to-source translation.
2. **SafeJIT's two-layer pattern for generated code**: prove a model compiler safe for *every* input and prove the binary refines the model — the analogue for a converter is "for every well-formed input program and runtime value, the generated code is safe", a property quantified over all generated programs.
3. **VeRA's technique** — checking analysis facts (`inRange`/`wellFormed` predicates) against JavaScript operator semantics through a local preservation condition — is directly reusable for type/range analyses a converter might rely on.
4. **Icarus's symbolic meta-execution** — encoding all behaviours a code generator can produce as one verifiable program — is conceptually the same problem as verifying a template-based JS→C++/C# emitter.
5. **TurboTV's staged validation and explicit deoptimisation treatment**: "equivalence where guards hold, fallback otherwise" suits converters that emit guarded fast paths.
6. **VeriISLE's rule-chain verification against authoritative specs** is a template only once the JavaScript subset and the target fragment have formal semantics.
7. **SafeJIT's trusted-base lesson**: two bugs hid in the process model and survived the mechanised proof; for a converter the analogous optimistic assumptions are the runtime shipped with the generated code and the target's undefined behaviour.
8. **What does not transfer**: safety (`NotStuck`) is not ECMAScript conformance; no mechanised semantics covers closures, exceptions, `eval`, Proxy, async, BigInt or modules; nothing supplies a C++ or C# target semantics or a translation-correctness theorem.
9. **The realistic ladder remains tested → validated component checks → verified model core**; the 2024–2026 work adds concrete templates for the middle and (for a small dynamic-language engine) the top rung, but no off-the-shelf verified converter.

## Related pages

- [Formal assurance levels](../concepts/formal-assurance-levels.md) · [The trusted computing base of a verified compiler](../concepts/compiler-trust-base.md) · [Verified transformations](../concepts/verified-transformations.md) · [Mechanised semantics](../concepts/mechanised-semantics.md)
- [Verified compilation and mechanised semantics, 2025–2026](latest-verified-compilers-2026.md) · [Translation validation, 2024–2026: a deep dive](translation-validation-deep.md) · [LLM-assisted translation, validation and proof writing](llm-assisted-translation-and-verification.md)
- [Verified runtimes and garbage collection](verified-runtimes-and-gc.md) · [Verified source-to-source translation, 2024–2026](verified-source-to-source-latest.md) · [JavaScript formal semantics](javascript-formal-semantics.md) · [WebAssembly and machine code](wasm-and-machine-code.md)
- [Formal verification for a JavaScript-to-C++/C# converter](../analyses/formal-verification-for-js-converters.md)

## Sources

- [raw/formal-verification/javascript-engines-and-jit-verification.md](../../raw/formal-verification/javascript-engines-and-jit-verification.md) — §1 summary, §2 landscape tables, §3.1–3.15 per-topic detail, §4 gaps and observations, §5 sources, §6 unverified.

## Unverified

- **Icarus (SOSP 2024)** was read as abstract and OpenAlex record only; its verified stub set, bug count, Boogie encoding, timing and whether the Firefox integration was merged are unconfirmed. **CoreJIT (POPL 2021)** paper body and the 2025 ACM book's chapter contents were not read.
- **The 2026 PACMPL regular-expression mechanisation** (POPL 2026 distinguished paper) and **JISET** were seen as abstracts only.
- **The CAV 2024 eBPF proof** (proof assistant not named in the fetched abstract), **Proof-Carrying-BPF** (whether the in-kernel checker is verified), the **Sail eBPF ISA** (whether proofs accompany the Rocq definitions) and **BPF-Ext** were read as abstracts only.
- **TurboTV figures** were read from the paper's tables, whose OCR was garbled in places; the per-bug details are the paper's own.
- **Several 2025–2026 fuzzing papers** (CLIR, HFF-JIT, TYPEFUZZ, the TDSC 2026 and Computers & Security 2025 JIT-fuzzing papers, JITBULL, LOOL) are bibliographic records only; their claims are absent.
- **"Finding Bugs in V8: A Formal Verification Approach"** (Nullcon Berlin 2025 talk), **"Verifying Javascript JIT Compilers"** (Utrecht student thesis, 2026), the PriSC 2026 V8 Sandbox talk, and several eBPF leads are search-snippet leads only.
- **"No formal work found"** for V8 Turboshaft/Maglev/Torque, SpiderMonkey IonMonkey/Warp, JavaScriptCore DFG/B3/FTL and Hermes/Static Hermes is a negative search result under a degraded search channel (Google SERP rate-limited for much of the session), not a proof of absence.
- **SafeJIT's GitHub repository** was only partially fetched; whether arXiv v2 is peer-reviewed is unknown.
