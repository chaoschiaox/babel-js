---
title: Verified compilation and mechanised semantics, 2025–2026
type: source
summary: 61 sources fetched — CertiRocq's end-to-end theorem, CakeML v3757, Brack, the verified Dafny subset, SafeJIT, Talos, Axon, CompCert4Lean, CertiGC, Vellvm 3.0, Wasm 3.0 and WasmCert-Rocq v2.2.2; no verified compiler from or to JavaScript, C++ or C# was found.
tags: [aot, transpiler, cpp, csharp, javascript, wasm]
sources: [raw/formal-verification/latest-verified-compilers-2026.md]
updated: 2026-12-20
---

# Verified compilation and mechanised semantics, 2025–2026

A follow-up to [Verified compilers beyond CompCert](verified-compilers.md): what was published, released or updated in 2025–2026 on verified compilation and mechanised semantics, up to 2026-12-20. The raw document fetched 61 distinct URLs (6 failed; the search backend was intermittently rate-limited) and supplements the baseline survey. It has six sections.

The same labels as the rest of the formal-verification pages: **verified** (machine-checked proof in a proof assistant), **validated** (a checker runs per result), **certifying** (a machine-checkable witness is emitted) and **tested**.

## What moved in 2026

- **CertiRocq's end-to-end theorem is complete** (merged 2026-12-01): the proof "covers every pass of the compiler, from the Rocq program to the C code", and a second theorem composes it with CompCert's to reach assembly. **verified** (Rocq), under stated hypotheses: the program is well-typed, compiled with verified passes only, uses no registered primitives or remapped inductives, and the garbage collector, pointer test and memory set-up meet their specifications. The GC's own proof (CertiGC) is not yet connected; quoting into MetaRocq and printing Clight are unverified OCaml; the λ□-to-Clight part's divergence-preservation and separate-compilation results are not yet in the end-to-end theorem. The pipeline wiki still marks the direct ANF translation and both C generators "Proof underway"; the blog says the wiki is out of date.
- **LLM agents wrote and proved CertiRocq's new passes**: a 6,000-line (elsewhere 7,800-line) ANF proof in about four days; eight new λANF optimisation passes — the prover found counterexamples showing three of the eight were wrong as written, and all were fixed and proved (~16,700 proof lines); a new C code generator (~900 lines of Rocq, ~8,700-line proof, no admitted lemmas) after a first statement the author calls vacuous. **verified** (Rocq); the effort figures are project claims.
- **CakeML v3757** (2026-12-10) fuses the 32-bit and 64-bit compilers into one `cake` executable with `--target=` x64, arm8, mips, riscv, arm7, ag32; adds a rounding mode to integer division, a defined NaN result, `Assert`, `PolyCompare`, a reworked `Eval`; commits run to 2026-12-18 with some LLM attribution lines. **verified** (HOL4).
- **Two new verified compilers built on CakeML**: **Brack** (CPP 2026; Lasnier, Yallop, Myreen) compiles a substantial Scheme subset with first-class continuations to CakeML; the **verified VCG and verified compiler for an imperative Dafny subset** (CPP 2026; Nezamabadi, Myreen, Tan) compiles to CakeML. Both **verified** (HOL4).
- **SafeJIT** (arXiv:2611.28436, v2 2026-12-06; Microsoft Research) — a Lean 4 proof that the statically linked RISC-V and x86-64 ELF binaries of a small JavaScript engine with a speculating baseline JIT "never get stuck, on any input, in a model of a Linux user process", on Sail ISA models. Covers parser, bytecode compiler, interpreter, type-feedback recording, the JIT and all code it can generate (guards, deopt, OSR, inline caches), a mark-sweep GC, runtime and libc. **verified** (Lean 4), trusted base: Sail models, process model, Lean kernel, `bv_decide` LRAT checker. **Safety, not functional correctness**; no closures, exceptions or `eval`; about 6,500 lines of C and 485,000 lines of Lean; four weeks with AI agents.
- **Talos** (Cajal Technologies; NeurIPS 2026 VeriCodeGen workshop) — a Lean 4 executable WebAssembly semantics plus separation logic (302 rules) used to prove properties of the Wasm module an ordinary Rust compiler emitted: GCD proved total and trap-free (2,113 proof lines) and merge sort proved to return a sorted permutation or hit the OOM trap (17,644 proof lines). **verified** (Lean 4) against the group's own Wasm semantics (64,751 of 65,142 conformance records pass, per the poster).
- **Axon** (Rinard; PAgE 2026 workshop at PLDI 2026; arXiv:2605.01660) — a compiler "written in Lean by Claude Code" with "fully machine checked proofs"; source and target languages not established from fetched sources. Follow-ups report verification cost ≈10× credible compilation for optimisations.
- **CompCert4Lean** (arXiv:2611.21084) — a six-week port of CompCert 3.17's verified compiler core from Rocq to Lean by one expert directing parallel LLM agents; "all 4,908 recorded proof obligations without project-specific axioms". **verified** (Lean) per abstract; not independently checked.
- **Lean4Lean** is active to 2026-12-14 and replaces two false model axioms (`abstract_eq`, `instantiate_eq`) with exact models; no source claims a verified Lean 4 compiler.
- **Dafny's production toolchain stays unverified** ("neither the compiler nor the verifier is proved correct" — CPP 2026); the issue tracker shows 2025–2026 soundness reports, including **#6647 (2026-11-21)**, a reported `--target:js` soundness bug, and #6298 (2025-07-03) on BitvectorOptimization (issue titles, reporter claims).
- **F\*/Low\*/KaRaMeL/HACL\*, Jasmin, bedrock2, Rupicola, Fiat-Crypto** are active in 2026; nothing fetched changes the finding that KaRaMeL's F\*-to-C compilation is formalised on paper, not machine-checked.
- **Vellvm 3.0** (2026-07-07) revamps the memory model, removes `undef`, extends exceptions and temporarily unplugs the metatheory; **"Better Support for UB"** (2026-10-29) makes `undef` = `poison`, and reports the infinite-to-finite refinement proof still holds with no admitted lemmas and Vellvm agrees with 328 of 363 LangRef UB assertions. **verified** (Rocq); **tested** on the UB suite.
- **CertiGC** (arXiv:2609.13186, revised 2026-12-08) is a VST/Rocq-verified multi-generation C garbage collector with mutable references, compatible with OCaml data and serving CertiRocq-generated programs; not yet connected to CertiRocq's theorem.
- **Wasm 3.0** (core spec dated 2026-12-11) is ahead of the active Rocq mechanisation: **WasmCert-Rocq v2.2.1/v2.2.2** (2026-12-17) formalises Wasm 2.0 plus subtyping and tail calls. **SpecTec** (adopted by the Wasm CG in March 2025) merged a "Rocq backend" (PR #207) and a "Mechanization backend" (PR #234) in December 2026; a Lean backend is "in development" per the Talos poster.
- **Venue sweep 2025–2026**: POPL 2026 Distinguished Paper on a proven Rocq semantics for ECMAScript regular expressions (Barrière, Deng, Pit-Claudel; first formal proof of PikeVM), "Robust Safety via Semantic Back-Translation" (Rocq), "ArchSem"; PLDI 2026 "Let It Flow" / Wavelet (Lean-verified asynchronous dataflow compiler) and Axon; CPP 2026 Brack, the Dafny subset, "Mechanized Dominator Tree Certification"; CAV 2026 "Formally Verified Linear-Time Invertible Lexing"; ITP 2026 a VCG formalisation (Gladshtein, Leino); ICFP 2026 the CertiRocq experience report; OOPSLA 2026 only partially swept.
- **"Proofs about compiled binaries" became a visible theme**: SafeJIT, Talos, the Anthropic/Theorem report (2026-10-22: Rocq no-crash proofs over compiled RISC-V instructions of 239 entry points in 123 OSS-Fuzz libraries, about 180 million lines of Rocq) and Kraken (a Lean framework for x64/AArch64 assembly). SafeJIT argues binary-level verification "does not make compiler verification obsolete: a JIT is a compiler inside the binary".

## The 2025–2026 entries

The raw document's §2.1 has 21 rows; this is a condensed view.

| Name | What it is | Assurance | Reported outcome |
|---|---|---|---|
| CertiRocq | Rocq → C → assembly via CompCert; Wasm backend | verified (Rocq) | End-to-end theorem merged 2026-12-01; stated hypotheses; wiki stale |
| CakeML v3757 | SML subset → machine code | verified (HOL4) | Single `cake --target=`; commits to 2026-12-18 |
| Brack (CPP 2026) | Scheme subset → CakeML | verified (HOL4) | First-class continuations via CPS |
| Verified Dafny subset (CPP 2026) | Imperative Dafny subset → CakeML | verified (HOL4) | VCG and compiler; machine code via CakeML |
| SafeJIT | JavaScript-subset engine + speculating JIT, RISC-V/x86-64 binaries | verified (Lean 4) | "Never gets stuck"; safety only |
| Talos | Wasm emitted by rustc, proved in Lean 4 | verified (Lean 4) | GCD and merge-sort theorems |
| Axon (PAgE 2026) | Verified compiler written in Lean by Claude Code | verified per abstract | Source/target languages not established |
| CompCert4Lean | CompCert 3.17 core ported to Lean | verified (Lean) per abstract | 4,908 obligations; six weeks |
| Wavelet ("Let It Flow", PLDI 2026) | Asynchronous dataflow compiler | verified (Lean) | Forward simulation and determinacy |
| Robust Safety via Semantic Back-Translation (POPL 2026) | Rec → Cap hardening compiler | verified (Rocq) | Robust safety via DimSum |
| Vellvm 3.0 | LLVM IR semantics in Rocq | verified (Rocq) | 3.0 and UB update; 328/363 UB assertions agree |
| CertiGC | Multi-generation C GC (VST/Rocq) | verified (Rocq/VST) | Mutable references; not yet linked to CertiRocq |
| WasmCert-Rocq v2.2.2 | Wasm 2.0 + subtyping + tail calls | verified (Rocq) | Parser unverified; no Wasm 3.0 GC |
| SpecTec | Wasm spec authoring DSL | tooling | Rocq and Mechanization backends merged Dec 2026 |
| Lean4Lean | Lean 4 kernel in Lean 4 | verified (Lean 4) | Kernel, not compiler |
| Kraken | x64/AArch64 assembly in Lean | framework | >100,000-instruction programs |
| Anthropic / Theorem | Compiled RISC-V binaries, OSS-Fuzz | verified (Rocq) | 123 libraries, 239 entry points, ~180M lines |
| JS regular expressions (POPL 2026) | ECMAScript RegExp semantics | verified (Rocq) | Distinguished paper; PikeVM proof |
| svcc (arXiv:2611.31674) | SystemVerilog → SystemC translation validation | validated | 45/50 designs proved; 600 conversions proved |

The baseline items the survey flagged as unverified are settled as follows: Brack is a CPP 2026 paper; "Verifying Compiler-Emitted WebAssembly in Lean" is the Talos paper (poster read, paper bot-walled); Dafny soundness bugs have specific issue titles; VeRA is a Firefox JIT range-analysis check by SMT (SafeJIT's table), not a verified register allocator; Vellvm and WasmCert-Rocq release notes were fetched; there is still no verified Lean 4 compiler.

## AI-assisted proof engineering in 2026

The raw document's §3.10 tabulates nine projects (CertiRocq, SafeJIT, Talos, Axon, CompCert4Lean, Anthropic/Theorem, CakeML commits, Lean4Lean commits, KaRaMeL commits). Its observations, marked `[inference]` there: the 2026 accounts put the bottleneck in **specifications**, not proof scripts ("Writing proofs is no longer the hard part. What remains is deciding what to prove"); the verification process caught wrong code or wrong assumptions in several accounts (three wrong λANF passes; a vacuous C-generator statement; SafeJIT's two trusted-model gaps; CertiGC's stale invariant; Lean4Lean's false axioms); and the effort figures are self-reported, counted differently and not independently replicated.

## Verified compilation to JavaScript, C++ or C#

No fetched 2025–2026 source reports a verified compiler whose target is JavaScript, C++ or C#, or whose source is JavaScript and whose translation is proved correct. The nearest items are the Dafny `--target:js` soundness report (#6647; a reporter claim on an unverified backend), the automated translation validation of a SystemVerilog-to-SystemC (C++) converter by `svcc` (validated; a hardware language, not JavaScript), Talos (Rust → Wasm) and SafeJIT (a verified engine for a JavaScript subset, safety only).

## Gaps and observations

1. The end-to-end theorem frontier moved in 2026, but each completion carries explicit caveats (hypotheses, excluded routes, unconnected GC proof, small source languages).
2. The new pattern is verification **inside the binary-level proof** (SafeJIT, Talos, CompCert4Lean, Kraken, Anthropic/Theorem); the cost is that the Sail models, process model, binary decoder and ELF loader become the trusted base — two SafeJIT bugs survived the proof inside optimistic model assumptions.
3. Garbage-collector verification advanced but remains separate from compiler theorems; no verified GC or runtime for JavaScript object semantics was found.
4. Wasm 3.0 is ahead of its mechanisation: no fetched source mechanises Wasm GC instructions, threads or the relaxed memory model.
5. Soundness bugs in unverified backends are still reported, including for a JavaScript target.
6. LLM agents are now part of the verified-compilation record; humans remain on specification, statements, trusted-base review and "what to prove".
7. Every 2026 result states a trust boundary; the wiki should quote each theorem with its hypotheses.
8. Reuse of verified backends remains the economical pattern (Brack and the Dafny subset to CakeML; CertiRocq with CompCert; CertiGC for CertiRocq; SafeJIT on lean-sail/ArchSem).
9. **What the evidence supports about a JavaScript-to-C++/C# converter** `[inference]`: nothing changes the baseline conclusion. Reusable pieces: verified backends to machine code (CakeML, CompCert, CertiRocq's Wasm backend), verified target semantics for Wasm (WasmCert-Rocq, Talos's Lean semantics), Vellvm for LLVM IR, the CertiGC collector pattern, SafeJIT's Sail-to-Lean and Iris-Lean methodology, Kraken for assembly, and translation-validation examples (svcc, DeCompCert). Missing: a mechanised ECMAScript semantics for a converter's input, a verified or validated ECMAScript-to-C++/C# refinement contract, any mechanised C++ or C# semantics, a verified C++ or C# compiler, a verified JavaScript-object runtime, and a verified treatment of Wasm GC. The ladder (tested → per-rule translation validation → verified validator per rule → verified subset compiler) is unchanged.
10. **Project claims to label carefully**: CertiRocq's LLM effort figures; SafeJIT's "first such theorem" claim and cost totals; Talos's conformance count and agent-run figures; CompCert4Lean's 4,908 obligations; Axon's "fully machine checked" claim (abstract only); Anthropic/Theorem's counts; Dafny issue titles; the SpecTec merge titles (contents unread).

## Related pages

- [Verified compilers beyond CompCert](verified-compilers.md) · [CompCert](compcert.md) · [Translation validation and certifying compilation](translation-validation.md)
- [JavaScript formal semantics](javascript-formal-semantics.md) · [WebAssembly and machine code in formal verification](wasm-and-machine-code.md)
- [Verified source-to-source translation, 2024–2026](verified-source-to-source-latest.md) · [Formal methods in JavaScript engines and JIT compilers](javascript-engines-and-jit-verification.md) · [Verified runtimes and garbage collection](verified-runtimes-and-gc.md)
- [LLM-assisted translation, validation and proof writing](llm-assisted-translation-and-verification.md) · [Mechanised semantics for C++, C#, Java and the JVM/CLR](cpp-csharp-java-formal-semantics.md)
- [Formal assurance levels](../concepts/formal-assurance-levels.md) · [The trusted computing base of a verified compiler](../concepts/compiler-trust-base.md) · [Mechanised semantics](../concepts/mechanised-semantics.md)
- [Formal verification for a JavaScript-to-C++/C# converter](../analyses/formal-verification-for-js-converters.md)

## Sources

- [raw/formal-verification/latest-verified-compilers-2026.md](../../raw/formal-verification/latest-verified-compilers-2026.md) — §1 summary, §2 landscape tables, §3.1–3.12 per-topic detail, §4 gaps and observations, §5 sources, §6 unverified.

## Unverified

- **Talos paper not read**: the OpenReview PDF was bot-walled; its details come from the poster PDF, the project blog and the repository README.
- **Axon's source and target languages** are not stated in the fetched abstract; full text not read.
- **CompCert4Lean** and **Anthropic/Theorem** figures are the authors' claims; no artefact was fetched.
- **The CertiRocq pipeline-wiki discrepancy is recorded, not resolved**: the wiki marks the direct ANF translation and both C generators "Proof underway" while the 2026-12-04 blog says the end-to-end theorem covers the ANF route with verified passes only and calls the wiki out of date; the development itself was not inspected.
- **Dafny issue #6647**: title and opened state only; resolution not checked.
- **SpecTec's "Rocq backend" and "Mechanization backend"**: merged pull-request titles only; what they generate and whether it is validated was not read.
- **ICFP 2026 and OOPSLA 2026 programmes** were only partially swept; other papers may exist.
- **VeRA** was seen only through SafeJIT's related-work table (Firefox JIT range analysis, SMT); the VeRA paper was not fetched.
- Negative findings are "not found in the sources fetched", not proofs of absence; the Google SERP rung was intermittently rate-limited.
