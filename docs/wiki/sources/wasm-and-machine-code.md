---
title: WebAssembly and machine code in formal verification
type: source
summary: 24 table entries — WasmCert-Rocq, WasmRef-Isabelle, Iris-Wasm, VeriISLE, Whisk, Sail, Islaris, seL4's binary step and others; what a verified chain to Wasm or machine code covers, where its trust base ends, and what a JavaScript converter could reuse.
tags: [wasm, aot, converters, engine]
sources: [raw/formal-verification/wasm-and-machine-code.md]
updated: 2026-12-20
---

# WebAssembly and machine code in formal verification

Covers the two ends of a verified compilation chain that are not source languages: WebAssembly as a target and as a mechanised semantics, and machine code as the thing a verified compiler must end at. The raw document has six sections.

The document uses three labels: **verified** (machine-checked proof in a proof assistant), **validated** (a checker runs on each result) and **tested** (fuzzing or test suites only).

## What was found

The WebAssembly table has 11 entries and the machine-code table has 13.

| Work | What it is | Label | Status (2026-12-20) |
|---|---|---|---|
| WasmCert-Rocq (formerly WasmCert-Coq) | Rocq mechanisation of Wasm 2.0 plus subtyping and tail calls, with a verified interpreter (WasmRef-Rocq) | Verified | Active; last commit 2026-12-17 |
| WasmCert-Isabelle, WasmRef-Isabelle | Isabelle/HOL mechanisation of Wasm 1.0 and a verified interpreter | Verified | Papers 2021 and 2023 |
| Iris-Wasm | Program logic for Wasm programs (PLDI 2023) | Verified | Paper |
| SpecTec | A single normative source for the Wasm specification, reference implementation and mechanisations | Tooling, not a proof | PLDI 2024 |
| KWasm | Wasm semantics in the K framework | Executable semantics; no theorem stated | Project claims "production-ready" |
| VeriISLE | SMT-based verifier for Cranelift's ISLE instruction-selection rules (cvc5, Z3) | Validated per rule chain; solver and hand-written specs trusted | "In-development"; runs in wasmtime CI |
| Islaris | Verification of Armv8-A and RISC-V machine code against Sail ISA semantics (PLDI 2022) | Verified logic; ISA model and solver trusted | Paper |
| CertiRocq | Verified compiler from Gallina to Wasm and to Clight | Pipeline wiki marks Wasm codegen verified and C codegen "proof underway", whereas the 2026-12-04 blog merges the end-to-end C theorem (`CertiRocq_C_correct`) | Active |
| Whisk | Self-certifying Wasm-to-Wasm optimizing compiler; each pass emits a certificate checked by an independent validator | Validated; the validator is trusted, not verified | Repository exists |
| w2c2; wasm2c | Wasm-to-C translators | w2c2 README reports testing with the WebAssembly spec test suite; wasm2c README makes no verification or test-suite claim and relies on C-compiler flags | Repositories current |
| Sail, Isla | ISA specification language and its symbolic execution engine | Authoritative models; validated tools | — |
| riscv-coq, riscv-formal | Coq RISC-V specification; hardware model checking against the Spike simulator | Models and model checking | — |
| seL4 binary verification | C-to-binary correctness for the seL4 kernel | Verified in supported configurations | Current |
| bedrock2, Rupicola | Coq-verified low-level language and compiler; relational compilation from Gallina | Verified | Work in progress |
| Vale | Verified assembly language (Dafny, F*) | Verified | Repository exists |
| Jasmin | Language and compiler for high-assurance cryptography | Verification method not stated on the fetched page | Repository exists |
| CompCert, Cerberus | See [CompCert](compcert.md); executable C semantics | Verified compiler; executable semantics | — |

## What the verified WebAssembly side covers, and what it does not

**Covered.** The core Wasm 2.0 semantics plus subtyping and tail calls in WasmCert-Rocq, with a verified interpreter, a sound and complete type checker, type safety and soundness of instantiation. The Wasm 1.0 Isabelle/HOL mechanisation and WasmRef-Isabelle, used as a fuzzing oracle for Wasmtime. A program logic. A self-certifying optimizer. A verified Gallina-to-Wasm back end.

**Not covered.**

- **Wasm GC instructions.** Only subtyping from the GC proposals is mechanised, yet GC is in Wasm 3.0 and is the object model that JS² and Jawsm rely on.
- **SIMD** uses opaque opcodes.
- **Threads and the relaxed memory model**: no mechanisation found.
- **The binary parser** is unverified.
- **The Component Model, WASI and host imports** are outside the core specification, and no mechanised semantics was found for them.
- **The specification has moved on.** The fetched core specification is version 3.0 (2026-12-11); WasmCert-Rocq covers 2.0 plus additions.

## Where the trust base ends

| Layer | What is trusted |
|---|---|
| WasmCert-Rocq | The Rocq kernel and the unverified binary parser |
| VeriISLE | Hand-written specs, specs derived from Arm's ASL, and the SMT solvers |
| Islaris | The Coq/Iris logic is machine-checked; Isla's symbolic execution and the SMT solver carry the instruction semantics |
| Whisk | The proof validator and the SMT solvers |
| seL4 binary step | Isabelle/HOL and HOL4; Z3 and SONOLAR "do not provide the same level of assurance"; about 340 lines of ARM assembly, about 1,200 lines of boot code, hardware, caches and TLB, DMA, side channels |
| CompCert | The Coq kernel, the unverified C front end, and whatever sits below the assembly semantics |

The recurring pattern is a proof-assistant core surrounded by SMT-based automated layers and hand-written specification text.

## JavaScript engines: round-1 search versus 2026 deep dive

In this round-1 pass (where the search provider was rate-limited), no fetched source reported formal verification or validators for production JavaScript engines. The subsequent 2026 deep dive ([JavaScript engines and JIT compilers](javascript-engines-and-jit-verification.md)) identified component-level unverified validators — **TurboTV** (ICSE 2024) and **Optimuzz** (PLDI 2025) for V8's TurboFan, and **VeRA** (PLDI 2020) and **Icarus** (SOSP 2024) for SpiderMonkey — plus **SafeJIT** (2026, Lean 4 binary safety for a small research JS-subset engine). Still, no formal work was found for V8's Turboshaft or Maglev, SpiderMonkey's IonMonkey or Warp, JavaScriptCore's DFG/B3/FTL, or Hermes / Static Hermes, and no production engine has a whole-engine proof.

## What a JavaScript converter could reuse

This is §4.5 of the raw document and is the researcher's own reasoning, marked `[inference]` there.

| Result | Use for a converter | Caveat |
|---|---|---|
| WasmCert-Rocq | A mechanised target semantics to state a JavaScript-to-Wasm theorem against; a verified type checker; a reference interpreter | Wasm 2.0 only; no GC instructions; parser unverified |
| WasmRef-Isabelle | Differential testing of a converter's output against a verified interpreter | Testing, not a proof of the converter |
| CertiRocq's Wasm back end | A converter could target its verified ANF intermediate language instead of Wasm directly | Needs a verified JavaScript-to-ANF translation, which does not exist |
| CompCert | A JavaScript-to-C converter that emits CompCert C gets a verified C-to-assembly step | The JavaScript-to-C translation stays unverified; no equivalent for C++ or C# |
| VeriISLE's method | Checking lowering rules one chain at a time with SMT | Not a whole-compiler proof |
| Whisk's pattern | Translation validation for Wasm-to-Wasm passes | The validator is trusted, not verified |
| Islaris, Sail, seL4's binary step | Getting a proof down to machine code against an authoritative ISA model | Demonstrated on small kernels, not on a language runtime |

**What does not transfer.** No converter among those surveyed (Javy, ComponentizeJS, JS², Jawsm, Static Hermes, Porffor, scriptc, Perry, ts2c and the rest) is verified. JavaScript's own semantics is unmechanised in this chain. Wasm GC, threads and the Component Model have no mechanised semantics, and the engines' Wasm-to-machine-code compilers are unverified, so a verified JavaScript-to-Wasm compiler would still run on an unverified engine.

## Related pages

- [JavaScript to WebAssembly](js-to-wasm.md) · [CompCert](compcert.md) · [Verified compilers beyond CompCert](verified-compilers.md) · [JavaScript formal semantics](javascript-formal-semantics.md)
- [AOT compilers](../concepts/aot-compilers.md) · [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md)
- [JavaScript to C++ and C#: the conversion path](../analyses/js-to-cpp-csharp-path.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)

## Sources

- [raw/formal-verification/wasm-and-machine-code.md](../../raw/formal-verification/wasm-and-machine-code.md) — §1 summary, §2 landscape tables, §3.1–3.15 per-project detail, §4 gaps, §6 unverified.

## Unverified

- Nothing was built or run. Twenty-six pages were fetched; five fetches failed, including the ACM pages for Islaris and the two VeriISLE papers.
- **The search channel was degraded** (the Google provider was rate-limited or unavailable for many queries, because six agents shared the bridge). Several "not confirmed" items below are search failures, not negative findings.
- **Not confirmed**: a paper titled "Repairing and Mechanising the WebAssembly Specification"; "A Verified Operational Semantics for WebAssembly"; the Isabelle/HOL formalisation by Stievenart and Fink; CertiWasm; ConCert and Cobalt; Ducker and certified decompilation; the HOL4 x86-64 and ARM models; Lean 4 compiler verification; Ironclad and VAMOS; K's C semantics and KCC; which bugs VeriISLE has found; Jasmin's verification method; CompCert's per-target assembly semantics; any WebAssembly determinism profile; any mechanisation of Wasm GC instructions, threads, the Component Model or WASI.
- **Project claims**: VeriISLE's reported sweep (5,134 of 5,134 rule chains passed on AArch64); KWasm's "mature and production-ready"; seL4's "no functional correctness defects in verified code since 2009"; WasmRef-Isabelle's adoption as a Wasmtime fuzzing oracle.
