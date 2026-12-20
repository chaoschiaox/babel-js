# WebAssembly and machine code in formal verification: mechanised Wasm semantics, verified Wasm tooling, and the machine-code end of a verified chain

*Research snapshot: 2026-12-20. Labels used throughout: **verified** = machine-checked proof in a proof assistant; **validated** = a checker is run on each result (the checker's own status is stated where known); **tested** = fuzzing or test suites only. Project claims are attributed as such. My own reasoning is marked **[inference]**; anything I looked for and could not confirm from a fetched source is in §6 as **[unverified]**. Every URL in §5 was fetched on 2026-12-20; tags of the form [S#] refer to that table.*

---

## 1. Summary

- **WebAssembly has two verified mechanised specifications, and the one in Rocq is actively maintained.** **WasmCert-Rocq** (formerly WasmCert-Coq; Bodin, Gardner, Pichon, Watt, Rao, 2019–2026) mechanises **Wasm 2.0 plus subtyping (from the future funcref/GC proposals) and tail calls**; its listed results include soundness of the verified interpreter WasmRef-Rocq with respect to the WasmCert-Rocq semantics, type safety, soundness and completeness of the type checker, soundness of module instantiation, and numerics built on CompCert's [S1]. Its binary parser is explicitly **unverified**, and SIMD execution uses opaque opcodes plus the reference implementation's evaluation functions [S1]. The repository is active (last commit 2026-12-17, "Changelog for version v2.2.2"; moved from Coq tooling to Rocq ≥ 9.2 on 2026-11-28) [S2]. The Wasm 1.0 mechanisation was published as "Two Mechanisations of WebAssembly 1.0" (FM 2021: WasmCert-Coq and WasmCert-Isabelle) [S1][S3], preceded by "Mechanising and Verifying the WebAssembly Specification" (CPP 2018) [S3].
- **The Isabelle/HOL side is the source of the "industrial fuzzing oracle".** "WasmRef-Isabelle: A Verified Monadic Interpreter and Industrial Fuzzing Oracle for WebAssembly" (Watt, Trela, Lammich, Märkl, PLDI 2023) [S3]; Watt's page states it "has seen adoption as a fuzzing oracle for the widely-used wasmtime WebAssembly engine" [S3].
- **Two program-logic and specification-tooling lines exist on top of the semantics**: **Iris-Wasm** (PLDI 2023, "Robust and Modular Verification of WebAssembly Programs"; the WasmCert repository keeps an Iris branch migrated from the PLDI'23 artefact) [S1][S3], and **SpecTec** (PLDI 2024), whose stated goal is a single normative source generating specification documents, reference implementations and mechanisations [S3].
- **KWasm** is a WebAssembly semantics in the **K framework**, described by its README as "a mature and production-ready semantics for WebAssembly, actively developed and maintained since 2019", with an LLVM backend for concrete execution and a Haskell/Z3 backend for symbolic reasoning and proofs [S10]. It is an executable semantics with a proof workflow, not a proof-assistant development; the README states no verified theorems.
- **Verified or validated tooling around Wasm is real but narrow.** **VeriISLE** is an SMT-based verifier (cvc5 and Z3) for Cranelift's ISLE instruction-selection and mid-end rules, with AArch64 specifications derived from Arm's ASL via ASLp; it reports a full mid-end sweep with 0 failures, and x86-64 coverage is partial [S4]. It is machine-checked per rule chain by an SMT solver, not a proof-assistant proof; the hand-written specs and the solver are trusted. **Islaris** (PLDI 2022) verifies **Armv8-A and RISC-V machine code** — not WebAssembly — against Sail ISA semantics, combining Iris/Coq with the Isla symbolic executor [S5][S6]. **Whisk** is a self-certifying Wasm-to-Wasm optimizing compiler: each pass emits a certificate checked by an independent validator using Z3/CVC4, so only the validator is trusted [S20]. **CertiRocq (formerly CertiCoq)** compiles Gallina to **WebAssembly** and to Clight; its wiki marks the WebAssembly code-generation step **verified** and the C code-generation steps "Proof underway" [S11][S12]. **w2c2** and wabt's **wasm2c** translate Wasm to C and are tested against the Wasm specification test suite; neither claims verification [S25].
- **A "CertiWasm" project, an Isabelle/HOL formalisation by Stievenart and Fink, and translation-validation work for Wasm beyond Whisk were not confirmed** from any fetched source (see §6). No fetched source reports formal verification of Wasmtime's Winch, Wasmi, V8's or JavaScriptCore's Wasm compilers.
- **What the WebAssembly specification itself says about being a compilation target**: the fetched introduction to **version 3.0 (2026-12-11)** calls Wasm a "safe, portable, low-level code format", a "virtual instruction set architecture (virtual ISA)", "validated and execut[ing] in a memory-safe, sandboxed environment", able to be "decoded, validated, and compiled in a fast single pass, equally with either just-in-time (JIT) or ahead-of-time (AOT) compilation", with "no ambient access" to the environment except through embedder-provided imports; the core document explicitly "does not define how WebAssembly programs can interact with a specific environment" [S13]. The fetched page does not use the word "determinism" (§6).
- **Machine-code semantics**: **Sail** is the centre of gravity — a language for ISA semantics with Arm-A models (Armv9.4-A, v9.3-A, v8.5-A) translated from Arm's internal ASL, a RISC-V model "adopted by the RISC-V Foundation", an x86 model translated from ACL2's X86isa and others; it generates C and OCaml emulators and Coq, Isabelle or HOL4 theorem-prover definitions, and feeds Isla and the RMEM tools; a SystemVerilog back end is "in progress" [S6]. **Isla** is a Rust symbolic execution engine for Sail, including `isla-axiomatic` for relaxed-memory litmus tests against `cat` models [S8]. **riscv-coq** is a Coq RISC-V specification (RV32I/RV64I with A and M) generated from Haskell via hs-to-coq, used as a dependency by bedrock2 [S16]. **riscv-formal** is a hardware-verification framework for RISC-V processors (RVFI interface, SymbiYosys), validating ISA models against the Spike simulator [S17]. **Vale** is a verified assembly language verified with Dafny and F*, supporting x86, x64 and ARM [S18]. **Jasmin** is a language and compiler for high-assurance cryptography; the fetched repository page does not describe its verification method or target ISAs [S19].
- **Verifying machine code**: **seL4**'s proof stack includes **binary correctness** — "in the configurations that support this property, the binary machine code running on the processor correctly implements the behaviour of the C code assumed in the functional correctness proof" [S23]. Per the assumptions page, from C to binary seL4 uses "SONOLAR, Z3, Isabelle/HOL, and HOL4", and "we do not need to trust the compiler and linker any more on architectures that are supported by our binary verification"; remaining assumptions include about 340 lines of ARM assembly, about 1,200 lines of boot code, hardware, cache/TLB management, DMA and (for confidentiality) side channels [S24]. **bedrock2** is "a work-in-progress language and compiler for verified low-level programming" and **Rupicola** (PLDI 2022) is a Coq relational-compilation toolkit from functional programs to imperative (Bedrock2) code [S21][S22][S16]. Details of the HOL4 x86-64/ARM models, Ducker (certified decompilation) and Lean 4 compiler verification were not confirmed (§6).
- **The C chain**: **CompCert** gives "a mathematical, machine-checked proof that the generated executable code behaves exactly as prescribed by the semantics of the source program" for "almost all of the C language (ISO C 2011)" on ARM, PowerPC, RISC-V and x86; the latest release on the fetched page is 3.18 (08/2026), and a 2023 news item refers to "the unverified C front-end" [S14]. **Cerberus** is an executable C semantics (with a BMC mode and the CN backend), not a proof-assistant development; a 2013–14 MPhil dissertation built a "certifying translation validator for simple C programs" against Cerberus and Vellvm [S15]. K's C semantics and KCC could not be confirmed (§6).
- **JavaScript engines' native code generation**: I found **no fetched source** reporting formal verification, verified IR semantics, validators or translation validation for V8 (TurboFan/Turboshaft/Maglev), SpiderMonkey (Ion/Warp), JavaScriptCore (DFG/B3/FTL), Hermes's bytecode or Static Hermes's native code. The search provider's Google SERP rung was rate-limited or unavailable for these queries (§3.14, §6); this is an absence of evidence, not evidence of absence.
- **Relevance to JavaScript-to-C++/C# or JavaScript-to-Wasm converters** is analysed in §4.5 as **[inference]**: the reusable parts are the mechanised target semantics (WasmCert-Rocq, WasmRef-Isabelle), the target-side verified compilers (CertiRocq's Wasm backend; CompCert for a C route) and the verification methodology (per-rule SMT checks with authoritative ISA specs, self-certifying passes); the parts that do not transfer are the verified guarantees themselves, because none of the existing JS→Wasm or JS→C/C++ converters is verified, JavaScript's dynamic typing, GC and event loop have no verified end-to-end treatment, and WasmCert-Rocq does not yet mechanise Wasm GC, threads or the component model.

---

## 2. Landscape tables

### 2.1 WebAssembly-side work

| Work | Kind | Method / proof assistant | What is established (as stated by the source) | Status as of 2026-12-20 (from fetched sources) | Ref |
|---|---|---|---|---|---|
| **WasmCert-Rocq** (formerly WasmCert-Coq) + **WasmRef-Rocq** | Mechanised semantics and verified interpreter | Rocq (Coq) | Wasm 2.0 + subtyping (from future funcref/GC proposals) + tail call; interpreter soundness w.r.t. semantics; type safety; type-checker soundness and completeness; instantiation soundness; numerics via CompCert; binary parser **unverified**; SIMD via opaque opcodes | Active; last commit 2026-12-17; v2.2.2 changelog; Rocq ≥ 9.2 since 2026-11-28 | S1, S2 |
| **WasmCert-Isabelle / WasmRef-Isabelle** | Mechanised Wasm 1.0 semantics (Isabelle/HOL); verified monadic interpreter | Isabelle/HOL | FM 2021 "Two Mechanisations of WebAssembly 1.0"; PLDI 2023 "WasmRef-Isabelle: A Verified Monadic Interpreter and Industrial Fuzzing Oracle for WebAssembly" | Papers 2021 and 2023; repository activity not checked | S1, S3 |
| **Iris-Wasm** | Program logic for Wasm programs | Iris/Coq | PLDI 2023 "Robust and Modular Verification of WebAssembly Programs" | Paper 2023; WasmCert keeps an Iris branch | S1, S3 |
| **SpecTec** | DSL/toolchain for the Wasm specification | Not a proof assistant | Stated goal: single normative source generating spec documents, reference implementations and mechanisations | PLDI 2024; arXiv preprint 2023 | S3 |
| **KWasm** | Wasm semantics in K | K framework; LLVM backend (execution), Haskell backend + Z3 (proofs) | Executable semantics; symbolic proofs via K's Haskell backend; no verified theorems stated | README: "actively developed and maintained since 2019" (project claim); last activity not checked | S10 |
| **VeriISLE** | SMT-based verifier for Cranelift ISLE rules | cvc5 and Z3; AArch64 specs derived from Arm ASL via ASLp | Per-rule-chain verification of instruction selection and mid-end `simplify` rules; reported sweep 5134/5134 passed, 0 failed, 0 unknown (project's own run) | "In-development"; CI job in the wasmtime repository | S4 |
| **Islaris** | Verification of machine code against authoritative ISA semantics | Iris/Coq separation logic + Isla SMT symbolic execution | Armv8-A and RISC-V machine code (pKVM hypervisor exception vectors, unaligned access faults, MMIO, compiled C with inline assembly and function pointers) — **not WebAssembly** | PLDI 2022; repository exists | S5, S6, S9 |
| **CertiRocq (CertiCoq)** | Verified compiler Gallina → Wasm and Gallina → Clight | Rocq | WebAssembly code generation marked **verified**; ANF pipeline verified; C code generation "Proof underway" | certicoq.org current; pipeline wiki | S11, S12 |
| **Whisk** | Self-certifying Wasm-to-Wasm optimizing compiler | OCaml; certificates checked by validator using Z3/CVC4 | Each pass emits a proof checked by an independent validator; only the validator is trusted | Repository exists; activity not checked | S20 |
| **w2c2**; wabt's **wasm2c** | Wasm → C translators | None claimed; tested | "Translates WebAssembly modules to portable C", inspired by wabt's wasm2c; supports Wasm 2.0 + extended const + threads/atomics; tested with the spec test suite | Repository current | S25 |
| **Sandboxed API (SAPI)** | Sandboxing framework for C/C++ libraries | None claimed | Builds on Google's Sandbox2; not a Wasm tool | Repository current | S26 |

### 2.2 Machine-code-side and C-chain work

| Work | Kind | Method / proof assistant | What is established (as stated by the source) | Status as of 2026-12-20 (from fetched sources) | Ref |
|---|---|---|---|---|---|
| **Sail** | ISA specification language | Generates C/OCaml emulators, Coq/Isabelle/HOL4 definitions, Isla IR, docs; SystemVerilog in progress | Arm-A (v9.4-A, v9.3-A, v8.5-A from ASL), RISC-V (adopted by the RISC-V Foundation), CHERI-RISC-V, Morello, CHERIoT, MIPS, x86 from ACL2 X86isa, legacy POWER/x86 fragments | Activity not checked | S6, S7 |
| **Isla** | Symbolic execution engine for Sail | Rust; Z3; SMT | `isla-axiomatic`: relaxed-memory behaviour of Armv8-A and RISC-V against axiomatic `cat` models; test generation; opcode summaries | Activity not checked | S8 |
| **riscv-coq** | RISC-V specification in Coq | Coq (generated from Haskell via hs-to-coq) | RV32I and RV64I with any combination of A and M; dependency of bedrock2 | Repository exists | S16 |
| **riscv-formal** | Formal verification framework for RISC-V processors | SymbiYosys model checking; RVFI interface | Processor checks; ISA models verified against the Spike ISA simulator models (stated focus) | "Work in progress" | S17 |
| **seL4 binary verification** | C-to-binary correctness | Isabelle/HOL plus (C to binary) SONOLAR, Z3, Isabelle/HOL, HOL4 | "Binary correctness" on configurations that support it; compiler and linker no longer trusted there | Current seL4 site | S23, S24 |
| **bedrock2** | Low-level programming language and compiler | Coq | "A work-in-progress language and compiler for verified low-level programming" | Repository exists | S21 |
| **Rupicola** | Relational-compilation toolkit | Coq | Translates functional (Gallina) programs into imperative (Bedrock2) code; PLDI 2022 | Repository exists | S22 |
| **Vale** | Verified assembly language | Dafny and F* | Verified high-performance assembly (cryptography); x86, x64, ARM; Windows, Mac, Linux | Repository exists | S18 |
| **Jasmin** | Language and compiler for high-assurance cryptography | Not stated on fetched page | — | Repository exists | S19 |
| **CompCert** | Verified C compiler | Coq/Rocq | Machine-checked proof; "almost all of the C language (ISO C 2011)"; ARM, PowerPC, RISC-V, x86; unverified C front-end noted in 3.13 news | 3.18 (08/2026) | S14 |
| **Cerberus** | Executable C semantics | Lem/OCaml; CN backend; Cerberus-BMC | Executable and explorable C semantics; C11 concurrency semantics; a past certifying translation validator for simple Clang programs | Repository exists | S15 |
| **KWasm** (cross-ref) | See 2.1 | K | — | — | S10 |
| **VeriISLE / Islaris / Whisk** (cross-ref) | See 2.1 | — | — | — | S4, S5, S20 |

---

## 3. Per-project detail

### 3.1 WasmCert-Rocq (formerly WasmCert-Coq): the Rocq mechanisation of WebAssembly

**What it is.** "A WebAssembly (aka Wasm) formalisation in Rocq, based on the official specification" [S1]. The repository URL `WasmCert/WasmCert-Coq` now redirects to `WasmCert/WasmCert-Rocq`; the copyright line is "M. Bodin, P. Gardner, J. Pichon, C. Watt, X. Rao 2019–2026" [S1].

**Version coverage.** "The current project formalises Wasm version 2.0 with the following additions: Subtyping systems (from the future funcref/GC extension proposals); Tail-call" [S1]. SIMD is not modelled instruction by instruction: "SIMD execution is implemented via the corresponding evaluation functions in the reference implementations. The Rocq mechanisation uses opaque opcodes (from the binary format) for parsing the SIMD instructions and handling their execution" [S1]. No mechanisation of Wasm GC instructions, threads or the relaxed memory model appears in the fetched README; "subtyping systems (from the future funcref/GC extension proposals)" is the only reference to GC [S1].

**What is proved (as listed by the repository).** "In Publication" items: core definitions of WasmCert-Rocq and WasmRef-Rocq; "Soundness results for WasmRef-Rocq (interpreter) with respect to WasmCert-Rocq"; "Type safety results for Wasm typing system"; "Soundness and completeness results for the type checker with respect to the typing system"; "Implementing Wasm numerics (via CompCert numerics)"; "Soundness results for module instantiation"; "Proof carrying interpreter deriving progress"; "Interpreter with optimised context representations" [S1]. "Merged" items: "Updates for Wasm 2.0 + subtyping systems + tail-call"; "Validate WasmRef-Rocq (conformance tests)" [S1]. These are **verified** results (machine-checked in Rocq) except where they describe test-suite validation.

**Relation to the official specification and reference interpreter.** The mechanisation is "based on the official specification"; the old Wasm 1.0 formalisation was published at FM'21 ("Two Mechanisations of WebAssembly 1.0", DOI 10.1007/978-3-030-90870-6_4) [S1]. The verified interpreter WasmRef-Rocq is validated against the official test suite, included as a submodule: "The interpreter is expected to pass all the core tests; the conformance suite is run as part of CI" (project claim); the README notes that "tail-call is not part of the standard yet and is therefore not tested" [S1].

**Trusted/unverified parts.** The binary parser: "experimental work on a parser for the binary format which is currently unverified. As the parser forms a part of the extracted interpreter, any error in the parser would result in the interpreter reporting `syntax error` for some valid Wasm binaries" [S1].

**Program logic.** The repository contains "a mechanised Wasm program logic using the Iris framework" (an `iris-wasm-opam` branch), migrated from the artefact for the PLDI 2023 Iris-Wasm publication and now updated at `github.com/logsem/iriswasm` [S1].

**Activity (as of 2026-12-20).** The commit feed shows a changelog for version v2.2.2 merged 2026-12-17, and a commit "Move from Coq tooling to Rocq, raise Rocq >= 9.2 (#103)" on 2026-11-28; a December 2026 commit message mentions that CertiRocq's bootstrapped compiler uses the formalisation's computational definitions [S2]. A single commit ID `98c33ee…` heads the feed, dated 2026-12-17 [S2].

### 3.2 The Isabelle/HOL mechanisations: WasmCert-Isabelle and WasmRef-Isabelle

- **WasmCert-Isabelle** was the Isabelle/HOL half of "Two Mechanisations of WebAssembly 1.0" (FM 2021; Watt, Rao, Pichon-Pharabod, Bodin, Gardner) [S1][S3]. The 2021 paper is described by a search snippet as presenting "two mechanised specifications of Wasm 1.0: WasmCert-Isabelle, written in the Isabelle/HOL theorem prover, and WasmCert-Coq, in the Coq theorem prover" (snippet, not a fetched page).
- **WasmRef-Isabelle: A Verified Monadic Interpreter and Industrial Fuzzing Oracle for WebAssembly** — Conrad Watt, Maja Trela, Peter Lammich, Florian Märkl, PLDI 2023, DOI 10.1145/3591224 [S3]. Watt's project page says: "WasmRef-Isabelle, a verified WebAssembly interpreter, has seen adoption as a fuzzing oracle for the widely-used wasmtime WebAssembly engine" [S3]. This is a **verified** interpreter (Isabelle/HOL) whose stated use is differential testing of a production engine, i.e. the mechanised semantics serves as an oracle for the unverified implementation.
- An "Isabelle/HOL formalisation by Stievenart and Fink" and a "verified sequentialiser" attributed to it could **not** be confirmed from any fetched source (§6); the Isabelle/HOL WebAssembly developments confirmed here are WasmCert-Isabelle and WasmRef-Isabelle.

### 3.3 Iris-Wasm and program logics for Wasm

- **Iris-Wasm: Robust and Modular Verification of WebAssembly Programs** — Xiaojia Rao, Aïna Linn Georges, Maxime Legoupil, Conrad Watt, Jean Pichon-Pharabod, Philippa Gardner, Lars Birkedal; PLDI 2023, DOI 10.1145/3591265 [S3]. This is a **verified** program logic (in Coq with the Iris framework) for reasoning about Wasm programs, not a mechanisation of the language semantics [S1][S3].
- Earlier program-logic work listed on Watt's page: "A Program Logic for First-Order Encapsulated WebAssembly" (ECOOP 2019) [S3]; "MSWasm: Soundly Enforcing Memory-Safe Execution of Unsafe Code" (POPL 2023) [S3].
- The WasmCert repository's Iris branch is "migrated from an older build for the artefact submitted along with the Iris-Wasm publication at PLDI'23" [S1].

### 3.4 SpecTec: one source for spec, reference implementation and mechanisation

- **Bringing the WebAssembly Standard up to Speed with SpecTec** (Youn, Shin, Lee, Ryu, Breitner, Gardner, Lindley, Pretnar, Rao, Watt, Rossberg; PLDI 2024) and the earlier arXiv preprint **Wasm SpecTec: Engineering a Formal Language Standard** (arXiv 2311.07223, 2023) [S3].
- Watt's page: "SpecTec … is a domain-specific language and toolchain for WebAssembly specification. Our ultimate goal is that SpecTec will be a single, normative source of truth for the definition of WebAssembly which generates specification documents, reference implementations, and mechanisations" [S3].
- This is the route by which a mechanisation could stay in step with an expanding standard. It is engineering/tooling work, not itself a mechanised proof. The fetched material does not say which of the official spec, reference interpreter or mechanisations are generated today; treat the "ultimate goal" wording as a project goal [S3].

### 3.5 KWasm (K framework)

- **KWasm: Semantics of WebAssembly in K** is "a formal semantics of WebAssembly" repository; the README describes KWasm as "a mature and production-ready semantics for WebAssembly, actively developed and maintained since 2019" [S10].
- Structure: `wasm-data.md` (types, constructors, values), `numeric.md` (numeric operators), `wasm.md` (configuration and transition rules), plus a test harness; the reader is placed under `pykwasm/src/pykwasm/kdist/wasm-semantics/` [S10].
- Tooling: "There are two backends of K available, the LLVM backend for concrete execution, and the Haskell backend for symbolic reasoning and proofs"; proofs are run with `./kwasm prove` (examples given) and require Z3 4.8.15 [S10].
- **Label.** This is an executable operational semantics with a symbolic-proof workflow (SMT-backed via K's Haskell backend). The fetched README does not state any machine-checked theorem about Wasm, nor which Wasm version it covers; the claimed "production-ready" status is the project's own [S10]. It is therefore **not "verified"** in the sense used in this document.

### 3.6 VeriISLE: SMT-based verification of Cranelift's ISLE rules

**What it is.** "VeriISLE is an in-development SMT-based verifier for the ISLE language. It analyzes chains of ISLE rules, using a combination of hand-written specs and specifications derived from authoritative ISA semantics, such as ASL for the aarch64 backend" [S4]. ISLE is Cranelift's instruction-selection/lowering DSL (the VeriISLE README places it in the wasmtime repository under `cranelift/isle/veri`) [S4].

**Papers (per the README).** The README lists two academic papers [S4]:

- ASPLOS 2024: **Lightweight, Modular Verification for WebAssembly-to-Native Instruction Selection** — Alexa VanHattum, Monica Pardeshi, Chris Fallin, Adrian Sampson, Fraser Brown; DOI 10.1145/3617232.3624862. The README says this paper "described the overall verification strategy and more bugs this work prevented and/or reproduced".
- OOPSLA 2025: **Scaling Instruction-Selection Verification against Authoritative ISA Semantics** — Michael McLoughlin, Ashley Sheng, Chris Fallin, Bryan Parno, Fraser Brown, Alexa VanHattum; DOI 10.1145/3764383. The README says it describes "the automatic rule chaining, authoritative ISA specification derivations, and our current state modeling approach".

**How it works.** "To run the verifier you will need a backend SMT solver installed. The default configuration uses both cvc5 and z3: most expansions are checked with cvc5, while expansions tagged `solver_z3` (for example floating-point operations) are checked with z3" [S4]. AArch64 specifications are derived from "ARM's Machine Readable Specification in Architecture Specification Language (ASL)", using the ASLp tool from UQ-PAC to "distil down the original verbose specifications" [S4].

**Coverage reported by the README (project claims, its own runs).** For AArch64, `--default-excludes` skips vector operations and expensive division operations; on a 12-core M2 MacBook the default run "takes about a minute" (and the mid-end suite "about four minutes" with this result) [S4]:

```
Total expansions:    1331
In scope expansions: 1054
Type instantiations: 5148
Applicable:          5134
Verification passed: 5134
Verification failed: 0
Verification unknown: 0
```

- The **x86-64 backend** "does not currently have the same coverage, but you can still run the verifier on specific rules"; the README's example is an `x64` `iadd` rule that "should succeed in verifying 46 possible expansions" [S4].
- The **mid-end `opt` rules** (rewrites of CLIF values via the `simplify` term) are verified with the same tool; the soundness contract is `result == arg`, "relaxed to floating-point equivalence for NaN-producing rewrites" via a `relax_nan` state flag, with a documented caveat that the relaxation assumes float-typed results [S4].

**Status and label.** The verifier runs in wasmtime CI (an "ISLE verifier full check" job, with a shared SMT query cache) [S4]. It produces per-rule-chain checks discharged by SMT solvers; the hand-written specs and the solvers are trusted, and it is not a proof-assistant development. It is best described as **SMT-verified (automated), not "verified" in the strict proof-assistant sense**. The README says the earlier paper described bugs prevented or reproduced, but the ACM pages were bot-walled, so the specific bug list was not confirmed from a fetched source (§6) [S4].

**Other Cranelift/Wasmtime verification.** No other verification tool for Cranelift, Winch, Wasmtime, Wasmi, or the Wasm compilers in V8 and JavaScriptCore was found from fetched sources. The VeriISLE README is the only formal-verification artefact found inside the wasmtime repository [S4].

### 3.7 Islaris: machine code against authoritative Sail ISA semantics

**What it is.** "Islaris: Verification of Machine Code Against Authoritative ISA Semantics", PLDI 2022 [S5]. Authors (from the Sail README's bibliography): Michael Sammler, Angus Hammond, Rodolphe Lepigre, Brian Campbell, Jean Pichon-Pharabod, Derek Dreyer, Deepak Garg, Peter Sewell; DOI 10.1145/3519939.3523434 [S6].

**Targets — a correction to the brief.** Islaris verifies **Armv8-A and RISC-V machine code**, not WebAssembly; the PLDI abstract and the Sail README describe it only in those terms [S5][S6]. (The Sail README: "support interactive proof about sequential binary code, integrating the Isla symbolic evaluator and the Iris program logic in Islaris" [S6].)

**Method.** The abstract: "Islaris uses a novel combination of SMT-solver-based symbolic execution (the Isla symbolic executor) and automated reasoning in a foundational program logic (a new separation logic we derive using Iris in Coq)" [S5]. The motivation given is that earlier machine-code verifications used "hand-written assembly or machine-code semantics … that only cover a small part of the instruction set architecture (ISA)", whereas Sail models for Armv8-A and RISC-V are "comprehensive (complete enough to boot an operating system or hypervisor) and authoritative (automatically derived from the Arm internal model and validated against the Arm validation suite, and adopted as the official formal specification by RISC-V International, respectively)" [S5].

**What was verified (examples in the abstract).** Armv8-A and RISC-V machine code "exercising a wide range of systems features, including installing and calling exception vectors, parametric on a relocation address offset (from the production pKVM hypervisor); unaligned access faults; memory-mapped IO; and compiled C code using inline assembly and function pointers" [S5].

**Repository.** `rems-project/islaris`, described as "islaris coq infrastructure", with directories `theories`, `instructions`, `frontend`, `pkvm_handler`, `sail`, `sail-riscv`, `tools` [S9].

**Label.** The program logic is machine-checked in Coq; the instruction semantics come from Sail via Isla's SMT symbolic execution, so the ISA model and the SMT solver sit on the trusted/validated side. The Artifact was published (PLDI'22 artefact, per search snippet).

### 3.8 WebAssembly as a compilation target: what the specification says

From the introduction to the core specification, version 3.0 (2026-12-11) [S13]:

- Wasm is "a safe, portable, low-level code format designed for efficient execution and compact representation"; "At its core, WebAssembly is a virtual instruction set architecture (virtual ISA)" [S13].
- Design goals: "Fast, safe, and portable semantics"; "**Safe**: code is validated and executes in a memory-safe, sandboxed environment preventing data corruption or security breaches"; "**Well-defined**: fully and precisely defines valid programs and their behavior in a way that is easy to reason about informally and formally"; "**Language-independent**: does not privilege any particular language, programming model, or object model" [S13].
- Representation goals include: "**Efficient**: can be decoded, validated, and compiled in a fast single pass, equally with just-in-time (JIT) or ahead-of-time (AOT) compilation"; "**Compact**", "**Modular**", "**Streamable**", "**Parallelizable**" and "**Portable**" are also listed [S13].
- **Host embedding.** The core document "defines the instruction set, binary encoding, validation, and execution semantics, as well as a textual representation. It does not, however, define how WebAssembly programs can interact with a specific environment they execute in, nor how they are invoked from such an environment. Instead, this specification is complemented by additional documents defining interfaces to specific embedding environments" [S13]. "WebAssembly provides no ambient access to the computing environment … Any interaction with the environment, such as I/O, access to resources, or operating system calls, can only be performed by invoking functions provided by the embedder and imported into a WebAssembly module" [S13]. Because Wasm "is designed to be translated into machine code running directly on the host's hardware, it is potentially vulnerable to side channel attacks" — an embedder concern [S13].
- The fetched page defines safety and validation and "fully and precisely defines valid programs and their behavior", but it does **not** use the word "determinism"; its treatment of floating-point NaN behaviour and any deterministic-execution profile was not fetched (§6).

**Beyond the core semantics, a verified chain to Wasm would also need** (this list is **[inference]** built from the fetched material and the sibling raw document [raw/converters/js-to-wasm.md §4.4]):

1. **The validator and its soundness.** Wasm's safety argument rests on "code is validated and executes in a memory-safe, sandboxed environment" [S13]; WasmCert-Rocq proves its type checker sound and complete with respect to the typing system [S1], which is what makes a verified "validated-then-executed" story possible.
2. **Host imports and the embedder API**, which the core specification deliberately leaves to separate documents (§4.3 of the sibling raw document: WebAssembly JavaScript Interface, wasm-js-api-2) [S13].
3. **The Component Model and WASI**, which are separate from the core specification: the sibling raw document records that the Component Model is still listed as a Phase 1 proposal and that the component-model repository says "a formal spec and reference interpreter are future work"; WASI 0.1/0.2/0.3 previews sit on top of it [raw/converters/js-to-wasm.md §4.4]. No mechanised semantics of the Component Model or WASI was found in this research.
4. **The Wasm features the source language needs.** Wasm 3.0 (2026-12-11) includes tail calls, typed function references, GC, exception handling, memory64 and more (sibling raw document §4.1); the fetched WasmCert-Rocq README covers Wasm 2.0 + subtyping + tail call, with SIMD opaque and no GC instruction semantics [S1].
5. **The machine-code step**, if the Wasm module is itself compiled: this is the boundary where Islaris (machine code against Sail ISA models) or the seL4-style C-to-binary method would apply — neither was found applied to a Wasm engine's own compiler (§3.14).

### 3.9 Verified compilers targeting WebAssembly: CertiRocq (CertiCoq-Wasm)

- **CertiRocq (formerly CertiCoq)** is "a compiler for Gallina, the specification language of the Rocq Prover". "CertiRocq targets WebAssembly and Clight, a subset of the C language that can be compiled with any C compiler, including the CompCert verified compiler." "The goal of the CertiRocq project is to build an end-to-end verified compiler for Gallina" [S11]. It is MIT-licensed and part of DeepSpec; current members listed: Andrew Appel, Yannick Forster, Joomy Korkut, Zoe Paraskevopoulou, Kathrin Stark, Matthieu Sozeau [S11].
- **Verification status (per the project's own pipeline wiki)** [S12]:
  - Reification (Gallina → PCUIC): quoting function in the trusted computing base; translation to PCUIC verified.
  - Erasure (PCUIC → λbox): verified.
  - λbox → λboxMut, let-binding, ANF: CPS translation verified; "direct translation: Proof underway".
  - ANF pipeline (13 passes from 7 transformations: inlining, shrinking, uncurrying, lambda lifting, closure conversion, hoisting, dead parameter elimination): "Verified", with "an end-to-end compositional compiler correctness theorem".
  - C code generation (λANF^C → Clight): old and new generators both "Proof underway".
  - **WebAssembly code generation (λANF^C → Wasm): "Verified"; "Implementation and proof are inspired by the C-backend and described in [CPP'25]" (DOI 10.1145/3703595.3705879)** [S12].
- The project site says: "Large parts of the CertiRocq compiler have been verified whereas others are in the process of being verified" [S11].
- Recent publications listed: "A Verified Foreign Function Interface between Coq and C" (Korkut, Stark, Appel; POPL 2025, DOI 10.1145/3704860); "Machine-Generated, Machine-Checked Proofs for a Verified Compiler (Experience Report)" (Paraskevopoulou, ICFP 2026, DOI 10.1145/3828700); "Verification of a Generational Garbage Collector" (Wang, Stark, Appel; arXiv 2609.13186, December 2026); "AI-Assisted Completion of CertiGC Proofs: An Experience Report" (Wang; arXiv 2606.21167, June 2026) [S11].
- A CoqPL'24 talk titled "CertiCoq-Wasm: Verified compilation from Coq to WebAssembly" (Meier, Pichon-Pharabod, …) appeared in search results; the talk page itself was not fetched (§6).

**Other verified compilers targeting Wasm or planned to.** The fetched `compcert.org` page lists target architectures ARM, PowerPC, RISC-V and x86 (and recent news mentions x86-64, AArch64, RISC-V for PIC/PIE); no Wasm back end is mentioned [S14]. **ConCert** and **Cobalt** were not confirmed from a fetched source; search-result metadata shows "ConCert: A Smart Contract Certification Framework in Coq" (CPP'20, Annenkov, Botsch Nielsen, Spitters) and "Extracting Smart Contracts Tested and Verified in Coq" (CPP'21), but no fetched page states a Wasm target (§6). "CompCert via clang" was not confirmed as verified in any sense (§6).

### 3.10 Certifying and unverified Wasm-to-Wasm / Wasm-to-C tooling

- **Whisk** ("Whisk: A Self-Certifying Compilation Framework for WebAssembly") is "a compilation framework for WebAssembly designed to help write provably correct compilers", including `whisk`, "a WebAssembly-to-WebAssembly optimizing compiler written in this framework" [S20]. Its model: "every optimization pass is designed to produce a candidate proof of its own correctness. The proofs generated during a compilation run are checked automatically by an independent proof validator. If every proof is valid, so is the compilation. … Only the validator implementation must be trusted." A proof is "a relation between the states of the source and target programs of an optimization pass … also called a certificate or a witness"; the validator "uses external SMT solvers such as Z3 and CVC4" [S20]. **Label:** validated per pass by a certificate checker whose own implementation is trusted, not verified; the framework is written in OCaml and needs the standard Wasm reference interpreter (modified to expose functions) [S20]. This is the closest thing to translation validation for Wasm found in this research.
- **w2c2** "translates WebAssembly modules to portable C. Inspired by wabt's wasm2c" [S25]. Supported: "WebAssembly 2.0" plus extended constant expressions and threads/atomics; "Tested with the WebAssembly specification test suite"; "Written in (mostly) C89 and generates (mostly) C89" [S25]. No verification claim. wabt's **wasm2c** is the tool it cites as its inspiration; wasm2c's own README was not fetched, but nothing in the fetched w2c2 page claims verification [S25].
- **Sandboxed API (SAPI)** is Google's tool "to make sandboxing of C/C++ libraries less burdensome", built on Sandbox2; the fetched page makes no formal-verification claim and is not Wasm-specific [S26]. Whether "the Sandbox ABI" in the brief refers to this project or to something else was not confirmed (§6).
- **vWasm** ("Provably-Safe Multilingual Software Sandboxing using WebAssembly", Bosamiya et al.) appeared only as a search-result snippet; the paper page was not fetched (§6).

### 3.11 Sail and Isla: the machine-code semantics infrastructure

**Sail** is "a language for defining the instruction-set architecture (ISA) semantics of processors: the architectural specification of the behaviour of machine instructions … engineer-friendly … but more precisely defined" [S6]. It is "essentially a first-order imperative language, but with lightweight dependent typing for numeric types and bitvector lengths, which are automatically checked using the Z3 SMT solver" [S6].

From a Sail specification the tool can (as listed in the README) [S6]:

| Output | As stated in the Sail README |
|---|---|
| Type-checking | "check … that there are no unintended mismatches of bitvector lengths" |
| Documentation | LaTeX or AsciiDoc snippets for ISA documents (CHERI ISAv9, CHERIoT, RISC-V) |
| Executable emulators | "in C or OCaml … used as an authoritative reference in sequential-code testing and for early software bring-up" |
| Coverage | "specification coverage, of tests running in that generated C emulator" |
| Relaxed-memory tools | inputs for `isla-axiomatic` and RMEM |
| Test generation | via the Isla SMT-based symbolic evaluation engine |
| Theorem-prover definitions | "in Coq, Isabelle, or HOL4, that support interactive proof … e.g. … our proofs for the Arm Morello ISA" |
| SystemVerilog | "in progress": "a reference ISA model in SystemVerilog … for hardware verification" |
| Binary-code proof | "integrating the Isla symbolic evaluator and the Iris program logic in Islaris" |

The README adds: "(Not all of these are currently supported for all models)" [S6].

**ISA models listed by the Sail README** [S6]:

| Model | Source / status (as stated) |
|---|---|
| Arm-A | "complete ISA specifications for Armv9.4-A, Armv9.3-A, and Armv8.5-A, automatically translated from the Arm-internal ASL reference"; BSD-3-Clause Clear by agreement with Arm; older Armv8.3-A model from the POPL 2019 paper; handwritten Armv8-A user-mode fragment |
| Morello (CHERI-Arm) | from Arm-internal ASL; basis for the Morello security proofs (ESOP 2022 per the README bibliography) |
| RISC-V (`riscv/sail-riscv`) | "adopted by the RISC-V Foundation" |
| CHERI-RISC-V, CHERIoT | CHERI project; Microsoft's CHERIoT ISA |
| x86 (from ACL2) | a translation of "a substantial part of the x86 ISA in ACL2 … by Shilpi Goel, Warren A. Hunt, Jr., and Matt Kaufmann" |
| MIPS, CHERI-MIPS | CHERI project |
| IBM POWER (from IBM XML), legacy Sail x86 | "a user-mode fragment" in a legacy version of Sail |

"In most cases these are full definitions (e.g. able to boot an OS in the Sail-generated emulator), but x86, CHERI x86 and IBM Power are core user-mode fragments, and the last is in an older legacy version of Sail" [S6]. Papers listed: Sail POPL 2019; Islaris PLDI 2022; Morello proofs ESOP 2022; Isla CAV 2021 [S6].

**Isla** is "a symbolic execution engine for Sail, and a tool (sometimes known more specifically as `isla-axiomatic`) that uses that to evaluate the relaxed-memory behavior of instruction set architectures (ISAs) specified in Sail, including Armv8-A and RISC-V, with respect to arbitrary axiomatic memory models specified in a subset of the cat language used by the herd7 tools" [S8]. It requires Z3 (tested with 4.12.6) [S8]. Structure: `isla-lib` (Rust core symbolic execution engine), `isla-axiomatic`, `isla-cat` (cat → SMTLIB translator), `isla-litmus`, `isla-sail` (Sail → Isla IR), `web` server/client [S8]. "Isla has also been used for test generation, generating simplified semantics (summaries) for concrete opcodes" [S8]. Precompiled model snapshots are kept in a separate `isla-snapshots` repository; it "will only work with the latest HEAD of the `sail2` branch" [S8]. People listed: Alasdair Armstrong, Brian Campbell, Ben Simner, Thibaut Perami, Peter Sewell [S8]. The Isla CAV 2021 paper is "Isla: Integrating full-scale ISA semantics and axiomatic concurrency models" (Armstrong, Campbell, Simner, Pulte, Sewell) [S6].
**Label.** Sail models are specifications used as authoritative references (validated against Arm's validation suite and adopted by RISC-V International, per the Islaris abstract [S5]); Isla is a **validated** SMT-based tool (solver trusted), used inside the verified Islaris logic [S5][S8].

### 3.12 Machine-code and assembly models: RISC-V, x86/HOL4, Vale, Jasmin, CompCert's assembly layer

- **riscv-coq** — "RISC-V Specification in Coq. Generated from the RISCV Semantics in Haskell using hs-to-coq, with some manually written Coq files too. Currently, the architectures RV32I and RV64I with any combination of the extensions A and M are supported" [S16]. BSD-3-Clause. Its README notes that "bedrock2 … uses riscv-coq as a dependency" [S16]. **Label:** a Coq specification (machine-readable semantics usable for proofs); it is a model, not itself a proof of the RISC-V hardware.
- **riscv-formal** — "a framework for formal verification of RISC-V processors" consisting of "a processor-independent formal description of the RISC-V ISA", "a set of formal testbenches", "the specification for the RISC-V Formal Interface (RVFI)" that a core implements, and "some auxiliary proofs and scripts, for example to prove correctness of the ISA spec against riscv-isa-sim"; "uses the FOSS SymbiYosys formal verification flow"; the current focus is "implementing formal models of all instructions from the RISC-V RV32I and RV64I ISAs, and formally verifying those models against the models used in the RISC-V 'Spike' ISA simulator" [S17]. The README says it is "work in progress" [S17]. **Label:** hardware model checking and validation against a simulator, not a proof-assistant verification of software.
- **HOL4 x86-64 and ARM models.** Not confirmed from any fetched source. What is confirmed: Sail can generate HOL4 definitions from ISA specifications [S6], and seL4's C-to-binary verification uses HOL4 alongside Isabelle/HOL, Z3 and SONOLAR [S24]. Search snippets surfaced papers titled "Machine-Code Verification for Multiple Architectures – An Application of Decompilation into Logic" (FMCAD 2008) and "Improved Tool Support for Machine-Code Decompilation in HOL4" (2015), but they were not fetched; names such as Myreen, Gordon and Fox were not confirmed from a fetched page (§6).
- **Vale** — "a tool for constructing formally verified high-performance assembly language code, with an emphasis on cryptographic code. It uses existing verification frameworks, such as Dafny and F*, for formal verification. It supports multiple architectures, such as x86, x64, and ARM, and multiple platforms, such as Windows, Mac, and Linux" [S18]. Papers listed: "Vale: Verifying High-Performance Cryptographic Assembly Code" (USENIX Security 2017); "A Verified, Efficient Embedding of a Verifiable Assembly Language" (POPL 2019); "Verified Transformations and Hoare Logic: Beautiful Proofs for Ugly Assembly Language" (VSTTE 2020) [S18]. **Label:** verified (in Dafny and F*, i.e. machine-checked with those provers/verifiers).
- **Jasmin** — "Jasmin denotes both a language and a compiler designed for writing high-assurance and high-speed cryptography"; MIT-licensed; documentation at readthedocs; the fetched repository page does not state its verification method or the ISAs its assembly model covers [S19]. Details such as the Jasmin compiler's verification via a verified VCGen/Coq and its x86-64/ARM targets are not confirmed from a fetched source here (§6).
- **CompCert's assembly semantics per target.** The fetched compcert.org page states the overall result — "a mathematical, machine-checked proof that the generated executable code behaves exactly as prescribed by the semantics of the source program" — and lists targets ARM, PowerPC, RISC-V and x86 [S14]. The per-target assembly semantics (the Asm/Asmblock layers of the Coq development) are not described on the fetched page; the CompCert manual was not fetched (§6).

### 3.13 Verifying machine code: seL4's binary step, bedrock2 and Rupicola

**seL4.** [S23][S24]

- The proof stack covers functional correctness, *binary correctness*, security and system initialisation (capDL) [S23]. "Binary correctness: in the configurations that support this property, the binary machine code running on the processor correctly implements the behaviour of the C code assumed in the functional correctness proof. By extension, this means the binary code implements precisely the behaviour of the specification, and nothing more" [S23]. The page adds that "not all properties are available on all platforms and all configurations" [S23].
- Tools: functional correctness down to C uses Isabelle/HOL; "from C code to binary code, we employ a set of automated widely-used verification tools. These are: SONOLAR, Z3, Isabelle/HOL, and HOL4. While Z3 and SONOLAR do not provide the same level of assurance as Isabelle/HOL and HOL4" [S24].
- "Note that we do not need to trust the compiler and linker any more on architectures that are supported by our binary verification. Their output is formally verified for seL4 by an automatic tool if the kernel is compiled with the correct compiler settings that can be configured in the build system" [S24].
- **Where the trust base ends (the seL4 assumptions page)** [S24]:
  - **Assembly:** about "340 lines of ARM assembly" (and "a similar amount for other architectures") for kernel entry/exit and direct hardware access — assumed correct.
  - **Hardware:** assumed to work as the formal model predicts.
  - **Hardware management:** cache consistency, cache colouring and TLB management are abstracted; assumed correct in the assembly layer and without effect on kernel behaviour.
  - **Boot code:** about "1,200 lines of the code base" excluded by the proof.
  - **Virtual memory:** the proof captures conditions on kernel behaviour, but "there is potential for human error" in the completeness of that argument.
  - **DMA:** assumed absent or not misbehaving.
  - **Information side-channels:** confidentiality proof only; timing channels are not covered.
  - Plus: consistency of higher-order logic, and that the prover checks the proof correctly.
  - The fetched assumptions page does **not** separately mention the assembler or loader; it only states that the compiler and linker need not be trusted on architectures supported by binary verification. (The binary-verification papers and tool names such as Ducker were not fetched; see §6.)
- The seL4 page claims "there have been no functional correctness defects in verified code since the functional correctness proof completed in 2009" and notes that defects have been found in unverified code: "hardware assumptions, compiler assumptions, unverified boot code" [S23]. This is a project claim.

**bedrock2 and Rupicola** (both Coq, MIT PLV). [S21][S22]

- **bedrock2**: "A work-in-progress language and compiler for verified low-level programming" [S21]; its repository has directories `bedrock2`, `compiler`, `end2end`, `processor`, `LiveVerif`, `LiveVerifEx64` [S21]. The riscv-coq README says bedrock2 uses riscv-coq as a dependency [S16].
- **Rupicola**: "a relational-compilation toolkit. It lets you build customized compilers that translate (low-level) functional programs into imperative code" — its repository describes it as a "Gallina to Bedrock2 compilation toolkit"; the example output is C-like imperative code using `_br2_load`; the design is in a PLDI 2022 paper (DOI 10.1145/3519939.3523706) and a PhD dissertation [S22].
- **Ducker / certified decompilation, binary lifting.** Not confirmed from a fetched source (§6).

### 3.14 The C-to-machine-code chain: CompCert, Cerberus, seL4

- **CompCert** — "a high-assurance compiler for almost all of the C language (ISO C 2011), generating efficient code for the ARM, PowerPC, RISC-V and x86 processors", with "a mathematical, machine-checked proof that the generated executable code behaves exactly as prescribed by the semantics of the source program" [S14]. Latest release on the page: 3.18 (08/2026); the 3.13 news item refers to "the unverified C front-end"; 2.7 (06/2016) added "a formal account of separate compilation and linking"; 3.5 (02/2019) allowed the Coq development to be rechecked in full with `coqchk` [S14]. **Label:** verified from CompCert C/Clight down to target assembly; the C front-end (parsing, elaboration) is unverified per the project's own news item [S14]. What sits below the assembly semantics (assembler, linker, loader) is not discussed on the fetched page.
- **Cerberus** — the Cerberus C semantics repository: CLI elaborating C to "Core" and executing it, `--ast=cabs`/`ail`, Cerberus-BMC (bounded model checking), CN backend (by Christopher Pulte and Thomas Sewell), C11 concurrency operational semantics (Kyndylan Nienhuis), CHERI memory model (Vadim Zaliva); "James Lingard's 2013-14 MPhil dissertation developed a certifying translation validator for simple C programs for the Clang front-end, w.r.t. the Cerberus and Vellvm semantics" [S15]. **Label:** an executable C semantics (not a machine-checked proof); it is the semantics side of C reasoning, used for testing and by CN.
- **seL4's C-to-binary step** — described in §3.13: Isabelle/HOL to the C level, then SONOLAR, Z3, Isabelle/HOL and HOL4 to the binary on supported configurations [S23][S24].
- **K's C semantics and KCC validation against CompCert and Csmith** — not confirmed from a fetched source; the search could not be completed because the Google SERP rung was rate-limited (§6).

### 3.15 JavaScript engines' native code generation: no evidence found

I looked for formal verification, verified IR semantics, validators, or translation validation for V8 (TurboFan/Turboshaft/Maglev), SpiderMonkey (Ion/Warp), JavaScriptCore (DFG/B3/FTL), Hermes bytecode or Static Hermes native code.

- **What was searched.** A web search for "formal verification JavaScript engine JIT compiler TurboFan IonMonkey translation validation" on 2026-12-20; the Google SERP provider returned "unavailable" and the only results were YouTube videos about general JIT internals (plus an unrelated OSDI 2020 talk on verified JIT compilers for an in-kernel virtual machine). Earlier queries on other topics hit the same provider rate limits. No follow-up search could be run.
- **Result.** No fetched source supports any claim of formally verified or translation-validated JavaScript JIT or AOT native code generation in these engines. The sibling raw documents contain the factual backdrop (e.g. Wasm has no JIT today, so engines compiled to Wasm run interpretively; Static Hermes emits C via an unverified pipeline) [raw/converters/js-to-wasm.md §1, §6; raw/converters/js-to-c-cpp.md §4.1–4.3].
- **Caveat.** This is an absence of evidence produced by a degraded search channel, not a proof that no such work exists (§6).

---

## 4. Gaps and observations

### 4.1 What the verified WebAssembly side covers, and what it does not

- **Covered:** the core Wasm 2.0 semantics plus subtyping (from the future funcref/GC proposals) and tail calls in WasmCert-Rocq, with a verified interpreter (WasmRef-Rocq), a sound and complete type checker, type safety and soundness of instantiation [S1]; the Wasm 1.0 Isabelle/HOL mechanisation and the verified WasmRef-Isabelle interpreter used as a Wasmtime fuzzing oracle [S3]; a program logic (Iris-Wasm) [S3]; a K-framework executable semantics (KWasm) [S10]; a self-certifying Wasm-to-Wasm optimizer (Whisk) [S20]; and a verified Gallina-to-Wasm back end (CertiRocq) [S12].
- **Not covered / gaps found:**
  - **Wasm GC instructions**: only "subtyping systems (from the future funcref/GC extension proposals)" appear in WasmCert-Rocq [S1]; no mechanisation of the GC instructions was found. Yet GC is in the 3.0 specification and is the object model that the JS→Wasm AOT converters in the sibling raw document rely on (JS², Jawsm) [raw/converters/js-to-wasm.md §4.1, §6].
  - **SIMD** is opaque opcodes plus the reference implementation's evaluation functions in WasmCert-Rocq [S1].
  - **Threads and the relaxed memory model**: no mechanisation was found. Watt's page says he helped design Wasm's initial concurrency specification ("Weakening WebAssembly", OOPSLA 2019) and is collaborating on the shared-everything-threads proposal [S3], but no machine-checked proof of the Wasm concurrency model was found.
  - **The binary parser** is unverified [S1]; a mechanisation is of the abstract syntax and its semantics, not of the binary decoder.
  - **The Component Model and WASI** are outside the core specification; the sibling raw document records that the component-model repository says "a formal spec and reference interpreter are future work" [raw/converters/js-to-wasm.md §4.4]. No mechanised semantics was found.
  - **Host imports / embedder API** are by design defined in separate documents [S13]; a "verified Wasm program" says nothing about the imports it calls.
  - **The specification's own status**: the fetched core spec is "version 3.0 (2026-12-11)"; WasmCert-Rocq formalises Wasm 2.0 plus additions; SpecTec is the stated route to keeping generated mechanisations in sync, "ultimate goal" wording [S1][S13][S3].
- **Determinism** was not found discussed on the fetched specification introduction page [S13]; whether the core spec or a profile states deterministic execution was not confirmed (§6).

### 4.2 Where the trust base ends

Drawing the fetched statements together:

| Layer | What is trusted, per the fetched sources | Ref |
|---|---|---|
| WasmCert-Rocq | The Rocq kernel and the unverified binary parser | S1 |
| WasmRef-Isabelle / WasmCert-Isabelle | The Isabelle/HOL kernel; the mechanisation itself | S3 |
| VeriISLE | Hand-written specs and specs derived from Arm's ASL; the SMT solvers (cvc5, Z3); ISLE itself is an untrusted DSL compiled to Rust | S4 |
| Islaris | Coq/Iris logic for the reasoning; Isla's symbolic execution and SMT solver for instruction semantics derived from Sail models | S5, S6, S8 |
| Sail ISA models | The Sail tool; Arm's ASL source and validation suite (for Arm-A); the RISC-V International adoption of the Sail RISC-V model | S5, S6 |
| Whisk | The proof validator implementation (compiler is untrusted); Z3/CVC4 | S20 |
| seL4 binary step | Isabelle/HOL and HOL4 as proof assistants; Z3 and SONOLAR "do not provide the same level of assurance as Isabelle/HOL and HOL4"; handwritten assembly (~340 lines ARM), boot code (~1,200 lines), hardware assumptions, caches/TLB, DMA, side channels | S23, S24 |
| CompCert | Coq kernel; the unverified C front-end; whatever sits below the target assembly semantics (assembler, linker, loader) was not addressed on the fetched page | S14 |
| CertiRocq | Rocq kernel; the Gallina reification ("quoting") step is in the TCB; the C code-generation proofs are "underway"; Wasm backend marked verified | S11, S12 |
| riscv-formal | SymbiYosys model-checking flow; the Spike simulator models as reference | S17 |

The recurring pattern: a proof-assistant core (Coq/Rocq, Isabelle/HOL, HOL4, F*) surrounded by SMT-based automated layers (Z3, cvc5, SONOLAR) and hand-written specification text. The seL4 page is the most explicit about the lower assurance of the automated tools [S24].

### 4.3 The missing middle: JavaScript engines

No fetched source shows verified IR semantics, a verified validator, or translation validation for V8's TurboFan/Turboshaft/Maglev, SpiderMonkey's Ion/Warp, JavaScriptCore's DFG/B3/FTL, Hermes's bytecode or Static Hermes's native code (§3.15). The verified machinery described in this document stops at the Wasm boundary (WasmCert, WasmRef-Isabelle, Whisk, CertiRocq) or is aimed at small machine-code kernels (Islaris, seL4, Vale). A JS→Wasm converter that relies on an engine's Wasm JIT for the final step ends in an unverified compiler; the same is true of a JS→C converter that relies on a system C compiler, unless it uses CompCert (for C) — and the JS→C translation itself is unverified.

### 4.4 What an equivalent verified chain would need for a language with GC, dynamic typing and an event loop — [inference]

This subsection is my reasoning from the fetched sources; nothing here is a claim by a source.

1. **A mechanised source semantics precise enough to state the theorem.** The verified chains here start from a small, formal source language (Gallina for CertiRocq; CompCert C/Clight for CompCert; seL4's C subset). JavaScript has no such connection in this document: Watt's page lists "A Trusted Mechanised Specification of JavaScript: One Year On" (CAV 2015) as earlier work on a trusted mechanised JavaScript specification [S3], but no fetched source reports an end-to-end verified compiler from JavaScript. The semantic features that the sibling raw documents identify as the hard parts — IEEE-754 doubles with `-0`/NaN payloads, UTF-16 strings with lone surrogates, property enumeration order, prototype chains, `Proxy`/`Reflect`, `eval` (raw/converters/js-to-c-cpp.md §4.1–4.3) — would all have to be in the mechanised source semantics before any compiler proof could quantify over them.
2. **A verified treatment of dynamic typing and guards.** The JS→C/C++ and JS→Wasm converters surveyed in the sibling documents rely on type feedback, guards and boxed fallback tiers (raw/converters/js-to-c-cpp.md §4.1–4.3). VeriISLE's per-rule SMT verification [S4] is a model for checking local lowering rules, but it assumes each rule is a rewriting step between typed IRs; the hard part for dynamic typing is not a single rewrite but the invariant that guards always cover the unboxed fast path.
3. **A verified garbage collector.** CertiRocq lists a December 2026 paper "Verification of a Generational Garbage Collector" and a June 2026 "AI-Assisted Completion of CertiGC Proofs" [S11] — evidence that verified GC is being built for a proof-assistant language's runtime. JavaScript needs a tracing/cycle-collecting GC with observable finalisation semantics; no fetched source mechanises a JS object model or its GC. If the target is WebAssembly GC, the target semantics would first need mechanising (§4.1).
4. **A verified model of exceptions, promises and the event loop.** ECMAScript's job/microtask ordering is observable (raw/converters/js-to-c-cpp.md §4.1 point 6). The core Wasm specification leaves interaction with the environment to embedder APIs [S13], and the async/stack-switching/JSPI proposals were unfinished in the sibling raw document's snapshot [raw/converters/js-to-wasm.md §4.2, §6]. No fetched source mechanises event-loop or promise semantics.
5. **A verified target compiler or a verified translation validator.** For a C/C++ target, CompCert's proof stops at C (and has an unverified front-end) [S14]; C++ and C# have no comparable verified compiler in the fetched sources. For a Wasm target, CertiRocq gives a verified back end from its own ANF language, not from JavaScript [S12]; a JS→Wasm compiler could only reuse it by targeting that ANF, and would still need a verified JS→ANF translation. Whisk's self-certifying pattern [S20] could in principle be extended to cover an optimization pipeline over an emitted Wasm module (translation validation), but it only covers pass-level equivalence between Wasm programs.
6. **The border with machine code.** For native targets, a JS runtime's JIT is exactly the kind of component for which no verification was found (§3.15); Islaris and seL4-scale methods verify small kernels against Sail ISA semantics [S5][S23][S24], not whole language runtimes. A verified JS→native path would therefore most plausibly go through a verified compiler such as CompCert (for C) or CertiRocq (for Wasm), leaving the runtime (GC, built-ins, event loop) as unverified trusted code.

### 4.5 Relevance to JavaScript-to-C++/C# and JavaScript-to-Wasm converters — [inference]

**Reusable, in principle:**

| Result | Why a JS converter could use it | Caveat |
|---|---|---|
| WasmCert-Rocq semantics + verified type checker + verified interpreter [S1] | The target-side theorem for a JS→Wasm compiler could be stated against a mechanised Wasm semantics; the verified type checker is what makes "validated Wasm" meaningful; the verified interpreter can act as a reference | Covers Wasm 2.0 + subtyping + tail call; no GC instructions; SIMD opaque; parser unverified |
| WasmRef-Isabelle as a verified oracle [S3] | Differential testing of a JS→Wasm compiler's output against a verified interpreter (the same role it plays for Wasmtime) | Testing/validation, not a proof of the converter |
| CertiRocq's verified Wasm back end + verified ANF pipeline [S12] | A verified compiler from a proof-assistant language to Wasm exists and has a verified Wasm back end; a converter could target its verified IR (ANF) rather than Wasm directly, and get the Wasm lowering for free | Requires a verified JS→ANF translation; no JS front end exists; CertiRocq's C backend proofs are still "underway" |
| CompCert (for a C-targeting converter) [S14] | If a JS→C converter emits CompCert C/Clight, CompCert's machine-checked proof covers the C-to-assembly step for ARM, PowerPC, RISC-V, x86 | The JS→C translation itself remains unverified; C++ and C# have no comparable verified compiler in the fetched sources; the CompCert C front-end is unverified |
| VeriISLE's method [S4] | A template for verifying lowering rules one chain at a time with SMT, using authoritative ISA specs; wasmtime's CI runs it on every ISLE change | Not a whole-compiler proof; hand-written specs and SMT solvers trusted; covers Cranelift rules, not a JS compiler |
| Whisk's self-certifying pattern [S20] | Translation validation for Wasm-to-Wasm optimization passes; the validator is the only trusted component | The validator is trusted, not verified; only pass-level equivalence |
| Islaris / Sail / seL4's binary step [S5][S6][S23] | The method for getting a proof down to machine code against an authoritative ISA model | Demonstrated on small assembly kernels / kernels (pKVM handlers, seL4), not on a JS runtime or JIT |

**Not reusable / does not transfer:**

- **No verified converter exists among the JS converters surveyed in the sibling raw documents** (Javy, ComponentizeJS/StarlingMonkey, JS², Jawsm, Static Hermes, Porffor, scriptc, Perry, ts2c, etc.); their confidence comes from test262 and test suites, not from proofs (raw/converters/js-to-wasm.md §1–§2; raw/converters/js-to-c-cpp.md §1). Nothing in this document changes that.
- **JavaScript's own semantics is unmechanised in this chain**: dynamic typing, property lookup, prototypes, `Proxy`/`Reflect`, `eval`, `WeakRef`/finalisation, `SharedArrayBuffer`/Atomics and the event loop are the gaps named in the sibling raw documents (raw/converters/js-to-wasm.md §6; raw/converters/js-to-c-cpp.md §4.1) and have no counterpart in WasmCert-Rocq, Iris-Wasm or the machine-code work found.
- **Wasm GC, threads and the relaxed memory model** are not mechanised in the fetched WasmCert-Rocq material [S1], so the Wasm GC target used by JS² and Jawsm has no mechanised semantics to state a theorem against.
- **The engine's Wasm-to-machine-code compiler** (V8, SpiderMonkey, JavaScriptCore) is unverified by anything found (§3.15); a verified JS→Wasm compiler would still run on an unverified Wasm engine unless the final step were also covered.
- **The Component Model/WASI and host boundary** have no formal semantics found here [raw/converters/js-to-wasm.md §4.4]; verified guarantees would stop at the first host import.
- **C++ and C# targets** have no verified compiler or mechanised semantics comparable to CompCert or WasmCert in the fetched sources.

**Bottom line [inference].** The verified material described here supplies a trustworthy *target* (Wasm, via WasmCert-Rocq/WasmRef-Isabelle) and trustworthy *target compilers* (CertiRocq to Wasm; CompCert from C), plus three verification techniques that a JS converter project could adopt incrementally: rule-level SMT verification (VeriISLE), certificate-checked passes (Whisk), and authoritative-ISA-based binary verification (Sail/Islaris, seL4's binary step). It supplies no verified JavaScript semantics, no verified GC or event-loop model for JavaScript, and no verified JS converter; the JavaScript-to-native translation step and the runtime remain the unverified part.

---

## 5. Sources

All URLs below were fetched on 2026-12-20. There were 31 fetch calls: 26 pages were read (listed here), and 5 failed (listed in §6). Search calls (21 in total, many returning provider rate-limit or "unavailable" errors) are not sources; the few leads they produced are marked as snippets in §6.

Two sibling raw documents in this repository were read locally for cross-reference and house format, not fetched from the web: `docs/raw/converters/js-to-wasm.md` and `docs/raw/converters/js-to-c-cpp.md`.

| Tag | URL (final URL after redirect) | What it supports |
|---|---|---|
| S1 | https://github.com/WasmCert/WasmCert-Coq → https://github.com/WasmCert/WasmCert-Rocq | WasmCert-Rocq README: Wasm 2.0 + subtyping + tail-call; "In Publication" proof list (WasmRef-Rocq soundness, type safety, type checker soundness/completeness, instantiation soundness, CompCert numerics); SIMD opaque opcodes; unverified binary parser; Iris branch; FM'21 link; conformance test submodule; authorship 2019–2026 |
| S2 | https://github.com/WasmCert/WasmCert-Coq/commits/master.atom | Commit feed: 2026-12-17 changelog for v2.2.2; 2026-11-28 "Move from Coq tooling to Rocq, raise Rocq >= 9.2"; Dec 2026 commits on computational definitions and OCaml shim |
| S3 | https://conrad-watt.github.io/ | Watt's homepage: publication list with venues/authors/DOIs (CPP 2018, FM 2021, PLDI 2020 JS relaxed memory model, PLDI 2023 WasmRef-Isabelle and Iris-Wasm, PLDI 2024 SpecTec, POPL 2025 Progressful Interpreters, OOPSLA 2019 Weakening WebAssembly, ECOOP 2019, CAV 2015); WasmRef-Isabelle adoption as Wasmtime fuzzing oracle; SpecTec goal; Wasm concurrency and shared-everything-threads |
| S4 | https://raw.githubusercontent.com/bytecodealliance/wasmtime/main/cranelift/isle/veri/README.md | VeriISLE README: two papers with authors/DOIs/venues; cvc5 and Z3; AArch64 specs from Arm ASL via ASLp; AArch64 and x64 coverage; mid-end sweep reported numbers; CI cache; floating-point `relax_nan` caveat; x64 example (46 expansions) |
| S5 | https://pldi22.sigplan.org/details/pldi-2022-pldi/9/Islaris-Verification-of-Machine-Code-Against-Authoritative-ISA-Semantics | PLDI 2022 abstract of Islaris: method (Isla + Iris/Coq separation logic), Armv8-A and RISC-V targets, verified examples (pKVM, unaligned access faults, MMIO, compiled C with inline assembly), Sail models described as comprehensive and authoritative |
| S6 | https://raw.githubusercontent.com/rems-project/sail/sail2/README.md | Sail README: tool outputs (emulators, docs, coverage, theorem provers Coq/Isabelle/HOL4, SystemVerilog in progress, Islaris integration); ISA model list and provenance; Islaris authors and DOI; Isla CAV 2021; Morello proofs ESOP 2022; POPL 2019 paper; Z3 type checking |
| S7 | https://github.com/rems-project/sail | Repository page title ("Sail architecture definition language") and directory listing |
| S8 | https://github.com/rems-project/isla | Isla README: symbolic execution engine for Sail; `isla-axiomatic` and cat models; Z3; components; snapshots repository; people |
| S9 | https://github.com/rems-project/islaris | Islaris repository ("islaris coq infrastructure") and directory listing |
| S10 | https://github.com/runtimeverification/wasm-semantics | KWasm README: "Semantics of WebAssembly in K"; "mature and production-ready … actively developed and maintained since 2019"; LLVM and Haskell backends; Z3 4.8.15; file layout; proof commands |
| S11 | https://certicoq.org/ | CertiRocq site: formerly CertiCoq; targets WebAssembly and Clight (dependable on CompCert); verification "large parts … verified … others in process"; members; publication list (POPL 2025 FFI, ICFP 2026, arXiv 2609.13186 Dec 2026, arXiv 2606.21167 Jun 2026); MIT licence |
| S12 | https://github.com/CertiRocq/certicoq/wiki/The-CertiRocq-pipeline | Verification status per pipeline phase: reification TCB, erasure/ANF verified, CPS verified / direct underway, ANF pipeline verified with end-to-end theorem, C codegen "Proof underway", WebAssembly codegen "Verified" (CPP'25) |
| S13 | https://webassembly.github.io/spec/core/intro/introduction.html | WebAssembly 3.0 (2026-12-11) Introduction: design goals (safe = validated; well-defined), virtual ISA, JIT/AOT single-pass compile, validation, no ambient access, embedder-provided imports, core spec does not define environment interaction, side channels |
| S14 | https://compcert.org/ | CompCert main page: machine-checked proof claim; "almost all of the C language (ISO C 2011)"; ARM, PowerPC, RISC-V, x86 targets; news to 3.18 (08/2026); "unverified C front-end" (3.13 news); separate compilation/linking (2.7); `coqchk` (3.5) |
| S15 | https://github.com/rems-project/cerberus | Cerberus repository: CLI and IRs (Cabs, Ail, Core); Cerberus-BMC; CN backend; C11 concurrency semantics; CHERI memory model; 2013–14 certifying translation validator dissertation; contributors |
| S16 | https://github.com/mit-plv/riscv-coq | riscv-coq README: RISC-V specification in Coq; generated from Haskell via hs-to-coq; RV32I/RV64I with A/M; BSD-3-Clause; used by bedrock2 |
| S17 | https://github.com/YosysHQ/riscv-formal | riscv-formal README: formal verification framework for RISC-V processors; RVFI; SymbiYosys; ISA models verified against riscv-isa-sim (Spike); work in progress |
| S18 | https://github.com/project-everest/vale | Vale README: verified assembly language; Dafny and F*; x86, x64, ARM; platforms; three papers |
| S19 | https://github.com/jasmin-lang/jasmin | Jasmin repository page: language and compiler for high-assurance cryptography; MIT; documentation at readthedocs |
| S20 | https://github.com/nokia/web-assembly-self-certifying-compilation-framework → https://github.com/nokia-steward/web-assembly-self-certifying-compilation-framework | Whisk README: self-certifying compilation framework for Wasm; `whisk` Wasm-to-Wasm optimizing compiler; certificates checked by an independent validator; Z3/CVC4; only the validator trusted; OCaml |
| S21 | https://github.com/mit-plv/bedrock2 | bedrock2 repository description ("A work-in-progress language and compiler for verified low-level programming") and directory listing |
| S22 | https://github.com/mit-plv/rupicola | Rupicola README: relational compilation; "Gallina to Bedrock2 compilation toolkit"; PLDI 2022 paper; example output |
| S23 | https://sel4.systems/Verification/proofs.html | seL4 high-level proof statements: functional correctness, binary correctness, security, system initialisation; verified configurations caveat; Isabelle/HOL; zero functional-correctness defects claim since 2009 |
| S24 | https://sel4.systems/Verification/assumptions.html | seL4 assumptions: assembly (~340 lines ARM), hardware, hardware management, boot code (~1,200 lines), virtual memory, DMA, side channels, logic consistency, prover correctness; tools for C to binary: SONOLAR, Z3, Isabelle/HOL, HOL4; no need to trust compiler and linker on supported architectures |
| S25 | https://github.com/turbolent/w2c2 | w2c2 README: translates Wasm to portable C; inspired by wabt's wasm2c; Wasm 2.0 + extended const + threads/atomics; tested with the spec test suite; C89 |
| S26 | https://github.com/google/sandboxed-api | Sandboxed API (SAPI) README: sandboxing C/C++ libraries on top of Sandbox2; no verification claim |

---

## 6. Unverified / could not confirm

**Pages that failed to load (5 fetch calls)**

- `https://sail-lang.org/` — DNS resolution failed ("no records found"). Sail information comes from the GitHub repository instead [S6][S7].
- `https://dl.acm.org/doi/10.1145/3519939.3523434` (Islaris, PLDI 2022) — blocked by an anti-bot page. The abstract was read from the PLDI 2022 SIGPLAN page [S5]; author list and DOI from the Sail README [S6].
- `https://dl.acm.org/doi/10.1145/3617232.3624862` (VeriISLE, ASPLOS 2024) and `https://dl.acm.org/doi/10.1145/3764383` (VeriISLE, OOPSLA 2025) — blocked by anti-bot pages. Titles, authors, venues and DOIs come from the VeriISLE README [S4]; the papers' contents were not read.
- `https://openreview.net/forum?id=Verifying-Compiler-Emitted-WebAssembly-in-Lean` — a browser-verification challenge page. A search snippet describes "Verifying Compiler-Emitted WebAssembly in Lean" (snippet attributes it to M. Fornet-Fornes; "One transition relation carries an executable WASM 3.0 semantics, run on the official conformance suite; a reusable layer of Iris lifting rules for the …"). Not fetched; **[unverified]**.

**Search provider degradation**

- The shared `google_serp` rung was repeatedly rate-limited or returned "browser rung unavailable at the launch/attach stage" on 2026-12-20 (the bridge is shared by six parallel research agents). The following queries returned no usable web results (only YouTube results or none): "Stievenart Fink WebAssembly Isabelle HOL formalisation sequentialisation" (and variants); "CertiWasm WebAssembly certified compiler Gallina" (and variants); "ConCert Cobalt verified compilation WebAssembly Coq smart contracts"; "HOL4 x86-64 ARM machine code semantics Myreen Gordon Fox decompilation"; "formal verification JavaScript engine JIT compiler TurboFan IonMonkey translation validation"; "KCC K framework C semantics validation CompCert Csmith".

**Candidate names and facts from the brief that could not be confirmed from a fetched source**

- **"Repairing and Mechanising the WebAssembly Specification" (Watt, Bodin, Anderson, Norell, Yang)** — [unverified]. No fetched page contains this title or author list. Watt's publication list [S3] has "Repairing and Mechanising the JavaScript Relaxed Memory Model" (PLDI 2020; Watt, Pulte, Podkopaev, Barbier, Dolan, Flur, Pichon-Pharabod, Guo) and the Wasm mechanisation papers "Mechanising and Verifying the WebAssembly Specification" (CPP 2018) and "Two Mechanisations of WebAssembly 1.0" (FM 2021).
- **"A Verified Operational Semantics for WebAssembly"** — [unverified]. Not found on any fetched page; the closest confirmed title is "WasmRef-Isabelle: A Verified Monadic Interpreter and Industrial Fuzzing Oracle for WebAssembly" (PLDI 2023) [S3].
- **Isabelle/HOL formalisation by Stievenart and Fink, and a verified sequentialiser** — [unverified]. Five search attempts did not surface it (Google SERP was rate-limited or unavailable in most). The Isabelle/HOL WebAssembly developments confirmed from fetched sources are WasmCert-Isabelle (FM 2021) [S1][S3] and WasmRef-Isabelle (PLDI 2023) [S3].
- **CertiWasm** — [unverified]. Five search attempts found no project of this name. The verified Gallina→WebAssembly compilers confirmed are CertiRocq (formerly CertiCoq) and its WebAssembly back end [S11][S12]; a CoqPL'24 talk "CertiCoq-Wasm: Verified compilation from Coq to WebAssembly" (Meier, Pichon-Pharabod, …) appeared as a search snippet only.
- **ConCert and Cobalt** — [unverified]. Only search-result metadata: "ConCert: A Smart Contract Certification Framework in Coq" (CPP'20; Annenkov, Botsch Nielsen, Spitters) and "Extracting Smart Contracts Tested and Verified in Coq" (CPP'21). No fetched page; whether either targets WebAssembly was not confirmed. Cobalt was not found.
- **"CompCert via clang"** — [unverified]. The fetched CompCert page lists ARM, PowerPC, RISC-V and x86 targets and no Wasm back end [S14].
- **Ducker / certified decompilation / binary lifting** — [unverified]. The search could not be completed. Search snippets showed papers titled "Validated Binary Decompilation Without Tears" (2026) and "Verification of Compiler-Generated Machine Code Using Binary Lifting and Dafny" (SSRN), but neither page was fetched.
- **HOL4 x86-64 and ARM models (Myreen, Gordon, Fox)** — [unverified]. Only indirect confirmation: Sail can generate HOL4 definitions [S6], and seL4 uses HOL4 for the C-to-binary step [S24]. Search snippets showed "Machine-Code Verification for Multiple Architectures – An Application of Decompilation into Logic" (FMCAD 2008) and "Improved Tool Support for Machine-Code Decompilation in HOL4" (2015), not fetched. The seL4 binary-verification papers and mechanism (e.g. decompilation into HOL4) were not fetched; the fetched seL4 pages state only the properties, tools and assumptions.
- **Lean 4 compiler verification (and Lean-based machine-code verification)** — [unverified]. The search attempt did not return results. A search snippet mentioned `google-deepmind/code-verification` and an arXiv paper "Formally Verifying Signal's Security at the Machine-Code Level" (arXiv 2612.26424, December 2026); neither was fetched.
- **Dafny-based Ironclad and VAMOS** — [unverified]. No search completed.
- **K's C semantics and KCC validation against CompCert and Csmith** — [unverified]. The search attempt was rate-limited (60 s) and returned only unrelated YouTube results.
- **What VeriISLE "has found" (specific bugs)** — [unverified]. The README says the ASPLOS 2024 paper "described … more bugs this work prevented and/or reproduced" [S4], but the paper itself was bot-walled and no bug list was confirmed. A search snippet from the OOPSLA 2025 paper mentions "Arrival" and "automatically deriving 93% of its machine code specifications from ISA semantics"; not fetched.
- **VeriISLE/other verification of Winch, Wasmtime, Wasmi, V8's and JavaScriptCore's Wasm compilers** — none found in fetched sources; not exhaustively ruled out.
- **KWasm version coverage and current activity** — [unverified]. The fetched README does not state which Wasm version is covered, and no commit feed was fetched; the "production-ready/actively maintained" statement is the project's own [S10].
- **Jasmin's verification method and assembly-model targets** — [unverified]. The fetched repository page does not state them [S19]; the readthedocs documentation was not fetched.
- **CompCert's per-target assembly semantics (Asm/Asmblock) and its manual** — [unverified]. The compcert.org main page states the overall theorem and target list but not the per-target assembly semantics [S14]; the manual was not fetched.
- **wasm2c's own README / its verification status** — [unverified]. Only named as w2c2's inspiration [S25].
- **"The Sandbox ABI"** — [unverified]. The fetched page is Google's Sandboxed API (SAPI), a C/C++ library sandboxing tool built on Sandbox2 [S26]; whether the brief's "Sandbox ABI" refers to it or to something else was not confirmed.
- **vWasm, Certora's Wasm verification (Soroban case study), "Verifying Compiler-Emitted WebAssembly in Lean", the basis.ai post "Building an unverified compiler with agents" (April 2026, described by a snippet as four agents building a JS-to-Wasm compiler in Lean where "the proofs didn't" hold)** — search snippets only; not fetched; [unverified].
- **Wasm determinism / deterministic profiles** — [unverified]. The fetched specification introduction [S13] does not mention determinism.
- **Wasm GC, threads and relaxed-memory-model mechanisation; component-model/WASI mechanisation** — none found in fetched sources.
- **WasmCert-Rocq v2.2.2 release page** — [unverified]; the version number comes from commit titles in the feed [S2].
- **Iris-Wasm's exact Wasm version coverage** — [unverified]; the PLDI 2023 title and the WasmCert Iris branch were confirmed [S1][S3], but the paper's coverage was not read.
- **WasmRef-Isabelle details beyond title, authors, venue and the Wasmtime-oracle statement** — [unverified]; the paper was not fetched.