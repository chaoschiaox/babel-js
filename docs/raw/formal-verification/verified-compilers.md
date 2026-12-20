# Verified Compilers and the Verified-Compilation Landscape Beyond CompCert

*Research current as of 2026-12-20 (UTC). All dates, versions, licences and status statements were read from the pages cited in §5 on that date. Where a claim comes from the project itself it is attributed as a project claim; where it is my inference it is labelled **[inference]**; where I looked and could not confirm something it is labelled **[unverified]** and listed in §6.*

**Labelling.** *verified* = machine-checked proof in a proof assistant; *validated* = a checker is run on each result (the checker's own verification status is stated where known); *tested* = fuzzing or test suites only. CompCert itself is covered in the sibling research document and is mentioned here only where another project composes with it or cites it.

**Scope.** Every serious effort I could confirm from a fetched source to compile a programming language with a machine-checked correctness proof, and the systems whose correctness depends on such a compiler: CakeML, CertiRocq (formerly CertiCoq), Dafny, F*/Low*/KaRaMeL/HACL*, Lean 4, the K framework (KWasm), Vellvm, seL4, Cogent, Bedrock2, Rupicola, Fiat-Crypto, Jasmin, Vale.

---

## 1. Summary

**What was found.** I fetched 34 distinct pages (project sites, GitHub repositories and atom feeds, arXiv abstract/API pages, seL4 pages). The landscape divides into four tiers:

1. **Verified end to end, down to machine code, from a mechanised source-language semantics.**
   - **CakeML** (HOL4): a substantial subset of Standard ML compiled with a verified backend to machine code for 6 architectures (x64, arm8, mips, riscv, arm7, ag32 as of release v3757, 2026-12-10), through 12 intermediate languages (per the ICFP 2016 CakeML backend paper; cakeml.org describes it as passing through "several intermediate languages"); the compiler is bootstrapped inside HOL4; two verified frontends (a proof-producing translator from HOL functions, and a PEG parser plus type inferencer proved sound and complete). The **Candle** verified HOL Light clone runs on top of CakeML with an end-to-end theorem down to machine code.
   - **CertiRocq** (formerly **CertiCoq**; Rocq/Coq): as of December 2026 the proof "covers every pass of the compiler, from the Rocq program to the C code" (project blog, 2026-12-04), with a second theorem composing it with CompCert's proof to reach assembly; the end-to-end theorem was merged 2026-12-01. Stated assumptions remain (garbage collector and pointer test, unverified quoting/printing, some excluded passes).
   - **Verified VCG and Verified Compiler for Dafny** (CPP 2026; Nezamabadi, Myreen, Tan; HOL4): a verified verification-condition generator and verified compiler for an imperative subset of Dafny, targeting CakeML programs, hence machine code via the verified CakeML compiler.
   - **Bedrock2** (Coq): a verified compiler from a C-like language to bare-metal RISC-V machine code, with an end-to-end theorem involving a verified pipelined RISC-V processor; the README describes the project as work-in-progress and "not ready yet, at least for most uses".
   - **seL4** (Isabelle/HOL): machine-checked proofs from high-level specifications to binary code — functional correctness of the C code against the spec, "binary correctness" in configurations that support it, security (integrity, availability, confidentiality), and system initialisation. Assumptions include assembly, boot code, machine interface, hardware and DMA.

2. **Proof stops at C, or the compiler is only paper-formalised, or only semantics/kernel are verified.**
   - **Cogent** (Isabelle/HOL): Cogent-to-C refinement proofs, with ext2 and BilbyFs as case studies; the fetched repository describes the chain ending at C refinement (built against AutoCorres, `L4V_ARCH=ARM`).
   - **F*/Low*/KaRaMeL**: HACL* and EverCrypt are verified in F* at the Low* source level (memory safety, functional correctness, secret independence), but KaRaMeL's F*-to-C compilation is "formalized on paper" (ICFP 2017 paper), not machine-checked. HACL*'s repository says it is in maintenance mode and builds with a frozen F* version "prior to the removal of the Low* toolchain".
   - **Rupicola** (Coq): a "relational-compilation toolkit" compiling Gallina to Bedrock2 (and C via Bedrock2), PLDI 2022.
   - **Fiat-Crypto** (Coq): correct-by-construction synthesis of cryptographic primitive code, with C and Bedrock2/C outputs and extracted generator binaries.
   - **Lean 4**: the compiler is self-hosted and active; the only Lean 4 verification project I confirmed is **Lean4Lean**, which verifies a Lean 4 *kernel* implementation against a Lean metatheory — not the compiler. No fetched source claims a verified Lean 4 compiler.
   - **Vellvm** (Rocq): a mechanised specification of LLVM IR with an executable interpreter proved a refinement of the spec, and verified SSA-based optimizations (PLDI 2013); "Vellvm 3.0 Released" 2026-07-07.
   - **K framework / KWasm**: K is a rewrite-based executable semantic framework; KWasm is a WebAssembly semantics in K with LLVM (concrete execution) and Haskell (symbolic proof) backends. The fetched pages do not claim a machine-checked proof of K tooling or of generated interpreters.

3. **Dafny in production.** dafny.org and the GitHub README list compilation to C#, Java, JavaScript, Go and Python ("more to come"); the CPP 2026 paper states plainly that "neither the compiler nor the verifier is proved correct; in fact, soundness bugs have been found in both tools". The only *verified* Dafny path found is the CPP 2026 subset compiler to CakeML, not any of the production backends.

4. **Named in the brief but not confirmed (or misattributed) in this pass** (§6): **Cobalt** (Coq to LLVM IR), **VeRA** (the brief described VeRA as verified register allocation, whereas Brown et al., PLDI 2020, "Towards a Verified Range Analysis for JavaScript JITs", verifies Firefox SpiderMonkey range-analysis flow functions in Z3; see `javascript-engines-and-jit-verification.md`), **K-LLVM / K-C / KJS / KCC**, **Ironclad App/VAMOS**, and the CompCert-based claim about **mCertiKOS**.

**2026 developments worth noting.**
- **LLM-assisted proof engineering** is visible in primary sources. The CertiRocq blog records that Claude Code (Opus 4.6) wrote a 6,000-line ANF-conversion proof in about four days (February 2026); Claude Code (Fable 5.2) wrote eight new λANF optimization passes in a day, and a proving agent (Opus 5.5) proved five of them correct in about four hours (7,700 lines) and found counterexamples showing the other three were wrong as written; the new C code generator (about 900 lines of Rocq) was written in under three hours and its proof (about 8,700 lines, no admitted lemmas) in less than three and a half hours. CakeML's commit feed for 2026-12-16 to 2026-12-18 contains commits marked "Assisted-by: Claude Code (Opus 5.5)" and "Assisted-by: claude-opus-5-5[1m]".
- **CertiRocq's first end-to-end correctness proof** was completed in December 2026, roughly twelve years after the project started in 2014 (blog).
- **HACL* is in maintenance mode** per its repository README (frozen F* version), while its project site still lists industrial deployments (project claim).

**Relevance to JavaScript-to-C++/C# converters.** No fetched source in this survey reports a verified compiler whose source language is JavaScript or whose target is C++ or C#. The verified pipelines that exist start from small, precisely formalised source languages (an SML subset, Gallina, a Dafny subset, Cogent, bedrock2, Low*), prove a refinement or simulation to an intermediate language, and either compose with a verified backend (CompCert, CakeML) or stop at C/RISC-V. Every chain leaves a trust boundary open: runtime and garbage collector (CertiRocq), FFI (CakeML has FFI-call semantics in its HOL theories), C compiler (HACL*, whichever C compiler is used for generated code), or the processor and assembler (Bedrock2, seL4). **[inference]** A "verified JavaScript-to-C++/C# converter" would therefore require, at minimum: a mechanised semantics for the JavaScript subset claimed, a machine-checked proof of the translator against it, a verified downstream compiler, and a verified or explicitly trusted runtime (objects, numbers, strings, exceptions, GC, host APIs) — none of which any converted-tool survey source reports. Without those, such converters belong in the *tested* category, not the *verified* one.

---

## 2. Landscape table

### 2.1 Verified compilers and mechanised semantics

| Project | Source → target | Proof assistant | What is proved (scope) | Bootstrapped | Status (2026-12-20) | Licence |
|---|---|---|---|---|---|---|
| **CakeML** | CakeML (substantial subset of SML) → machine code for 6 architectures (x64, arm8, mips, riscv, arm7, ag32) | HOL4 | Verified compiler backend from untyped AST to machine code through 12 intermediate languages (ICFP 2016); parser (PEG) and type inferencer sound and complete; bootstrapped compiler; FFI-call semantics in the HOL theories | Yes (compiler compiled by itself inside HOL4) | Active: release v3757 (feed dated 2026-12-10); latest commit 2026-12-18 | BSD 3-Clause |
| **Candle** | HOL Light (OCaml-syntax proof script) on CakeML | HOL4 | End-to-end soundness of the whole prover down to machine code: every exported fact is valid in higher-order logic | n/a (runs a CakeML-compiled REPL) | Active; JAR 2025 papers; hosted at github.com/CakeML/candle | Not fetched |
| **CertiRocq** (formerly CertiCoq) | Gallina (Rocq terms) → Clight (C) → (via CompCert) assembly; also a WebAssembly backend | Rocq (Coq) | End-to-end theorem `CertiRocq_C_correct`: well-typed program evaluating to v yields C code returning v's layout, unless GC aborts; second theorem composes with CompCert to assembly. Excludes CPS pass, typed erasure assumptions, inductive remapping; assumes GC and pointer-test specifications; quoting/printing unverified | Partly: bootstrapped plugin runs C code generated by CertiRocq; standard plugin runs extracted OCaml | Active: end-to-end theorem merged 2026-12-01; latest commit 2026-12-19 | MIT |
| **Dafny (verified subset)** | Imperative subset of Dafny (mutually recursive method calls, while loops, arrays) → CakeML → machine code | HOL4 | Verified verification-condition generator and verified compiler for the subset; mechanised in HOL4; CPP 2026 | No (compiles to CakeML, which is bootstrapped) | Paper: arXiv 2025-12-04, to appear CPP 2026; mechanisation in CakeML repo `compiler/dafny` | Not fetched |
| **Dafny toolchain** | Dafny → C#, Java, JavaScript, Go, Python | None (automated verifier) | Not verified: "neither the compiler nor the verifier is proved correct; in fact, soundness bugs have been found in both tools" (CPP 2026 abstract) | n/a | Active (project site and repo) | Not fetched |
| **Bedrock2** | bedrock2 (C-like) → bare-metal RISC-V machine code (bytes) | Coq | Compiler correctness `compiler.Pipeline.compiler_correct` through FlattenExpr, RegAlloc, Spilling, FlatToRiscv, instrencode; end-to-end theorem with Kami pipelined RISC-V processor | No | Work-in-progress; "not ready yet, at least for most uses" (README) | Not fetched |
| **Rupicola** | Gallina functional programs → Bedrock2 (and C via Bedrock2's C printer) | Coq | Relational-compilation toolkit; PLDI 2022 paper; README does not state a single end-to-end theorem on the fetched page | No | Active research tool (PLDI 2022 artifact) | Not fetched |
| **Vellvm** | LLVM IR semantics | Rocq | Abstract semantics of LLVM IR; executable interpreter proved a valid refinement of the spec; verified SSA-based optimizations (PLDI 2013), verified dominator computation (CPP 2012), memory model (ICFP 2024) | n/a | Active: Vellvm 3.0 (2026-07-07); UB support update (2026-10-29); talk 2026-11-16 | Not fetched |
| **KWasm / K** | WebAssembly semantics in K | K framework (not a proof assistant) | Executable semantics; K Haskell backend used for symbolic proofs. No machine-checked soundness proof of the tool or of generated interpreters is claimed on the fetched pages | n/a | KWasm "actively developed and maintained since 2019" (project claim) | Not fetched |
| **Lean 4 compiler** | Lean 4 → targets not confirmed | None | Not verified per fetched sources; Lean 4 is self-hosted (stage0 in repo) | Yes (stage0; active) | Active: commits 2026-12-19/20 | Not fetched |
| **Lean4Lean** | Lean 4 kernel (type checker) written in Lean 4 | Lean 4 | Proof that the Lean4Lean implementation satisfies a Lean metatheory (`Lean4Lean.Verify`); external checker executable; found kernel bugs (bugs-found.md) | n/a | Active project (repo) | Not fetched |
| **Fiat-Crypto** | Coq specs → correct-by-construction generated C (and Bedrock2/C; repo also has Rust/Go/Java/Zig/amd64 backends) | Coq | Synthesis of field-arithmetic and crypto primitives "correct-by-construction"; generators extracted to OCaml/Haskell binaries | n/a | Active: requires Coq 9.0+; CI on multiple OS | MIT / Apache-2.0 / BSD-1-Clause |
| **Jasmin** | Jasmin (assembly-level language) → assembly | Not confirmed on fetched pages | Not confirmed on fetched pages: README calls it "both a language and a compiler designed for writing high-assurance and high-speed cryptography" | n/a | Active (repo, readthedocs, Zulip) | MIT (docs CC-BY 4.0) |
| **Vale** (via HACL* README) | Vale assembly language → assembly (multiple platforms) | F* | ValeCrypt: proves implementations memory safe, functionally correct, and timing and memory accesses secret independent; "relies on the Vale tool to produce code and proofs in F*" | n/a | Not fetched beyond HACL* README | Not fetched |
| **Cogent** | Cogent → C | Isabelle/HOL | Cogent-to-C refinement proofs (c-refinement theories); case studies ext2 and BilbyFs; proofs built with AutoCorres, `L4V_ARCH=ARM`, ETA 120 CPU hours | n/a | Repo depends on Isabelle-2019; activity not verified | Not fetched |

### 2.2 System-level and supporting verified chains

| System | Verified chain | Proof assistant | Where the chain ends | Status (2026-12-20) |
|---|---|---|---|---|
| **seL4** | Abstract spec → executable spec → C implementation → binary code | Isabelle/HOL | Binary machine code (in supported configurations), assuming assembly, boot code, machine interface, hardware, DMA | Active: verification pages updated 2026-12-18; "no functional correctness defects in verified code since the functional correctness proof completed in 2009" (project claim) |
| **HACL* / EverCrypt / ValeCrypt** | Low* source proofs in F* → KaRaMeL → C (generated C committed in repo) and F*→WebAssembly; ValeCrypt assembly proofs | F* | C and assembly source; C compiler, F* kernel, and extraction are trusted; KaRaMeL compilation proof is paper-only | HACL* repo: maintenance mode, frozen F* version; project site: deployments (project claim) |
| **Cogent file systems** | Cogent → C refinement (Isabelle) | Isabelle/HOL | C | Repo depends on Isabelle-2019 |
| **Bedrock2 + Kami** | bedrock2 logic → compiler → RISC-V bytes → Kami 4-stage pipelined processor → Bluespec → Verilog → FPGA | Coq | RISC-V machine code and a verified processor model; the IoT lightbulb demo | Work-in-progress |
| **Rupicola + Bedrock2** | Gallina → Bedrock2 → RISC-V (or C via Bedrock2 C printer) | Coq | Bedrock2 (RISC-V or C) | Research toolkit |
| **Verified Dafny subset** | Dafny subset → CakeML → machine code | HOL4 | Machine code via CakeML's 6 targets | CPP 2026 |

### 2.3 Named in the brief but not confirmed

| Name | Status |
|---|---|
| **Cobalt** (Coq to LLVM IR) | **[unverified]** No fetched source confirms it; see §6. |
| **VeRA** (brief said "verified register allocation") | Clarified in `javascript-engines-and-jit-verification.md`: VeRA (Brown et al., PLDI 2020) is SMT/Z3 verification of Firefox JIT range-analysis flow functions, not register allocation. |
| **K-LLVM, K-C, KJS, KCC** | **[unverified]** Only KWasm was confirmed; `github.com/runtimeverification/kcc` returned 404; see §6. |
| **Ironclad Apps, VAMOS** | **[unverified]** Not confirmed; see §6. |
| **mCertiKOS (CompCert-based)** | **[unverified]** Yale site unreachable; only indirect arXiv mentions; see §6. |

---

## 3. Per-project detail

### 3.1 CakeML (HOL4) — the most complete verified ecosystem

**What it is.** "CakeML is a functional programming language and an ecosystem of proofs and tools built around the language" (cakeml.org, fetched 2026-12-20). The language is "based on a substantial subset of Standard ML"; its formal semantics is specified in higher-order logic in HOL4 in a "functional big-step style" (cakeml.org, citing ESOP 2016).

**Pipeline and targets.**
- The site states that the verified CakeML compiler passes through "several intermediate languages" (12 intermediate languages in the ICFP 2016 CakeML backend paper) and targets machine code for 6 architectures. The most significant part is "the verified compiler backend", which "transforms an untyped AST to concrete machine code for one of 6 target architectures" and is "proved to only produce machine code that is compatible with the behaviours of the source programs".
- The repository README lists the compiler as including "lexing and PEG parsing, type inference, compilation to ASM assembly language, and code generation to x86, ARM, and more".
- Release notes for the latest release, **CakeML v3757** (feed entry dated 2026-12-10), state: "The 32-bit and 64-bit compilers have been fused into one (#1584). A single `cake` executable accepts `--target=` x64, arm8, mips, riscv, arm7 and ag32, defaulting to the arch it runs on." The release also records new source-language features (integer division/modulus with rounding modes, a defined NaN result, an `Assert` expression, a `PolyCompare` primitive, an `Eval` primitive with a new eval oracle).

**Frontends (both verified).**
- **Frontend 1, the translator**: "a proof-producing synthesis tool ... It generates CakeML AST from ML-like functions in HOL and proves that the generated AST has the same behaviour as the HOL function." The original version produced pure CakeML; "more recent versions can produce code that performs I/O and uses state, including local state" (cakeml.org, citing JFP 2014 and IJCAR 2018).
- **Frontend 2**: "a traditional parser followed by a type inferencer. Both of these have been proved sound and complete with respect to declarative specifications." For the parser this means the PEG parser "finds a correct parse tree if there exists one according to a traditional grammar" (POPL 2014); type inference soundness and completeness means "if the program can be typed, then the inferencer will find a type (which is the most general type)" (IFL 2015).

**Bootstrapping.** "The CakeML compiler has been bootstrapped inside HOL. By bootstrapped we mean that the compiler has compiled itself." The site explains that frontend 2 plus the backend is a HOL function that can be fed into the toolchain of frontend 1 and the backend, yielding "a verified binary that provably implements the compiler itself (with frontend 2)". Bootstrapped binaries are published as tar.gz GitHub releases; the mechanism is described in the POPL 2014 paper and the thesis cited on the site.

**FFI and I/O.** The repository's `semantics` directory includes "the semantics of FFI calls" alongside concrete syntax, abstract syntax, big-step (functional and relational) and small-step semantics, and the type system. The newer translator can synthesise I/O and state.

**Verified ecosystem items listed on the site (project claims).** Largest case study: the bootstrapped compiler. Others: a word frequency counter (tutorial), Unix-like `grep`, `sort`, `cat`, `diff`, `patch`, "an OpenTheory article checker", "a certificate checker for floating-point error bounds", "checkers for SAT proofs (DRAT/LPR) and many similar formats", and **Candle** — a verified implementation of HOL Light running on CakeML. Verified compilers built on top of CakeML: **Kalas** (a verified compiler for a choreographic language, ITP 2022), **Pancake** (a verified compiler for a systems programming language), **PureCake** (a verified compiler for a lazy Haskell-style functional language, PLDI 2023; inlining and specialisation ESOP 2024). The CPP 2026 verified Dafny-subset compiler (§3.4) is mechanised under `compiler/dafny` in the CakeML repository. The site does not quantify "how much of the ecosystem runs on CakeML"; it lists specific verified applications and compilers.

**Candle.** cakeml.org/candle describes Candle as "a fully verified interactive theorem prover for higher-order logic, more specifically: a fully verified clone of HOL Light running on top of CakeML". The project states: "We have proved an end-to-end correctness theorem for Candle that guarantees the soundness of the entire Candle system down to the machine code that executes at runtime. This theorem states that every exported fact produced by this machine-code program is valid in higher-order logic." The implementation "consists of a read-eval-print loop (REPL) that executes the CakeML compiler internally" and parses "the same variant of OCaml syntax as HOL Light"; the verification is in HOL4. Papers: JAR 2025 (Candle extended version; "Fast, Verified Computation for HOL ITPs"), ITP 2023, ITP 2022, and earlier JLAMP 2020, JAR 2016, ITP 2014/2013. Candle "requires a recent x86_64 Linux machine, a C compiler, and Make" and is hosted at github.com/CakeML/candle.

**Maturity and activity as of 2026-12-20.**
- Latest commit on `master`: 2026-12-18T01:25Z ("Merge pull request #1637 from CakeML/base-eq — Type-specific equality tests all the way to data_to_word"); other commits in the preceding days touch Candle ("fix exponential worst-case in vsubst", "Monomorphize equality in the Candle kernel", "Sketch fix for exponential vsubst behavior") and the compiler's `clos_op`.
- Several December 2026 commits carry LLM attribution lines: "Assisted-by: claude-opus-5-5[1m]" (commit 94a7651, "Fix cheats") and "Assisted-by: Claude Code (Opus 5.5)" (commit 5a9d787).
- Latest release: v3757 (feed dated 2026-12-10).
- Licence: BSD 3-Clause (repository LICENSE).
- Development is in HOL4 built on PolyML 5.7.1; `master` is the latest development version, `version1` and `version2` branches hold previous versions.

**Not confirmed:** performance relative to OCaml/GHC, person-year or line-count effort totals, and details of the garbage collector's verified status were not on the fetched pages (see §6).

---

### 3.2 CertiRocq (formerly CertiCoq) — verified compilation from Gallina to C and assembly

**What it is.** CertiRocq ("formerly CertiCoq"; certicoq.org) is "a compiler for Gallina, the specification language of the Rocq Prover". It "targets WebAssembly and Clight, a subset of the C language that can be compiled with any C compiler, including the CompCert verified compiler". The project's stated goal is "to build an end-to-end verified compiler for Gallina, bridging the gap between formally verified source programs and their compiled executables." The GitHub repository is titled "A Verified Compiler for Gallina, Written in Gallina". It is part of the DeepSpec project; current members listed are Andrew Appel, Yannick Forster, Joomy Korkut, Zoe Paraskevopoulou, Kathrin Stark and Matthieu Sozeau. Licence: MIT.

**Status of the proof (as of 2026-12-20).**
- The site (fetched 2026-12-20) says: "Large parts of the CertiRocq compiler have been verified whereas others are in the process of being verified."
- The project blog post "The CertiRocq Verified Compiler" (Zoe Paraskevopoulou, 2026-12-04) states: "As of December 2026, this proof covers every pass of the compiler, from the Rocq program to the C code. A second proof connects CertiRocq's theorem with CompCert's, providing a verified pipeline from Rocq all the way to assembly language." It adds: "The first end-to-end proof of its correctness was completed this week, with the help of LLM agents", and "It completed the end-to-end theorem, which was merged on December 1." The project started in 2014.
- The repository's latest commit on `main` is 2026-12-19T14:10Z (PR #305, "Fix linking and remapping bugs in RemapBig, RemapString and PrimBytes"), so the project is active.

**The pipeline (blog, 2026-12-04).**
1. **Quoting** from the Rocq program into MetaRocq's *Template* syntax tree, then to *PCUIC*.
2. **Erasure** (PCUIC → λ□) — "MetaRocq proves erasure correct" (the site cites "Coq Coq Correct!", POPL 2021), though the blog's footnote lists the typed erasure as relying on unproved assumptions about eta-expansion.
3. **ANF conversion** (λ□ → λANF); a CPS route also exists.
4. **Optimizations and flattening** (λANF → flattened λANF): "14 distinct passes" including uncurrying, inlining, lambda lifting, shrink reduction, closure conversion, hoisting and dead-parameter elimination, plus "eight new passes" added in late 2026 (lifting constant computations, specializing function arguments, avoiding closure building, etc.).
5. **C code generation** (flattened λANF → Clight): "generates C code in which values live in a heap managed by a garbage collector". The blog notes "The C code can then be compiled with CompCert, GCC, Clang, or really any C compiler. CertiRocq also has a WebAssembly backend, which this post does not cover."

**The end-to-end theorem.** The blog quotes `CertiRocq_C_correct` from `theories/Codegen/pipeline_correctness_C.v`. In the blog's words, it guarantees "if a well-typed Rocq program evaluates to a value, then the C code that CertiRocq generates for it returns the same value, unless the garbage collector runs out of memory and aborts." For first-order results (numbers, booleans, lists, trees) the C code computes "exactly the tree of constructors that Rocq computes"; for function results the theorem "does not say what the closure computes". Hypotheses include: the program is well-typed; it is compiled "with the verified passes only"; it uses no registered primitives and no inductive types remapped by `CertiRocq Extract Inductives`; and the garbage collector, pointer test and memory set-up meet their specifications. `verified_options o` appears as a hypothesis in the quoted statement.

**Down to assembly.** A second theorem, in `theories/Compiler/compile_io_correct.v`, "composes CertiRocq's proof with CompCert's": for a function `f : A -> B` on first-order data, CertiRocq generates a whole C program reading a value from stdin and printing `f a`; the assembly code generated by CompCert prints exactly `f a` and exits with code 0, or runs out of memory.

**Stated assumptions and limitations (blog).**
- *The runtime*: the garbage collector and pointer test are written in C and assumed to meet specifications. "The garbage collector has its own correctness proof [12, 13], but the two proofs are not connected yet."
- *Quoting, printing and running the compiler*: quoting into MetaRocq and printing Clight are done by OCaml and are unverified. "CertiRocq itself is a Rocq program that has to be compiled to run. Its standard plugin runs it as OCaml code produced by Rocq's extraction, the same unverified route that CertiRocq replaces for your programs. CertiRocq can also compile itself through the bootstrapped plugin that runs the C code that CertiRocq generates for its own pipeline."
- *Termination and separate compilation*: the theorem concerns whole programs that evaluate to a value; the λ□-to-Clight part preserves divergence and supports separate compilation, "but the end-to-end theorem does not state these properties yet."
- The blog's footnote 2 lists passes without a proof: the CPS conversion (used instead of ANF), MetaCoq's typed erasure (unproved eta-expansion assumptions), and inductive-type remapping.

**Performance (project's own preliminary measurements, blog table; Apple M5 Max, times in ms; "last column divides the time with the new passes by the time of flambda").** These are project claims, not re-measured here:

| Program | C compiler | CertiRocq | + new passes | ocamlopt | flambda -O3 | Ratio |
|---|---|---|---|---|---|---|
| CertiRocq compiling itself | clang -O2 | 82,500 | 69,400 | 62,100 | 61,300 | 1.13 |
| CertiRocq compiling itself | CompCert | 123,300 | 98,500 | 62,100 | 61,300 | 1.61 |
| VeriStar, hard problem | clang -O2 | 9.71 | 4.91 | 6.10 | 5.96 | 0.82 |
| VeriStar, hard problem | CompCert | 14.1 | 7.35 | 6.10 | 5.96 | 1.23 |
| Graph coloring | clang -O2 | 4.80 | 3.68 | 3.08 | 2.89 | 1.28 |
| Graph coloring | CompCert | 5.98 | 3.98 | 3.08 | 2.89 | 1.38 |

The blog summarises: with the new passes and clang -O2, CertiRocq is faster than OCaml-flambda on VeriStar (0.82×) and slower on the other two (1.13×, 1.28×); "Compiling the generated C code with CompCert instead of clang makes the times with the new passes 8% to 50% slower."

**AI-assisted proof engineering (project account, blog).** ANF conversion: Claude Code (Opus 4.6) wrote a 6,000-line proof in about four days (February 2026). New optimizations: eight passes written in one day (Fable 5.2); five proved correct in about four hours and 7,700 lines; for the other three "it found a small program whose behavior the pass changes. These three passes were wrong as written"; all fixed and proved, proofs totalling about 16,700 lines. C code generator: the old generator's proof "was never completed: when we deleted it, it still had 5 admitted lemmas and 20 unproved cases"; the new generator (about 900 lines of Rocq) and its proof (about 8,700 lines, no admitted lemmas) were written with agents in November 2026. The blog's closing line: "Writing proofs is no longer the hard part. What remains is deciding what to prove."

**Garbage collector.** certicoq.org lists "Verification of a Generational Garbage Collector" (Wang, Stark, Appel; arXiv:2609.13186, December 2026) and "AI-Assisted Completion of CertiGC Proofs: An Experience Report" (Wang; arXiv:2606.21167, June 2026). The blog says the GC's proof is not yet connected to the compiler's theorem. Other listed publications include "A Verified Foreign Function Interface between Coq and C" (POPL 2025), "Compiling with Continuations, Correctly" (OOPSLA 2021), "Compositional Optimizations for CertiCoq" (ICFP 2021), and "Machine-Generated, Machine-Checked Proofs for a Verified Compiler (Experience Report)" (ICFP 2026).

**History note.** The old repository path `github.com/princeton-vl/CertiCoq` returned 404; the project now lives at `github.com/CertiRocq/certirocq`.

---

### 3.3 seL4 — verified from specification to binary (Isabelle/HOL)

**The proof stack.** sel4.systems/Verification describes "Machine-checked mathematical proofs from high-level specifications to binary code, for strong properties ranging from functional correctness to absence of information leakage." The proofs page lists the top-level properties:
- **Functional correctness**: "the C code of all verified configurations of seL4 behaves precisely as specified in the seL4 specification and nothing more."
- **Binary correctness**: "in the configurations that support this property, the binary machine code running on the processor correctly implements the behaviour of the C code assumed in the functional correctness proof. By extension, this means the binary code implements precisely the behaviour of the specification, and nothing more."
- **Security**: in configurations that support it, the specification (and by extension the kernel code) prevents an application from modifying data without authorisation (integrity), interfering with resource access (availability), or learning information without authorisation (confidentiality) — together, isolation of components.
- **System initialisation**: the capDL specification language and a user-level system initialiser configure the system to provably conform to a description at boot time, in configurations supporting verified system initialisation.

**Where the chain ends and what it assumes.** The assumptions page summary on the Verification index lists: "assembly code, boot code, machine interface, hardware, and DMA. This is where manual validation and scrutiny can focus on." The proofs page notes "not all properties are available on all platforms and all configurations" and points to a list of verified configurations. The proofs use Isabelle/HOL, which the page describes as "engineered to minimise the code that needs to trusted for the proof to be correct".

**Evidence and claims (project claims on the seL4 site).** "There have been no functional correctness defects in verified code since the functional correctness proof completed in 2009 — more than 15 years of tests, use, and deployment." The verified kernel is described as "the entire 10,000 lines of verified code". The site is candid that unverified configurations (multicore SMP, x64 VT-x virtualisation extensions), hardware assumptions, compiler assumptions and unverified boot code have had defects. Test suites exist alongside the proofs: performance tests (sel4bench) and functional tests (sel4test).

**CompCert as evidence on the same page.** The proofs page quotes the PLDI 2011 Csmith paper on CompCert: "the middle-end bugs we found in all other compilers are absent ... CompCert is the only compiler we have tested for which Csmith cannot find wrong-code errors ... we have devoted about six CPU-years to the task."

**Status.** Verification pages carry a date of 2026-12-18. **Not fetched:** the mechanism by which binary correctness is proved (e.g., translation validation), the effort in person-years, and the full assumptions page (§6).

---

### 3.4 Dafny and verified Dafny tools

**The production toolchain.** dafny.org describes Dafny as "a verification-aware programming language that has native support for recording specifications and is equipped with a static program verifier", which "compiles Dafny code to familiar development environments such as C#, Java, JavaScript, Go and Python (with more to come)". The GitHub README says Dafny "can compile your code to C#, Go, Python, Java, or JavaScript (more to come!)". Neither fetched page mentions a C++ backend, and neither claims the compiler or verifier is verified. The CPP 2026 paper abstract says outright: "Dafny is a verification-aware programming language that comes with a compiler and static program verifier. However, neither the compiler nor the verifier is proved correct; in fact, soundness bugs have been found in both tools."

**Verified VCG and verified compiler for Dafny (CPP 2026).** Nezamabadi, Myreen and Tan (arXiv:2512.05262, submitted 2025-12-04; "To be published in CPP 2026", DOI 10.1145/3779031.3779092). From the abstract:
- They "present a functional big-step semantics for an imperative subset of Dafny and, based on this semantics, a verified verification condition generator (VCG) and a verified compiler for Dafny."
- The subset "includes mutually recursive method calls, while loops, and arrays" — "significant enough to cover challenging examples such as McCarthy's 91 function and array-based programs that are used when teaching Dafny."
- "The verified VCG allows one to prove functional correctness of annotated Dafny programs, while the verified compiler can be used to compile verified Dafny programs to CakeML programs. From there, one can obtain executable machine code via the (already verified) CakeML compiler, all while provably maintaining the functional correctness guarantees that were proved for the source-level Dafny programs."
- "Our work has been mechanized in the HOL4 theorem prover."

The arXiv comment gives the mechanisation location: `github.com/CakeML/cakeml/tree/751ecd45c16b11ee0c3fd1280be7a6d798b5c457/compiler/dafny` (a directory in the CakeML repository). A CPP 2026 talk with the same title appears in search-result metadata.

**Classification.** The CPP 2026 subset compiler and VCG are **verified** (HOL4, composing with CakeML's verified compiler to machine code). The Dafny production backends to C#, Java, JavaScript, Go and Python are **not verified**; the fetched sources make no "validated" claim either. Search-result metadata (YouTube listings, not fetched) indicates a Dafny 2024 workshop talk "Randomised Testing of the Dafny Compiler" (Donaldson, Sheth, Tristan, Usher) and Dafny 2025 talks on Rust code generation and on Dafny as a verification-aware intermediate language; these are listed as leads in §6, not as facts.

---

### 3.5 F*, Low*, KaRaMeL, HACL*, Vale, EverCrypt

**KaRaMeL (formerly KReMLin).** The repository README describes KaRaMeL as "a tool that extracts an F* program to readable C code". It applies when "the F* program verifies against a low-level memory model that talks about the stack and the heap; if it is first-order; if it obeys certain restrictions (e.g. non-recursive data types)". Crucially for labelling: "This work has been formalized on paper. We state that the compilation of such F* programs to C preserves semantics. We start from Low*, a subset of F*, and relate its semantics to CompCert's Clight." The ICFP 2017 paper (arXiv:1703.00053) "provides an overview of KaRaMeL as well as a paper formalization of our compilation toolchain". **So KaRaMeL is not machine-verified**: the source proofs in F* are verified, the F*-to-C compilation is only formalised on paper, and F*'s own extraction/checker and the C compiler sit in the trusted base. The README also states the project wrote "120,000 lines of Low* code, implementing the TLS 1.3 record layer". Licence: Apache 2.0 and MIT.

**HACL*.** The repository README (fetched 2026-12-20) says: "This repository contains verified code for a library of modern cryptographic algorithms, including Curve25519, Ed25519, AES-GCM, Chacha20, Poly1305, SHA-2, SHA-3, HMAC, and HKDF... The code for all of these algorithms is formally verified using the F* verification framework for memory safety, functional correctness, and secret independence (resistance to some types of timing side-channels)." The algorithms are "written in a subset of F* called Low* and compiled to C using a compiler called KaRaMeL"; "The compiler generates efficient, readable, standalone C code"; "HACL* can also be compiled to WebAssembly." The README carries a status warning: "HACL* is in maintenance mode, meaning it will not receive new features or undergo major evolutions" and "builds and verifies using a frozen F* version, prior to the removal of the Low* toolchain." Licence: Apache 2.0; the generated C code is also released under MIT. (The README also says "it is under active development", contradicting "maintenance mode"; the maintenance-mode warning is at the top.)

**Vale/ValeCrypt.** Per the same README: "ValeCrypt provides formally verified high-performance cryptographic code for selected primitives in assembly language. It relies on the Vale tool to produce code and proofs in F*. Vale supports multiple platforms and proves that its implementations are memory safe, functionally correct, and that timing and memory accesses are secret independent." (The Vale repository itself was not fetched.)

**EverCrypt.** "a high-performance, cross-platform, formally verified modern cryptographic provider that packages implementations from HACL* and ValeCrypt, and automatically picks the fastest one available, depending on processor support and the target execution environment (multiplexing)" and offers an "agile" API.

**Deployment (project claim on hacl-star.github.io).** "Code from HACL*, ValeCrypt and EverCrypt is deployed in several production systems, including Mozilla Firefox's NSS, the Linux kernel, mbedTLS, the Tezos blockchain, the ElectionGuard Electronic Voting SDK, and the Wireguard VPN." The same page adds: "HACL*, Vale, and EverCrypt remain ongoing research projects and should be treated as such." No independent source for the deployment list was fetched.

**How the claim is worded, summarised.** HACL*/EverCrypt claims are *source-level verification* in F* plus *C code generated by KaRaMeL*; the compilation step's correctness rests on a paper formalisation, not a machine-checked proof. That is the wording distinction the wiki should keep.

---

### 3.6 Lean 4 — self-hosted compiler, verified kernel work only

**The compiler.** The `leanprover/lean4` repository is the "Lean 4 programming language and theorem prover". Its directory listing includes a `stage0` directory (last updated 2026-12-19, "chore: update stage0"), `src`, `tests`, `doc`; recent commits on 2026-12-19/20 include CI changes for "bundled checkers `con-leche` and `con-ron`" and a "rebootstrap check", and performance work in `Expr`. This is consistent with a self-hosted, bootstrapped compiler in active development. No fetched page states the compiler's target languages, and **no fetched source claims the Lean 4 compiler is verified**. The Lean website states: "Lean's minimal trusted kernel guarantees absolute correctness in mathematical proof, software and hardware verification" — a claim about the kernel, not the compiler. The site's Lean "use cases" (Mathlib; Aeneas for Rust verification; AWS Cedar, "verification-guided development ... executable models in Lean, proving security properties, and validating them against production code through differential testing") do not involve a verified compiler.

**Lean4Lean.** `github.com/digama0/lean4lean` is "an implementation of the Lean 4 kernel written in (mostly) pure Lean 4", "derived directly from the C++ kernel implementation" and therefore, the README warns, "likely shares some implementation bugs with it (it's not really an independent implementation)". "The project also houses some metatheory regarding the Lean system, in the same general direction as the MetaCoq project." The build targets are `Lean4Lean.Theory` (Lean metatheory and properties) and `Lean4Lean.Verify`, "the proof that the `Lean4Lean` implementation satisfies the `Lean4Lean.Theory` abstract specification". The `lean4lean` executable is an external checker that checks `.olean` files; the repo includes `bugs-found.md` (kernel bugs uncovered) and `divergences.md` (deliberate divergences from Lean's C++ kernel). So the verified artefact is a *kernel/type-checker implementation relative to a Lean formalisation*, not the compiler.

**Trusted boundary.** Per the fetched sources, Lean's trusted base at the level of the proof assistant is the kernel; the compiler (Lean → IR → target) is not covered by Lean4Lean. How Lean 4 native code is produced and what is trusted in that step was not established from fetched pages (§6).

---

### 3.7 K framework and KWasm

**K.** kframework.org describes K as "a rewrite-based executable semantic framework in which programming languages, type systems and formal analysis tools can be defined using configurations and rules", with Matching Logic (UIUC) as the foundation linked from the site. The GitHub repository ("K Framework Tools 7.0") says "The K Framework is a tool for designing and modeling programming languages and software/hardware systems... The K Framework includes tools for compiling K specifications to build interpreters, model checkers, verifiers, associated documentation, and more." Build prerequisites include JDK 17+, LLVM 15+, Z3 4.12.1 and Haskell Stack, on x86-64 Linux-like systems.

**What is mechanised versus generated.** K semantics are executable rewrite definitions; `kompile` generates interpreters/tools from them using two backends: an LLVM backend for concrete execution and a Haskell backend for symbolic reasoning and proofs. Nothing on the fetched K or K-repo pages claims a machine-checked proof of the K toolchain, the compiler pipeline, or the generated interpreters. The K pages describe an executable-semantics framework, not a proof assistant. Whether any K-based compiler is verified: **not confirmed** (§6).

**KWasm.** `github.com/runtimeverification/wasm-semantics` is "KWasm: Semantics of WebAssembly in K". The README: "This repository presents the formal semantics of WebAssembly. KWasm is a mature and production-ready semantics for WebAssembly, actively developed and maintained since 2019" (project claim). It defines the data, numeric operator rules and transition rules of WebAssembly in K files; tests run via `./kwasm run`, proofs via `./kwasm prove`, with `--backend llvm` for concrete execution and `--backend haskell` for proofs.

**Not confirmed:** K-LLVM, K-C, KJS, KCC (the K-based C compiler) and how KCC was validated. `github.com/runtimeverification/kcc` returned 404. See §6.

---

### 3.8 Vellvm and verified work on LLVM IR

**What Vellvm is.** The project home page: "Vellvm is a specification of LLVM IR implemented in Rocq. The Vellvm framework provides an abstract semantics aimed at *formal verification* of LLVM-based software and optimizations passes, along with an *executable interpreter* suitable for running LLVM IR code for testing purposes. The interpreter is proved to be a valid refinement of the spec." The GitHub repository describes it as "an ongoing project aiming at the formal verification in the Rocq proof assistant of a compilation infrastructure inspired by the LLVM compiler" (built with Rocq 9.1.1, OCaml 4.14.1). It is developed at the University of Pennsylvania with Inria collaborators.

**Verified artefacts (from the research page).**
- "Formalizing the LLVM Intermediate Representation for Verified Program Transformations" (POPL 2012).
- "Formal Verification of SSA-Based Optimizations for LLVM" (PLDI 2013) — the verified SSA-based work the brief asks about.
- "Mechanized Verification of Computing Dominators for Formalizing Compilers" (CPP 2012), and Jianzhou Zhao's 2013 PhD dissertation "Formalizing an SSA-based Compiler for Verified Advanced Program Transformations".
- "Modular, Compositional, and Executable Formal Semantics for LLVM IR" (ICFP 2021).
- "A Two-Phase Infinite/Finite Low-Level Memory Model" (ICFP 2024).
- "Vellvm: Formalizing the informal LLVM (Experience Report)" (NFM 2025).
- Underlying framework papers: Interaction Trees (POPL 2020), Choice Trees (POPL 2023 / JFP 2025), "Formal Reasoning About Layered Monadic Interpreters" (ICFP 2022).

**Status and news.** "Vellvm 3.0 Released!" (2026-07-07); "Better Support for UB" (2026-10-29); an LLVM Formal Specifications Working Group talk (2026-11-16). Projects listed as related: Interaction Trees, CTrees, Helix (a Rocq DSL compiling to Vellvm), DeepSpec.

**Not a compiler.** Vellvm is a semantics and verification infrastructure plus verified passes, not an end-to-end verified compiler. A verified *alias analysis* is not named on the fetched research page (the verified passes listed are SSA-based optimizations and dominators) — §6.

---

### 3.9 System-level chains that depend on compilation

**Cogent (Isabelle/HOL).** `github.com/au-ts/cogent` (redirected from `NICTA/cogent`), "Cogent: Code and Proof Co-Generation". The repository holds: the `cogent` compiler; `c-refinement`, "Isabelle/HOL theories and proof procedures for Cogent-C refinement"; systems implemented in Cogent, including two file systems (`impl/fs/bilby`, `impl/fs/ext2`); and proof instructions. Building the "compilation correctness proof for ext2" or BilbyFs requires AutoCorres, `L4V_ARCH=ARM` and `isabelle build ... Ext2_AllRefine` / `BilbyFs_AllRefine`, with estimated time "120 CPU hours" each. The framework "depends on Isabelle-2019". A collaborator tool, Gencot, translates C code to Cogent. The chain ends at C refinement; nothing on the fetched page extends the proof to machine code. Licence and current activity were not fetched.

**Bedrock2 (Coq).** README: "A work-in-progress language and compiler for verified low-level programming... One piece of the puzzle is a verified compiler targeting RISC-V. The source language itself is also equipped with a simple program logic for proving correctness of the source programs. It is not ready yet, at least for most uses." The source language is C-like with word-typed data and a byte memory model; function pointers, recursive functions and non-terminating programs (except the top-level event loop) are deliberately unsupported. The compiler pipeline (from the README):

```
Syntax.cmd
  ↓ FlattenExpr
FlatImp.stmt string
  ↓ RegAlloc
FlatImp.stmt Z
  ↓ Spilling
FlatImp.stmt Z
  ↓ FlatToRiscv
list Instruction
  ↓ instrencode
list byte
```

Correctness theorem `compiler.Pipeline.compiler_correct`: "If all high-level executions satisfy `post`, running the compiled functions from a 'good' initial RISC-V machine leads only to machines whose memory and I/O trace satisfy `post`." An event-loop interface is proved via an invariant ("establish/preserve/use pattern"). The repository is an umbrella integrating `riscv-coq`, `bedrock2`, `compiler`, a Kami 4-stage pipelined RISC-V processor (extracted to Bluespec, compiled to Verilog, run on an FPGA) and an `end2end` theorem about a concrete "IoT lightbulb" program. The compiler uses big-step omnisemantics throughout.

**Rupicola (Coq).** `github.com/mit-plv/rupicola`, titled "Gallina to Bedrock2 compilation toolkit"; the README calls it "a relational-compilation toolkit. It lets you build customized compilers that translate (low-level) functional programs into imperative code". The design and implementation are described in a PLDI 2022 paper (DOI 10.1145/3519939.3523706) and Clément Pit-Claudel's PhD dissertation. Examples include CRC32, branchless UTF-8 decoding, an IP checksum, Murmur3 and L64X128; generated code is Bedrock2, printed as C via Bedrock2's C printer (`ToCString.c_module`) for benchmarking against handwritten C. The fetched README does not state a single top-level correctness theorem (see §6).

**CertiKOS / mCertiKOS — [unverified].** The Yale FLINT page (`flint.cs.yale.edu/certikos/`) was unreachable. Two arXiv papers mention CertiKOS: "From C to Interaction Trees" (CPP 2019, arXiv:1811.11911) describes CertiKOS as the OS whose behaviour is axiomatised in a verification of a networked C server, and says the main theorem connects a specification to "the CompCert semantics of the C program"; a 2019 drone-architecture paper (arXiv:1905.06768) calls CertiKOS "a formally verified operating system kernel". Neither confirms the mCertiKOS/CompCert chain described in the brief. Recorded in §6.

**Ironclad Apps and VAMOS — [unverified].** Not confirmed from any fetched source; the arXiv query returned unrelated papers. Recorded in §6.

---

### 3.10 Verified compilation for domain languages

**Fiat-Crypto (Coq).** Repository title: "Fiat-Crypto: Synthesizing Correct-by-Construction Code for Cryptographic Primitives". The README: "The Coq development builds binary compilers that generate code using some implementation strategy. The parameters (modulus, hardware multiplication input bitwidth, etc.) are specified on the command line of the compiler. The generated C code is written to standard output." Strategies: saturated-solinas, unsaturated-solinas, word-by-word-montgomery, dettman-multiplication, solinas-reduction, base-conversion. Outputs: C files under `fiat-c/src/`; Bedrock2/C files under `fiat-bedrock2/src/`; the repository also carries `fiat-go`, `fiat-java`, `fiat-rust`, `fiat-zig` and `fiat-amd64` directories, and submodules `rewriter` and `rupicola`. The generator binaries are "extracted OCaml code for the standalone binaries" (or Haskell). Requires Coq 9.0+ (Rocq standard library 9.1+). Licence: MIT, Apache-2.0 or BSD-1-Clause. Cited papers: "Simple High-Level Code For Cryptographic Arithmetic — With Proofs, Without Compromises" (S&P 2019), plus MIT theses on the field-arithmetic and elliptic-curve libraries and the reflective rewriting pipeline. The fetched README does not state the exact correctness theorem or what is assumed about the extracted generator binaries and C compiler (see §6).

**Jasmin.** `github.com/jasmin-lang/jasmin`: "Jasmin denotes both a language and a compiler designed for writing high-assurance and high-speed cryptography. Jasmin implementations aim at being efficient, safe, correct, and secure." MIT licence (documentation CC-BY 4.0), installable via opam/nix/APT/AUR, with documentation on readthedocs and a Formosa-Crypto Zulip. The fetched page does not state which parts of the compiler are verified; **[unverified]** on that point (§6). (The prompt's description of Jasmin as "verified assembly" is consistent with the project's positioning but was not confirmed from a fetched source.)

**Vale.** See §3.5: per the HACL* README, Vale produces code and proofs in F* for assembly-level crypto and proves memory safety, functional correctness and secret independence of timing and memory accesses.

**Garbage collectors.** CertiRocq's project site lists a 2026 proof of a generational garbage collector (arXiv:2609.13186; see §3.2) and an experience report on AI-assisted completion of its proof (arXiv:2606.21167); the blog says the collector's specification is not yet connected to the compiler theorem. Whether the CakeML compiler proof covers the CakeML runtime's garbage collector in detail was not established from the fetched pages (§6).

**Verified instruction selection and verified parsers.** The only confirmed verified parser in this survey is CakeML's PEG parser, proved sound and complete against a declarative grammar (POPL 2014), paired with a verified type inferencer (IFL 2015). A search-result title, "Scaling Certified Instruction Selection For LLVM IR Through Bitblasting" (EuroLLVM 2026), appeared in search metadata but the page was not fetched (§6).

---

### 3.11 How proof assistants themselves export code

**Coq/Rocq extraction to OCaml.** The CertiRocq blog (2026-12-04) gives the clearest confirmed account: "The usual way to run a Rocq program is through *extraction*. Rocq translates the program to OCaml (or Haskell, or Scheme), and a compiler for that language turns it into machine code. Neither step is verified. The extraction, the compiler of the target language, and its runtime all become part of the trusted computing base." It adds: "Rocq's extraction alone is about 9,200 lines of OCaml, and the OCaml compiler is much larger. A bug in any of them can produce an executable that does not do what the proof says." Two examples are cited: rocq#18827 (extraction turns an infinite stream into a loop, reported 2024, still open) and ocaml#15443 (a `match` on an integer takes the wrong branch, reported 2026-12-01). The blog's footnote says "The MetaCoq project provides a verified extraction to OCaml, but Rocq 9.3 still ships with the unverified one." CertiRocq is the verified alternative for compiling Rocq programs, and its own standard plugin still runs as extracted OCaml unless the bootstrapped plugin is used.

**Isabelle code generation.** Not fetched; recorded in §6.

**Lean 4 native compilation.** Confirmed only that Lean 4 is a self-hosted compiler (`stage0` in the repository) and that its website places trust in "Lean's minimal trusted kernel"; no fetched source describes what the Lean 4 code-generation path trusts, and no verified Lean 4 compiler was confirmed (§6).

**F* to C.** KaRaMeL's compilation from Low* to C is formalised on paper only (§3.5); the verified layer is the F* source proof.

---

### 3.12 Proof-engineering economics

What the fetched sources state (no effort figures were invented; missing ones are in §6):

| Project | Effort evidence from fetched sources |
|---|---|
| **CertiRocq** | Project started 2014; first end-to-end correctness proof completed early December 2026, merged 2026-12-01 (blog). Proof sizes reported: ANF conversion proof 6,000 lines; the eight new λANF passes' proofs about 16,700 lines; new C code generator about 900 lines of Rocq with about 8,700-line proof; the deleted old C code generator's proof was about 10,800 lines and was never completed (5 admitted lemmas, 20 unproved cases). |
| **CakeML** | No person-year or line-count figure on the fetched pages. Facts: 12 intermediate languages (ICFP 2016), 6 architectures, bootstrapped compiler; POPL 2014 paper received the "Most Influential POPL Paper Award" at POPL 2024 (cakeml.org news). |
| **seL4** | No person-year figure on the fetched pages. Facts: "the entire 10,000 lines of verified code"; functional correctness proof completed 2009; more than 15 years without a functional correctness defect in verified code (project claim); proofs in Isabelle/HOL. |
| **CompCert** | Out of scope here (sibling document). The seL4 proofs page quotes the PLDI 2011 Csmith study: "we have devoted about six CPU-years to the task" of trying to find wrong-code errors in compilers, and CompCert was the only one in which Csmith could not find them. |

**[inference] What this implies for verifying a new compiler.** (a) End-to-end effort is measured in years to a decade for a rich source language (CertiRocq: 2014–2026) unless a verified backend is reused: the cheaper pattern across this survey is to reuse CakeML, CompCert or Bedrock2 and prove only the front-end translation (the CPP 2026 Dafny work compiles to CakeML; PureCake, Pancake and Kalas are built on CakeML; CertiRocq composes with CompCert). (b) The expensive, reusable asset is the *framework*: CertiRocq's compositional proof framework for λANF passes made each new optimisation cheap to prove once its specification was fixed; the blog concludes "Writing proofs is no longer the hard part. What remains is deciding what to prove." (c) In 2026, LLM agents visibly reduced the human time for proof writing (CertiRocq blog; CakeML commits), but the CertiRocq account also shows proof attempting is what caught three wrong optimisations — a verification dividend independent of who writes the proofs. (d) A new compiler still needs a mechanised source semantics, a correctness statement (including what is excluded), and an explicit enumeration of the trusted runtime/FFI/GC/assembler/C-compiler assumptions; those design decisions dominate the cost.

---

## 4. Gaps and observations

1. **No verified JavaScript-to-C++/C# converter exists in the fetched literature.** Across every fetched source, the verified source languages are CakeML (SML subset), Gallina, an imperative Dafny subset, Cogent, bedrock2, Low*, and Jasmin/Vale assembly; targets are machine code (x86-64, ARM, RISC-V, MIPS, ag32), C/Clight, RISC-V bytes, or Bedrock2. None of the sources reports a verified converter from JavaScript, or a verified compiler targeting C++ or C#. **[inference]** A converter from JavaScript to C++/C# sits outside every verified chain found here; its correctness claims are, at best, tested.

2. **Verified compilation always stops at a named trust boundary.** The sources are explicit about what remains assumed:
   - CertiRocq: runtime garbage collector and pointer test specifications; unverified quoting/printing; unverified OCaml extraction for the standard plugin; excluded passes.
   - seL4: assembly code, boot code, machine interface, hardware, DMA.
   - HACL*/KaRaMeL: paper-only compilation correctness, F* toolchain, C compiler.
   - Bedrock2: the processor model (Kami) and the path from Bluespec/Verilog to FPGA.
   - CakeML: FFI calls are modelled in the semantics; the generator-to-executable path uses the verified compiler, and Candle's theorem is stated over a kernel-controlled FFI channel.
   **[inference]** For any JS-to-C++/C# converter, the analogous boundary (JS semantics including dynamic property access and `eval`, the C++/C# runtime's undefined behaviour, the host C#/C++ compiler) would need the same explicit treatment before "verified" could mean anything.

3. **"Verified compiler" headlines hide three different things.** Mechanically verified compiler with a machine-checked proof (CakeML, CertiRocq, Bedrock2, the Dafny-subset compiler); formally specified on paper with source-level proofs (KaRaMeL, and the HACL* claim built on it); and kernel-only verification (Lean4Lean). The wiki should keep these apart.

4. **Reuse of a verified backend is the economical pattern.** CakeML hosts PureCake, Pancake, Kalas and the CPP 2026 Dafny-subset compiler; CompCert is the second half of CertiRocq's assembly-level theorem; Bedrock2 underpins Rupicola and a Fiat-Crypto output mode. A new front-end proof is tractable; a new backend to machine code is a multi-year undertaking.

5. **Cross-language breadth is narrow and each project is bespoke.** The verified systems with mechanised semantics are small, precisely delimited languages. The mechanisms that make JavaScript hard to model (dynamic typing, prototypes, exceptions, GC, `eval`) are handled in production JS-to-native compilers (outside this survey's verified sources) by an embedded interpreter or runtime. **[inference]** No verified treatment of those JavaScript features was found in this survey.

6. **The 2026 trajectory is LLM-assisted proof completion.** Both the CertiRocq blog and CakeML's December 2026 commit messages document agent-written proofs, with human specification design and review. The CertiRocq account's "three of eight passes were wrong as written and the prover found it" is the strongest concrete evidence in the fetched sources for formal verification as a safeguard for generated code.

7. **Dafny is the clearest case of a verification-aware language whose compilers are not verified.** The language verifies programs against specifications, but its C#, Java, JavaScript, Go and Python backends are unverified, and the CPP 2026 verification effort targets a CakeML backend for a subset instead. This is directly relevant to the wiki's JavaScript-converter topic: a verification-aware source language does not by itself make its C++/C#/JS back ends verified.

8. **Project claims to label carefully in the wiki:** HACL*'s deployment list (project site; "remain ongoing research projects"); KWasm "mature and production-ready"; CakeML's list of "verified applications" and the site's performance/assurance statements; seL4's "no functional correctness defects since 2009" and "10,000 lines"; CertiRocq's preliminary performance table.

---

## 5. Sources

All URLs below were fetched on 2026-12-20 (UTC) through the mx-agent-remote bridge.

1. https://cakeml.org/ — CakeML overview: language (SML subset), HOL4 functional big-step semantics, verified backend to machine code for 6 architectures through several (12 per ICFP 2016) intermediate languages, two verified frontends, bootstrapping, Candle, verified applications, PureCake/Pancake/Kalas, POPL 2014 award.
2. https://github.com/CakeML/cakeml — repository structure (compiler, semantics incl. FFI semantics, translator, candle, pancake, unverified tools), HOL4/PolyML 5.7.1, BSD 3-Clause licence.
3. https://github.com/CakeML/cakeml/commits/master.atom — latest commit 2026-12-18; LLM-assisted commit messages ("Assisted-by: Claude Code (Opus 5.5)"); Candle and compiler activity.
4. https://github.com/CakeML/cakeml/releases.atom — release v3757 (feed dated 2026-12-10); single `cake` executable with `--target=` x64, arm8, mips, riscv, arm7, ag32.
5. https://cakeml.org/candle/ — Candle: verified HOL Light on CakeML, end-to-end soundness theorem to machine code, verification in HOL4, papers (JAR 2025, ITP 2023/2022), x86_64 Linux requirement.
6. https://certicoq.org/ — CertiRocq (formerly CertiCoq): Gallina compiler, targets WebAssembly and Clight, verification status wording, members, publications list (CertiGC papers, FFI POPL 2025, ICFP 2026 experience report), MIT licence.
7. https://zoep.github.io/blog/2026/12/04/certirocq-verified-compiler/ — The CertiRocq Verified Compiler: end-to-end proof completed Dec 2026 (merged 2026-12-01), theorem statement and hypotheses, pipeline passes, limitations (GC, quoting, exclusion), performance table, LLM-assisted proof details, Rocq extraction 9,200 lines, rocq#18827, ocaml#15443, MetaCoq verified extraction footnote.
8. https://github.com/CertiRocq/certirocq — repository "A Verified Compiler for Gallina, Written in Gallina"; directory list (bootstrap, theories, runtime, plugins); LICENSE.md present.
9. https://github.com/CertiRocq/certirocq/commits/main.atom — latest commit 2026-12-19.
10. https://kframework.org/ — K framework description, Matching Logic link, resources.
11. https://github.com/runtimeverification/k — "K Framework Tools 7.0"; K as modelling tool; generated interpreters/model checkers/verifiers; build deps (JDK 17+, LLVM 15+, Z3 4.12.1, Haskell); no verification claim.
12. https://github.com/runtimeverification/wasm-semantics — KWasm: semantics of WebAssembly in K; maintained since 2019; LLVM and Haskell backends; proof commands.
13. https://dafny.org/ — Dafny description; compilation targets C#, Java, JavaScript, Go, Python.
14. https://github.com/dafny-lang/dafny — Dafny README; targets C#, Go, Python, Java, JavaScript; no mention of C++.
15. https://arxiv.org/search/?query=%22Verified+VCG+and+Verified+Compiler+for+Dafny%22&searchtype=all — located the paper; arXiv announcement December 2025; CPP 2026; mechanisation path in CakeML repo.
16. https://export.arxiv.org/api/query?search_query=ti:%22Verified+VCG+and+Verified+Compiler+for+Dafny%22&max_results=1 — abstract, authors (Nezamabadi, Myreen, Tan), arXiv:2512.05262, DOI 10.1145/3779031.3779092, CPP 2026 comment.
17. https://sel4.systems/Verification/ — seL4 verification overview: proofs from high-level specs to binary code; assumptions summary (assembly, boot code, machine interface, hardware, DMA).
18. https://sel4.systems/Verification/proofs.html — seL4 top-level properties (functional correctness, binary correctness, security, system initialisation), Isabelle/HOL, verified configurations caveat, 10,000 lines, no defects since 2009, unverified configurations, Csmith/CompCert quote.
19. https://github.com/vellvm/vellvm — Vellvm repository; Rocq 9.1.1; "ongoing project".
20. https://vellvm.github.io/vellvm/ — Vellvm home: Rocq specification of LLVM IR, interpreter proved a refinement of the spec; news (Vellvm 3.0 2026-07-07; UB 2026-10-29; LLVM Formal Specifications WG talk 2026-11-16); UPenn/Inria.
21. https://vellvm.github.io/vellvm/research — Vellvm publication list (POPL 2012, PLDI 2013 SSA-based optimizations, CPP 2012 dominators, ICFP 2021 semantics, ICFP 2024 memory model, NFM 2025).
22. https://github.com/digama0/lean4lean — Lean4Lean: Lean 4 kernel in Lean 4; `Lean4Lean.Theory` and `Lean4Lean.Verify`; external checker; bugs-found.md, divergences.md.
23. https://github.com/leanprover/lean4 — Lean 4 repository: stage0 directory, src, tests, doc; commits 2026-12-19/20; "rebootstrap check".
24. https://lean-lang.org/ — Lean: open-source language and proof assistant; "minimal trusted kernel"; use cases (Mathlib, Aeneas, Cedar).
25. https://github.com/FStarLang/karamel — KaRaMeL README: F* → readable C; conditions (Low*, memory model, first-order); "formalized on paper"; ICFP 2017 paper; 120,000 lines of Low*; Apache 2.0 and MIT.
26. https://github.com/hacl-star/hacl-star — HACL* README: F*-verified algorithms, Low*, KaRaMeL, WebAssembly; maintenance mode and frozen F*; ValeCrypt; EverCrypt; Apache 2.0 (generated C MIT).
27. https://hacl-star.github.io/ — HACL* manual page: deployment list (Firefox NSS, Linux kernel, mbedTLS, Tezos, ElectionGuard, Wireguard) as project claim; "remain ongoing research projects".
28. https://github.com/mit-plv/fiat-crypto — Fiat-Crypto repository: title, backends/folders (fiat-c, fiat-go, fiat-java, fiat-rust, fiat-zig, fiat-bedrock2, fiat-amd64), rewriter and rupicola submodules, Coq CI.
29. https://raw.githubusercontent.com/mit-plv/fiat-crypto/master/README.md — Fiat-Crypto README: synthesis strategies, C and Bedrock2 output, extracted OCaml/Haskell binaries, Coq 9.0+, S&P 2019 paper, licence.
30. https://github.com/jasmin-lang/jasmin — Jasmin README: language and compiler for high-assurance/high-speed cryptography; installation; MIT licence.
31. https://github.com/au-ts/cogent (redirect from https://github.com/NICTA/cogent) — Cogent repository: compiler, c-refinement Isabelle/HOL theories, BilbyFs and ext2 case studies, AutoCorres and L4V_ARCH=ARM proof build (120 CPU hours), Isabelle-2019 dependency, Gencot.
32. https://github.com/mit-plv/bedrock2 — Bedrock2 README: work-in-progress, Coq, C-like source, compiler pipeline (FlattenExpr, RegAlloc, Spilling, FlatToRiscv, instrencode), `compiler.Pipeline.compiler_correct`, Kami processor, IoT lightbulb, limitations.
33. https://github.com/mit-plv/rupicola — Rupicola README: relational-compilation toolkit, Gallina → Bedrock2, C via Bedrock2 C printer, PLDI 2022 paper (DOI 10.1145/3519939.3523706), examples.
34. https://export.arxiv.org/api/query?search_query=all:%22CertiKOS%22&max_results=3 — two arXiv papers mentioning CertiKOS (CPP 2019 interaction-trees server verification; 2019 drone architecture paper calling CertiKOS "a formally verified operating system kernel").

---

## 6. Unverified / could not confirm

**Projects named in the brief that no fetched source confirmed.**

- **Cobalt** (Coq to LLVM IR): no fetched source mentions it; web search returned no relevant results (Google SERP was rate-limited or unavailable; the academic sweep returned YouTube results only). **[unverified]** — not reported.
- **VeRA** (brief misdescribed as verified register allocation): actually Brown et al., PLDI 2020, "Towards a Verified Range Analysis for JavaScript JITs" (SMT/Z3 verification of SpiderMonkey range-analysis flow functions; covered in `javascript-engines-and-jit-verification.md`). No verified register-allocation tool named VeRA exists.
- **K-LLVM, K-C, KJS, KCC**: only KWasm was confirmed. `https://github.com/runtimeverification/kcc` returned HTTP 404. Whether any K-based compiler is machine-verified, and how KCC was validated, are **[unverified]**.
- **Ironclad Apps, VAMOS**: arXiv query returned only unrelated papers; no fetched source. **[unverified]**.
- **CertiKOS / mCertiKOS (CompCert-based)**: `https://flint.cs.yale.edu/certikos/` failed (unreachable host). Only indirect mentions in two arXiv papers were found (CPP 2019 paper on verifying a C server with CertiKOS as the axiomatised OS and CompCert semantics; a 2019 drone paper). The CompCert-based mCertiKOS chain is **[unverified]**.

**Details that could not be confirmed for projects that were confirmed.**

- **CakeML**: performance relative to OCaml/GHC; person-years or lines of proof; the status of the garbage collector in the verified compiler proof; any quantified claim about "how much of the ecosystem" runs on CakeML (only the list of verified applications on cakeml.org was fetched).
- **CertiRocq**: the Wasm backend's verification status (certicoq.org lists WebAssembly as a target; the 2026 blog post says it does not cover it); the contents of the CertiGC papers (listed but not fetched).
- **seL4**: the mechanism used to prove binary correctness (the verification index and proofs page state the property but do not describe the method); person-years of effort; the assumptions page itself (not fetched; only its summary on the Verification index was read).
- **CompCert**: effort figures and internals are the sibling document's topic and were not fetched here.
- **Lean 4**: target languages and bootstrap details beyond the `stage0` directory; any compiler-verification project; licence.
- **Isabelle code generation**: what the Isabelle code generator trusts and whether a verified alternative exists — not fetched.
- **Jasmin**: which parts of the compiler are verified (and how), targets, and the verification status of any assembly checker — the fetched README does not say.
- **Vale**: repository status and licence — only the HACL* README's description was fetched.
- **Fiat-Crypto**: the exact correctness theorem and assumptions (treatment of the extracted OCaml/Haskell generator binaries and of the C compiler) — not stated in the fetched part of the README.
- **Rupicola**: whether the toolkit exposes a single end-to-end correctness theorem — not stated on the fetched README.
- **Vellvm**: verified alias analysis — not named on the fetched research page (the verified passes confirmed are SSA-based optimizations and dominators); licence not fetched.
- **Cogent**: licence, current activity, and whether the refinement proof is maintained against current Isabelle.
- **CakeML GC, verified instruction selection, verified parsers beyond CakeML's**: no fetched source except CakeML's own PEG parser/type inferencer.
- **Dafny**: a C++ backend is not mentioned on dafny.org or the GitHub README fetched (both list C#, Java, JavaScript, Go, Python); Java back-end verification work was not confirmed from fetched sources. Search-result metadata (YouTube, not fetched) listed these workshop talks: "Randomised Testing of the Dafny Compiler" (Dafny 2024; Donaldson, Sheth, Tristan, Usher), "Dafny as Verification-Aware Intermediate Language for Code Generation" (Dafny 2025), "Performant, Readable and Interoperable Rust from Dafny" (Dafny 2025), and the CPP 2026 talk "Verified VCG and Verified Compiler for Dafny". Only the last has a fetched paper.
- **Scheme via CakeML**: a search-result title "Brack: A Verified Compiler for Scheme via CakeML (Lightning Talk)" (Scheme 2025) was seen in metadata only; not fetched.
- **Verified instruction selection for LLVM**: a search-result title "Scaling Certified Instruction Selection For LLVM IR Through Bitblasting" (EuroLLVM 2026) was seen in metadata only; not fetched.
- **HACL* deployment**: the list is the project site's own claim; no independent source was fetched.

**Pages that failed to load or returned nothing usable (2026-12-20).**

- `https://github.com/princeton-vl/CertiCoq` — HTTP 404 (project has moved to `https://github.com/CertiRocq/certirocq`).
- `https://api.semanticscholar.org/graph/v1/paper/search?query=Verified+VCG+and+Verified+Compiler+for+Dafny...` — unreachable host after retries.
- `https://github.com/runtimeverification/kcc` — HTTP 404.
- `https://flint.cs.yale.edu/certikos/` — unreachable host.
- `https://export.arxiv.org/api/query?...` for VeRA, VAMOS and Lean 4 compiler queries — timeouts (retryable); the HTML arXiv searches for these returned no relevant hits.
- `https://arxiv.org/search/?query=VeRA+verified+register+allocation&searchtype=all` — returned only search-help text (no hits rendered).
- `https://github.com/CertiRocq/certirocq` — the fetched window contained the file list only; the README text was not within the returned budget.
- `https://github.com/CakeML/cakeml/commits/master.atom` and `.../releases.atom` — truncated by the fetch budget after the entries cited here, which were sufficient for the status and target statements.