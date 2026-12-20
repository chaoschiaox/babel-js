# Verified and Validated Source-to-Source Transformation and Language Conversion

*Research snapshot: 20 December 2026. Labelling used throughout: **verified** = a machine-checked proof in a proof assistant (Coq/Rocq, Isabelle/HOL, HOL4, Lean); **validated** = a checker is run on each generated result and either accepts it or the result is rejected (the text says whether the checker itself is proved); **certifying** = the translator emits a machine-checkable witness alongside its output; **tested** = test suites, test262, fuzzing or differential testing only. Claims a project makes about itself are attributed as project claims. `[inference]` marks my own reasoning, not a statement from a source. `[unverified]` items are collected in §6. Nothing was built or run for this document; every page used is listed in §5 with what it supports.*

---

## 1. Summary

1. **No verified or validated source-to-source translator between two real programming languages was found.** Every machine-checked "source-to-source" transformation I could confirm is either (a) a pass inside a verified compiler, working on an intermediate language with formal semantics (CakeML's 12-intermediate-language HOL4 backend; CompCert; the CompCertSSA middle-end; Vellvm's SSA-based infrastructure), or (b) a proof about individual refactorings on a small formal model of a language (Sultana and Thompson's Isabelle/HOL proofs for Haskell; Garrido and Meseguer's Maude-executable Java semantics for three refactorings). Both are real proofs; neither is a general language-to-language converter.
2. **The assurance spectrum has four grades, each with canonical references.** **Certifying**: Necula and Lee's certifying compiler (PLDI 1998; type-safe subset of C to DEC Alpha assembly, with a certificate the certifier checks for type safety and memory safety); typed assembly language (type-preserving translation from System F to TAL, 1999); proof-carrying code (Necula; Foundational PCC, Appel). **Validated**: translation validation run on every compilation (Necula 2000 for GCC "compares the intermediate form of the program before and after each compiler pass and verifies the preservation of semantics"); Alive2 for LLVM IR (SMT-based, bounded, PLDI 2021; 47 new bugs reported, 28 fixed). **Verified**: whole-pass or whole-compiler proofs in a proof assistant (CakeML, CompCert, CertiGC, the Isabelle/HOL SSA-construction proof). **Tested**: everything else, which is every JavaScript converter in the wiki (§3.7).
3. **Translation validation is the most transferable technique, but it needs a formal semantics of source and target to validate against.** Alive2 works because LLVM IR has a written specification the authors formalised; the paper is explicit that it is bounded (loops unrolled up to a bound, so it can miss bugs), aims for zero false alarms, and that "we do not insist that LLVM conforms to our formalization of its semantics". In the JavaScript world the only translation-validation work found is **TurboTV** (2024), a validator for V8's JavaScript *JIT compiler* — not for JavaScript-to-C++/C# conversion.
4. **Verified program transformations are best-established inside compilers, on typed intermediate languages.** CakeML's ICFP 2016 backend (verified in HOL4) has 12 intermediate languages and includes verified closure conversion, pattern-match compilation to nested `if`/`let` expressions, constant folding, dead-code elimination, instruction selection, SSA-like renaming, register allocation via Iterated Register Coalescing, and a GC primitive — with the parser and type inferencer proved sound and complete. Verified/validated instances outside CakeML include Braun et al.'s SSA construction (Isabelle/HOL; extracted OCaml replaced the unverified SSA construction in CompCertSSA), CompCert's validated register allocator (Coq-proved checker), validated instruction scheduling and lazy code motion (Coq), a verified alias analysis (Coq), verified loop-invariant code motion (2022), and verified garbage collectors (CakeML's generational copying collector, ITP 2017; CertiGC, a generational collector in C proved with VST in Coq, CompCert-compatible, x86_64/x86_32 Linux).
5. **Certification demonstrates a property, not equivalence.** The certifying compiler certifies type safety and memory safety of the generated assembly, not that the assembly computes the same function as the source in full generality; typed assembly language likewise guarantees type safety. Full semantic-preservation theorems come from the verified-compiler approach (CakeML, CompCert), which is a multi-year, multi-author programme.
6. **Language-migration tools are not formally assured.** The C-to-Rust literature found (C2Rust as cited in Emre et al., OOPSLA 2023; Laertes, Emre et al. 2021; Ownership Guided C to Rust Translation, 2023; RefinedC, which verifies C rather than translating it) uses testing and static ownership analysis. I found no claim that Laertes or C2Rust output is formally validated or verified; the prompt's grouping of Laertes under "with assurance" is not supported by the sources found.
7. **Translating a real language into a proof assistant is a trusted bridge with a checked destination.** Aeneas (Ho and Protzenko, ICFP 2022) translates LLBC, a borrow calculus capturing a large subset of Rust, into a pure lambda calculus "through the theorem prover of their choice"; proofs are checked by the assistant's kernel, while the LLBC semantics and the translation are the trust base (the abstract claims no verification or validation of the translation itself). By contrast, CakeML's HOL4 "translator" (frontend 1) is proof-producing: it generates CakeML AST from HOL functions and proves the AST has the same behaviour as the HOL function. Islaris verifies machine code in Coq against Sail-generated Coq ISA semantics; Sail itself generates Coq/Isabelle/HOL4 definitions with an unverified generator.
8. **At the syntax level, only one validated parser and one verified parser were found.** CompCert's C parser is validated (Jourdan, Pottier, Leroy, "Validating LR(1) Parsers", ESOP 2012); CakeML's PEG parser is verified sound and complete (POPL 2014), as is its type inferencer (IFL 2015). No verified or validated JavaScript parser, and no verified pretty-printer with a round-trip theorem, was found.
9. **The JavaScript-converter landscape gives testing evidence only.** Projects report test262 figures (project claims: JROC 96.82%, Jint 99.9%, JS² 88.1%, Porffor per-feature tables, Jawsm about 25%), own test suites (ts2c's Makefile suite with valgrind and Sputnik tests), type checking (scriptc, geatsc, TypeScript2Cxx, ccxt/ast-transpiler), or a differential-testing policy (Porffor: "Any divergence from Node is treated as a Porffor bug"). Searches for formal-verification or translation-validation claims about Babel, SWC, TypeScript's emitter, Emscripten, Cheerp, c2rust, J2K and the JavaScript converters found none (queries and the degraded search-backend caveat are in §3.7 and §6).
10. **A JavaScript → C++/C# converter cannot currently be verified end to end** `[inference]`: there is no mechanised semantics of full ECMAScript, C++ or C# in the sources found, and no verified JavaScript parser, GC for JS semantics, event-loop model, or FFI model. The credible path is layered — typed subset, verified core IR passes, translation validation for the unverified generation step, verified or reusable runtime components (e.g. CertiGC-style GC), and honest refusal of `eval` — and even the smallest component is paper-scale work (§3.8).

---

## 2. Landscape table

Grade: V = verified (proof assistant); Val = validated (checker per result); Cert = certifying; T = tested; — = not applicable. Topic numbers refer to §3.

### 2.1 The assurance spectrum (topic 1)

| Work | Grade | What is established or claimed | Topic |
|---|---|---|---|
| Necula & Lee, "The design and implementation of a certifying compiler", PLDI 1998 | Cert | Compiles a type-safe subset of C to DEC Alpha assembly; an automatic certifier checks type safety and memory safety of the output | 1 |
| Morrisett et al., "From System F to typed assembly language", 1999 | V (type system) | Type-preserving translation from System F to TAL; TAL type system enforces safety properties | 1 |
| Proof-carrying code (Necula 1997); Foundational PCC (Appel) | Cert | Framework for mechanical verification of safety properties of machine-language programs (FPCC uses the smallest possible axiom set) | 1 |
| Necula, "Translation validation for an optimizing compiler", PLDI 2000 | Val | Per-pass comparison of GCC intermediate forms before and after each pass, verifying semantic preservation | 1 |
| Lopes, Lee, Hur, Liu, Regehr, "Alive2: Bounded Translation Validation for LLVM", PLDI 2021 | Val (SMT, bounded) | Checks pairs of LLVM IR functions for refinement, handles UB, no LLVM changes; 47 new bugs reported (28 fixed), 8 LangRef patches | 1 |
| TurboTV, "Translation Validation for JIT Compiler in the V8 JavaScript Engine", 2024 | Val | Translation validator for V8's JavaScript JIT compiler | 1 |
| Optimization-Directed Compiler Fuzzing for Continuous Translation Validation, PLDI 2025 | T | Fuzzing directed by translation-validation counterexamples | 1 |
| Differential testing (Yang et al. 2011, as cited in CakeML ICFP 2016) | T | Systematic compiler testing; the only compiler without flaws in that study was the verified part of CompCert | 1 |

### 2.2 Verified and validated program transformations (topic 2)

| Transformation / work | Grade | What is proved or checked | Topic |
|---|---|---|---|
| CakeML compiler backend (Tan et al., ICFP 2016; cakeml.org) | V (HOL4) | Untyped AST → machine code over 12 intermediate languages; closure conversion, pattern-match compilation, constant folding, DCE, instruction selection, SSA-like renaming, IRC register allocation, GC primitive; 6 target architectures per cakeml.org (five in the 2016 paper) | 2 |
| CakeML generational copying GC (ITP 2017; integrated in the backend) | V (HOL4) | GC algorithm and its interaction with register allocation and memory representation | 2 |
| CertiGC (CertiGraph; GitHub) | V (Coq, VST) | Generational GC implemented in C, modelled in Coq, proved correct with VST and CertiGraph; CompCert-compatible; x86_64-linux and x86_32-linux | 2 |
| Ullrich & Lohner, verified SSA construction (AFP 2016; CC 2016) | V (Isabelle/HOL) | Braun et al.'s algorithm: output semantically equivalent to input by a small-step semantics; minimal SSA for reducible inputs; extracted OCaml replaces the unverified SSA construction of CompCertSSA | 2 |
| CompCertSSA middle-end (2014, DOI 10.1145/2579080); "Mechanizing conventional SSA for a verified destruction with coalescing" (CC 2016) | V | SSA-based middle-end for CompCert; SSA destruction with coalescing | 2 |
| Vellvm (Rocq development; "Modular, Compositional, and Executable Formal Semantics for LLVM IR", 2021; "Vellvm: Formalizing the Informal", CoqPL 2025) | V (Rocq) | Formal verification of a compilation infrastructure inspired by LLVM; Zhao (2013) formalises an SSA-based compiler using translation validators for instruction scheduling, lazy code motion, software pipelining | 2 |
| CompCert register allocation (Rideau, Serpette, Leroy, "Validating Register Allocation and Spilling") | Val (checker proved in Coq) | Validator for register allocation and spilling | 2 |
| Blazy et al., "Formal Verification of Coalescing Graph-Coloring Register Allocation" | V | Iterated Register Coalescing | 2 |
| VeriISLE (Cranelift; VanHattum et al. 2024; scaling paper 2025) | Val (SMT) | SMT-based verifier for ISLE instruction-selection rules (wasmtime README: "in-development SMT-based verifier") | 2 |
| Tristan et al., "Formal verification of translation validators: instruction scheduling", POPL 2008; "Verified Validation of Lazy Code Motion", 2009 | Val (Coq) | Validators for instruction scheduling and lazy code motion | 2 |
| "Fully Verified Instruction Scheduling", 2024 (DOI 10.1145/3689739) | V per title (abstract not fetched) | Instruction scheduling pass | 2 |
| "Formally Verified Loop-Invariant Code Motion and Assorted Optimizations", 2022 | V | Certified LICM composed of an unrolling pass and certified global subexpression elimination | 2 |
| Robert et al., "A Formally-Verified Alias Analysis", 2012 | V (Coq) | Soundness of an alias analysis | 2 |
| PureCake inlining and specialisation (ESOP 2024, on CakeML) | V (HOL4) | Verified inlining and specialisation for a lazy functional language | 2 |

### 2.3 Refactoring, migration, proof-assistant translation, parsers (topics 3–6)

| Work | Grade | What is established or claimed | Topic |
|---|---|---|---|
| Sultana & Thompson, "Mechanical Verification of Refactorings", PEPM 2008 (also "Verification of Refactorings in Isabelle/HOL", 2008) | V (Isabelle/HOL) | Mechanically verified refactorings of Haskell programs | 3 |
| Garrido & Meseguer, "Formal Specification and Verification of Java Refactorings", SCAM 2006 | Formal (Maude) | Executable Java formal semantics in Maude; three Java refactorings formally specified and verified | 3 |
| "Renaming Global Variables in C Mechanically Proved Correct" (arXiv 2016, search result only) | V per snippet | A C refactoring mechanically proved | 3 |
| C2Rust / Laertes (Emre et al. 2021) / Ownership Guided C to Rust (2023) / Corrode | T / static analysis | Automated C-to-Rust translation, ownership inference, pointer-to-reference transformation; no formal validation found | 4 |
| RefinedC (PLDI 2021) | V | Foundational verification of C code with refined ownership types (verifies C; does not translate) | 4 |
| Aeneas (Ho & Protzenko, ICFP 2022) | Proofs checked in target prover; translation trusted | LLBC (Rust subset borrow calculus) → pure lambda calculus for Coq/Lean/F*/HOL4 | 5 |
| CakeML translator, HOL4 frontend 1 (JFP 2014; IJCAR 2018) | Proof-producing (V) | Generates CakeML AST from HOL functions and proves the AST has the same behaviour | 5 |
| Candle (JAR, DOI 10.1007/s10817-025-09743-8) | V (HOL4/CakeML) | Fully verified clone of HOL Light with an end-to-end correctness theorem | 5 |
| SMLtoCoq (El-Beheiry, 2021) | Tool (translation not verified) | Automatic translation of SML programs and contracts into Coq specifications | 5 |
| Islaris (Sammler et al., PLDI 2022) | V (Coq) | Verification of Armv8-A and RISC-V machine code against Sail-generated Coq ISA semantics | 5 |
| Sail (Armstrong et al., POPL 2019) | Trusted generator | Generates emulators, theorem-prover definitions for Coq, HOL4, Isabelle, SMT definitions and documentation | 5 |
| VST / Verifiable C (Appel et al.); RefinedC; Cerberus | V (Coq) / executable semantics | Program logics for C against CompCert C semantics; Cerberus memory-object semantics for ISO and de facto C | 5 |
| Jourdan, Pottier, Leroy, "Validating LR(1) Parsers", ESOP 2012 | Val | LR(1) parser validation for CompCert's C parser | 6 |
| CakeML parser (POPL 2014) and type inferencer (IFL 2015) | V (HOL4) | PEG parser sound and complete against a declarative grammar; type inferencer sound and complete | 6 |
| Verified parser combinators; verified pretty-printers / round-trip theorems; verified JavaScript parser | — | None found (searches in §3.6, §6) | 6 |

### 2.4 JavaScript converters and mainstream tools: evidence offered (topic 7)

All rows are **tested** only; no row claims formal verification or translation validation.

| Project | Evidence recorded (from raw docs unless noted) | Grade |
|---|---|---|
| Static Hermes | Feature list and documented deviations (`SpecIncompat.md`); typed annotations "not trusted at runtime" → runtime checks; no formal claim | T |
| Porffor | Per-feature test262 percentages (project claims); policy "Any divergence from Node is treated as a Porffor bug"; claims 76.8% of 1,295 npm packages and 96.8% of Effect's suite | T |
| scriptc | TypeScript type checker; unsupported operations diagnosed; "validated, serializable IR" (project wording, not formal translation validation); "checked values"; no test262 figure recorded | T (type checking) |
| ts2c | Makefile test suite (`test` / `test-no-valgrind`), `sputniktests`; COVERAGE.md "about 70% of ES3" | T |
| jsxx, JS-CMP, jspp, TypeScript2Cxx, geatsc, NectarJS/Nerd | README feature claims or undocumented; no formal claim | T / undocumented |
| JS² (js2wasm) | Test262 42,488 / 48,232 = 88.1% on the standalone path (project-published) | T |
| Jawsm (Jaws) | About 25% of Test262 (README) | T |
| Javy | Engine packager (QuickJS); inherits QuickJS's claim of near-complete test262 conformance | T (inherited) |
| JROC | Test262 96.82% (46,708 / 48,241), `eval-code` 0/347, Annex B 56.63% (project-published) | T |
| Jint (interpreter) | Test262 + ECMA-402 99.9% (102,585 / 102,692) (project claim) | T |
| Js2Py | README claims full ES5.1 except `with`; no test262 figure recorded; CVE-2024-28397 listed with no patched release | T |
| CASTL | ES5 plus Babel pre-pass; test-suite numbers not recorded in raw doc | T |
| Godzilla | "only very few language features are implemented"; no formal claim | T |
| Babel, SWC, TypeScript emit, Emscripten, Cheerp, c2rust, J2K | No formal-verification or translation-validation claim found in this session's searches (§3.7) | — |

---

## 3. Per-topic detail

### 3.1 What counts as verified source-to-source work

**The spectrum.** The literature separates four kinds of assurance. (i) **Certifying translation**: a compiler emits code plus a machine-checkable witness that a checker verifies; the witness usually certifies a safety property rather than full semantic equivalence. (ii) **Verified translation**: the translator itself, or its correctness theorem, is proved in a proof assistant; the theorem is relative to a formal semantics of the source and target languages. (iii) **Translation validation**: an unverified translator runs, and a checker compares input and output per translation; the checker consumes a proof obligation but is itself a program — if the checker is proved, the only unproved part is the formal encoding of the semantics. (iv) **Testing**: test suites, conformance corpora, fuzzing and differential testing.

**Canonical references and trust base.**

| Kind | Canonical reference | What it puts in the trust base |
|---|---|---|
| Certifying compiler | Necula & Lee, "The design and implementation of a certifying compiler", PLDI 1998 | The certifier, the safety policy and the validation-condition generator; guarantees type safety and memory safety of DEC Alpha output for a type-safe C subset |
| Certifying / proof-carrying code | Necula, Proof-Carrying Code (1997); Appel, Foundational Proof-Carrying Code | A proof checker founded on a small logic; safety properties of machine code |
| Typed assembly language | Morrisett et al., "From System F to typed assembly language", 1999 | The type system and type-preservation proof; safety properties |
| Translation validation (compiler) | Necula, "Translation validation for an optimizing compiler", PLDI 2000 | The validator and the semantic model tying intermediate forms to behaviour |
| Translation validation (modern, SMT) | Lopes et al., "Alive2: Bounded Translation Validation for LLVM", PLDI 2021 | The SMT encoding of LLVM IR semantics (including UB and the memory model), the bounded unrolling, the solver; bounded, so bugs can be missed; zero false alarms is the design goal; the paper does not assert LLVM conforms to the formalisation used |
| Translation validation (JavaScript) | TurboTV, "Translation Validation for JIT Compiler in the V8 JavaScript Engine", 2024 | A validator for V8's JIT compiler; abstract only fetched, details in §6 |
| Differential testing | Yang et al. 2011, cited by the CakeML ICFP 2016 paper as finding flaws in every unverified compiler it tested except verified CompCert | The test generator and the reference behaviour; finds bugs, proves nothing |

Alive2's own account is the clearest statement of the limits: it "limits resource consumption by, for example, unrolling loops up to some bound, which means there are circumstances in which it misses bugs"; it "checks pairs of functions in LLVM IR for refinement"; a refinement relation holds when "for every possible input state, a target function displays a subset of the behaviors of a source function". Running it over LLVM's unit-test suite "discovered and reported 47 new bugs, 28 of which have been fixed already" and led to "eight patches to the LLVM Language Reference". The companion CAV 2021 paper gives the SMT encoding of LLVM's memory model for the same purpose.

Modern work continues the line: "Optimization-Directed Compiler Fuzzing for Continuous Translation Validation" (PLDI 2025) and an LLM-assisted translation-validation framework (2024, DOI 10.1142/s0218194024500475) both target LLVM transformations. "End-to-end translation validation for the Halide language" (2022) is a domain-specific instance. "Into the Loops: Practical Issues in Translation Validation for Optimizing Compilers" (2005) discusses the practical obstacles.

A note on the early citation: the paper usually credited with coining "translation validation" (Pnueli, Siegel and Singerman, 1998) did **not** appear in any fetched result in this session and is listed in §6 as unverified.

### 3.2 Verified program transformations inside compilers

The best-studied source-to-source-like transformations with machine-checked correctness are compiler passes over a formally defined intermediate language. The task's first item, CompCert's ANF conversion (the Cminor → Csharpminor step), belongs to the sibling CompCert topic; I did not re-fetch CompCert primary sources here.

| Transformation | Work and status | Grade | Notes |
|---|---|---|---|
| Closure conversion | CakeML backend, ICFP 2016: pass "Perform closure conv.", with `ClosLang` described in the paper's pipeline figure as the "last language with closures" | V (HOL4) | One of 12 intermediate languages; proof in HOL4 |
| Pattern-match compilation | CakeML backend, ICFP 2016: "Make patterns exhaustive" then "Compile pattern matches to nested Ifs and Lets" | V (HOL4) | Earlier search snippet on the same paper: nested pattern matching, made exhaustive, compiled to nested combinations of if- and let-expressions. A separate talk, "Translation validation of a pattern-matching compiler" (G. Scherer, ML 2020), points to a validated approach (title only) |
| SSA construction | Ullrich & Lohner, "Verified Construction of Static Single Assignment Form", AFP 2016-02-05, CC 2016 | V (Isabelle/HOL) | Functional variant of Braun et al.'s algorithm over an abstract CFG with Isabelle locales; output semantically equivalent by a small-step semantics; minimal SSA for reducible inputs; extracted OCaml replaced the unverified SSA construction algorithm of the CompCertSSA project |
| SSA-based optimisation infrastructure | CompCertSSA middle-end (2014); "Mechanizing conventional SSA for a verified destruction with coalescing" (CC 2016); Vellvm/Zhao (2013) | V | Zhao's "Formalizing an SSA-based Compiler for Verified Advanced Program Transformations" (2013) "uses translation validators for certifying advanced compiler optimizations, such as instruction scheduling, lazy code motion, and software pipelining" (abstract snippet) |
| Register allocation | Rideau, Serpette, Leroy, "Validating Register Allocation and Spilling" (validator proved in Coq); CakeML uses Iterated Register Coalescing in its verified backend; Blazy et al., "Formal Verification of Coalescing Graph-Coloring Register Allocation" | Val (Coq-proved checker) / V | CakeML ICFP 2016 explicitly treats the interaction of its register allocator's verification with the garbage collector as a central contribution |
| Instruction selection | CakeML: "Select target instructions" in the verified backend; VeriISLE for Cranelift (SMT) | V (HOL4) / Val (SMT) | VeriISLE README: "in-development SMT-based verifier for the ISLE language"; papers: "Lightweight, Modular Verification for WebAssembly-to-Native Instruction Selection" (2024) and "Scaling Instruction-Selection Verification against …" (2025) |
| Instruction scheduling | Tristan et al., "Formal verification of translation validators: a case study on instruction scheduling optimizations", POPL 2008; "Fully Verified Instruction Scheduling", 2024 | Val (Coq) / V (per title) | The 2008 paper presents two translated validators for scheduling, proved correct in Coq; the 2024 paper's abstract was not fetched (§6) |
| Constant propagation and value numbering | CakeML: "Fold constants" in the verified backend; CompCert's constant propagation is covered by the sibling topic; Vellvm/Zhao SSA-based dataflow passes | V | — |
| Alias analysis | Robert et al., "A Formally-Verified Alias Analysis", 2012 | V (Coq) | "formalization and proof of soundness, using the Coq proof assistant, of an alias analysis" (abstract snippet) |
| Garbage collection | CakeML generational copying GC (ITP 2017) and GC primitive in the verified backend; CertiGC | V (HOL4) / V (Coq + VST) | CertiGC: C implementation, Coq model, VST and CertiGraph, CompCert-compatible, x86_64-linux and x86_32-linux. ITP 2017 abstract: "verification of a generational copying garbage collector for the CakeML runtime system. The proof is split into an algorithm proof …" |
| Loop optimisations | "Formally Verified Loop-Invariant Code Motion and Assorted Optimizations" (2022); "Verified Validation of Lazy Code Motion" (Tristan, 2009); PureCake inlining and specialisation (ESOP 2024) | V / Val (Coq) / V | 2022 abstract: LICM composed of an unrolling pass and a "formally certified yet efficient global subexpression elimination"; 2009: a translation-validation algorithm for LCM with a Coq proof |

**Effort reported.** No person-year figure was confirmed from a fetched source in this session (§6). What is visible from the fetched sources: the Isabelle/HOL SSA construction is a single AFP entry by two authors dated 2016; the CakeML backend paper lists six authors and 12 intermediate languages, on top of CakeML from POPL 2014, and the project was still active in 2026 (news and developer list on cakeml.org); Vellvm runs from at least 2013 (Zhao) to a CoqPL 2025 talk; CertiGC names four contributors on its repository page. Each of these is at least a paper-scale effort; the end-to-end verified compiler is a multi-year programme.

### 3.3 Verified refactoring

| Work | Assistant / system | What is guaranteed | Coverage |
|---|---|---|---|
| Sultana & Thompson, "Mechanical Verification of Refactorings", PEPM 2008, pp. 51–60; "Verification of Refactorings in Isabelle/HOL" (2008) | Isabelle/HOL | Behaviour preservation for the specified refactorings, mechanised in Isabelle/HOL | Haskell programs; individual refactorings. A 2010 Oxford thesis "Specification, implementation and verification of refactorings" expands the work |
| Garrido & Meseguer, "Formal Specification and Verification of Java Refactorings", SCAM 2006, pp. 165–174 | Maude (executable rewriting-logic semantics) | Formal specification and verification of three Java refactorings against an executable Java semantics — formal, but not a proof-assistant development in the Coq/Isabelle/HOL4 sense | Three refactorings |
| "Renaming Global Variables in C Mechanically Proved Correct" (arXiv 2016; search result only, abstract not fetched) | Not fetched | A C refactoring mechanically proved | One refactoring |
| Horpácsi, "Towards a Generic Framework for Trustworthy Program Refactoring" (2021, DOI 10.14232/actacyb.284349) | — | Generic framework connecting executable refactorings to a formal semantics (abstract snippet) | Framework |
| "On preserving the behavior in software refactoring: A systematic mapping study" (2021, DOI 10.1016/j.infsof.2021.106675) | Survey | Maps behaviour-preservation approaches | Survey |

What the proofs cover: the refactorings studied are small in number and are proved for a model of the language rather than for an implementation. No verified refactoring for JavaScript or TypeScript was found; searches for refactoring verification in Coq or for Scala also returned nothing beyond the Isabelle/Haskell work and the Maude/Java work above. Type preservation was not specifically confirmed in the snippets fetched; the guarantees described are behaviour preservation.

### 3.4 Language migration with assurance

| Migration | Tools found | Assurance found |
|---|---|---|
| C → Rust | C2Rust (cited as the producer of the Rust code that Laertes operates on); Laertes (Emre et al. 2021); Corrode (Jamey Sharp, FOSDEM 2017 talk title); Ownership Guided C to Rust Translation (Zhang et al. 2023); "Aliasing Limits on Translating C to Safe Rust" (OOPSLA 2023); DARPA TRACTOR programme and LLM-agent approaches (ACToR, 2026); "Automatically Translating C to Rust" (CACM news item, 2025) | Testing and static ownership analysis only. Laertes "takes c2rust-translated code, and attempts to automatically transform pointers into safe references via ownership and lifetime …" (cited in the OOPSLA 2023 abstract); Ownership Guided C to Rust designs "a suite of analyses that infer ownership models" (abstract snippet). No formal validation or verified translation was found. RefinedC (PLDI 2021) verifies C code with refined ownership types; it is not a C-to-Rust translator |
| C → Ada | Not investigated beyond this session's searches; no source found | — |
| Java → Kotlin (J2K) | No source found | — |
| Python 2 → 3; JavaScript → TypeScript | No source found | — |
| C++ → C or C++ → Rust | Only an LLM empirical study title ("Challenges in C++ to Rust Translation with Large Language Models", LMPL 2025); no formal work found | — |
| C → Rust assurance standards | The Rust compiler "is able to statically verify the corresponding ownership constraints and consequently guarantee memory and thread safety" (snippet from Ownership Guided C to Rust) — a guarantee on safely translated Rust, not on the translation's semantic equivalence | — |

Two items from the task's candidate list, Crown and CRUST, did not appear in any fetched result and are listed in §6.

### 3.5 Translating between a real language and a proof assistant

| Translation | Direction | What is verified / trusted |
|---|---|---|
| CakeML translator (HOL4 frontend 1; JFP 2014, IJCAR 2018) | HOL functions → CakeML AST, with proof | Proof-producing: it "generates CakeML AST from ML-like functions in HOL and proves that the generated AST has the same behaviour as the HOL function"; later versions handle I/O and local state |
| Aeneas (Ho & Protzenko, ICFP 2022, PACMPL 6(ICFP), art. 116, DOI 10.1145/3547647) | Rust (LLBC, a Low-Level Borrow Calculus) → pure lambda calculus | The functional semantics is value-based (no memory, addresses or pointer arithmetic) and ownership-centric; the translation to lambda calculus lets users "reason about the original Rust program through the theorem prover of their choice". The abstract presents the LLBC semantics and the translation as contributions and makes no claim that the translation itself is mechanically verified or validated `[inference: the trusted part is the LLBC semantics and the LLBC-to-lambda-calculus translation; proofs are checked by the target prover's kernel]` |
| Candle (JAR extended version, DOI 10.1007/s10817-025-09743-8; on CakeML) | HOL Light proof checker → CakeML | "a fully verified clone of HOL Light"; an end-to-end correctness theorem "that guarantees the soundness of the ent[ire …]" (abstract truncated in the fetched snippet); "Fast, verified computation for Candle" (ITP 2023) |
| SMLtoCoq (El-Beheiry, 2021) | SML programs and contracts → Coq specifications | An automatic translation tool; the snippet describes generation of Coq specifications and function contracts; no verification of the translation itself is claimed |
| Islaris (Sammler et al., PLDI 2022, DOI 10.1145/3519939.3523434) | Armv8-A and RISC-V machine code → Coq proofs | Proofs in Coq over Sail-generated Coq ISA semantics; the paper reports "post-hoc validation of the Isla output with respect to the Sail-generated Coq semantics"; the Sail specification and the Sail-to-Coq generator are trusted |
| Sail (Armstrong et al., POPL 2019, DOI 10.1145/3290384) | ISA specification language → Coq, Isabelle, HOL4 definitions, emulators, SMT, documentation | It generates theorem-prover definitions; whether the generator or the generated definitions are themselves verified was not confirmed |
| VST / Verifiable C (PrincetonUniversity/VST); RefinedC (PLDI 2021); Cerberus | C → Coq | Separation-logic program logic for CompCert C (VST); refined ownership types (RefinedC); Cerberus presents a memory-object semantics for ISO and de facto C (EuroLLVM 2018 talk). These verify C programs, not translations of other languages into C |

Not confirmed in this session (all in §6): Polakow and Yi's ML-to-Coq work; HOL4's `ml_translator` under that name (the CakeML translator above is the HOL4 frontend found); Lean 4's verified front end; coq-of-rust; Creusot (only talk titles surfaced); Ducker.

### 3.6 Verified parsers, pretty-printers and AST transformations

- **Validated C parser.** Jourdan, Pottier and Leroy, "Validating LR(1) Parsers", ESOP 2012. The abstract states: "The validator is implemented and proved correct using the Coq proof assistant" and "provides the correctness guarantees required by verified compilers and other high-assurance software that involves parsing". The parser generator is Menhir (`menhir --coq`); the Coq-proved `MenhirLib` validator is integrated into CompCert since release 2.3 (2014) (`compcert-family-deep-dive.md`). Related: Jourdan, "A Simple, Possibly Correct LR Parser for C11", combines an LALR(1) automaton with a context-sensitive lexical feedback pass.
- **Verified parser and type inferencer.** CakeML: the PEG parser (POPL 2014) is proved sound and complete — it "finds a correct parse tree if there exists one according to a traditional grammar for CakeML concrete syntax (SML)"; the type inferencer (IFL 2015) is proved sound and complete — "if the program can be typed, then the inferencer will find a type (which is the most general type)". The CakeML ICFP 2016 backend paper says the top-level compiler function takes a string and a configuration and returns bytes, and that parser and type-inferencer errors therefore indicate user faults.
- **AST transformations.** Verified AST-level transformations are the CakeML backend passes in §3.2 (pattern-match compilation, closure conversion, constant folding, DCE, SSA-like renaming).
- **Verified parser generators / combinators.** A PriSC'20 talk title, "EverParse: A Verifying Compiler from Data Format Specifications to Verified Efficient Parsers", is a lead found in search results only. No verified parser-combinator library was confirmed.
- **Verified pretty-printers and round-trip properties.** None found. Searches for a formally verified pretty-printer with a round-trip correctness theorem returned no primary source.
- **JavaScript parsers.** None verified or validated was found. The parsers used by the converters in the raw documents — Kataw (ts2c), swc (jsxx, Perry), Hermes's own parser (Static Hermes), the TypeScript parser and checker (scriptc, geatsc, ccxt/ast-transpiler), Acornima (Jint, JROC), YantraJS's own parser, Porffor's own JavaScript parser — are all unverified and unvalidated; their correctness evidence is their test suites.

What a verified converter needs at this level `[inference]`: a parser proved (or validated) to produce exactly the AST on which the source semantics is defined; for source-emitting targets, a printer proved to emit text that re-parses to the same AST (escaping, operator precedence, identifier hygiene, name mangling); and a proof that any desugaring between parsing and the semantics preserves behaviour. None of these has a precedent for JavaScript or for C++/C# output.

### 3.7 Mainstream source-to-source tools and JavaScript converters

**What the raw converter documents record.** The local documents `js-to-c-cpp.md`, `js-to-csharp.md`, `js-to-wasm.md`, `js-to-python-ruby.md`, `js-to-php-lua.md` and `js-to-go-rust.md` (all snapshot 2026-12-20) record the evidence each project offers; the table in §2.4 summarises it. No project in them claims formal verification, translation validation or a certifying emitter. The strongest evidence found is test262 conformance numbers (project claims) or test suites; several projects publish nothing.

**Search results for formal claims.** I ran two general-web searches specifically for formal-verification or translation-validation claims about the mainstream tools and converters:

- `Babel SWC TypeScript Emscripten formal verification correctness proof translation validation` — no relevant result (Google SERP was rate-limited for this call; Crossref returned unrelated formal-methods records; YouTube returned tutorials).
- `translation validation JavaScript transpiler formal verification test262 proving compiler correct` — no relevant result (Google SERP rate-limited; results were talks about LLVM and V8).

Earlier general/academic searches on verified JavaScript parsers (`verified JavaScript parser formal verification ECMAScript parser Coq`) and on verified parsing (`formally verified pretty printer round-trip property parser correctness Coq`) returned no relevant primary sources either. The one JavaScript-relevant academic result, found through the academic search class, is **TurboTV** ("Translation Validation for JIT Compiler in the V8 JavaScript Engine", 2024, DOI 10.1145/3597503.3639189), which validates transformations inside V8's JIT compiler — not source-to-source conversion and not any converter in the wiki.

**Honest negative statement.** On this session's evidence: Babel, SWC, TypeScript's emitter, Emscripten, Cheerp, c2rust and J2K make no formal-verification or translation-validation claim in any source I could find; Babel, SWC, TypeScript emit, Emscripten and Cheerp were not inspected at repository level in this session, and the search backend was degraded (Google SERP frequently rate-limited, several scholarly providers gated; §6). This is a negative search result, not a proof of absence.

**Note on the JS converters.** Even the best-documented converter evidence tests *outputs on test programs*, not the translation relation: test262 (or Sputnik, or a project's own suite) can show that generated code passes tests; it cannot show that the converter preserves meaning on programs outside the suite. The only JavaScript work found that reasons about the translation itself is TurboTV, and it addresses JIT compilation.

### 3.8 What it would take to verify a JavaScript → C++/C# converter

This subsection is my own reasoning `[inference]`, anchored in the fetched sources; where I cite a fact it is from §3.1–§3.7.

**Design principle.** The verified-compiler projects succeed by (a) fixing a small formal semantics for source and target, (b) shrinking the language with typed intermediate languages, and (c) keeping the unverified perimeter small (validation a posteriori, or unverified code generation behind a proved checker). A JavaScript → C++/C# converter starts with the opposite profile: a large dynamically typed source language with no mechanised semantics found in this session, and target languages (C++ and C#) for which no mechanised semantics was found either.

**By route (the six routes of `docs/wiki/analyses/js-to-cpp-csharp-path.md`).**

| Route | Assurance path available today `[inference]` | Precedent |
|---|---|---|
| 1. Source-to-source to C/C++ | The only route that literally resembles a "converter". A credible design is a typed-subset input, a small formal core, verified core passes, and translation validation for emission; output over CompCert C would let CompCert's verified back end cover everything downstream of the generated C | CompCert parser + back end; validated LR(1) parser; Alive2-style validation. No precedent for a C++ target or for JavaScript source |
| 2. Source-to-source to C# | No mechanised C# semantics found; no verified C#-target compiler in this survey. Testing is the only current option | None |
| 3. Full-language AOT to native (via C or LLVM) | If the compiler emits C accepted by CompCert, the trust base for everything after emission is CompCert's verified back end; the unverified part is JavaScript → C plus the runtime (GC, built-ins, promises, interpreter for `eval`). For the JavaScript → C step, translation validation against a mechanised semantics of the JavaScript fragment is the natural technique — but that semantics does not exist yet | CompCert; Vellvm for the LLVM-IR target; CertiGC for the runtime GC |
| 4. Bytecode in C (QuickJS `qjsc`) | Trust shifts to the QuickJS bytecode interpreter and the bytecode format; verifying that interpreter would be a CakeML-scale project | None found |
| 5. AOT to .NET IL (JROC, YantraJS, Jurassic) | Requires a formal semantics of the IL and CLR; none found. Testing only | None |
| 6. Embed an engine (the production answer) | No translation at all; assurance is the engine's own testing (test262). Orthogonal to verified conversion | — |

**By the nine items in `js-to-c-cpp.md` §4.3.**

| # | Item | Existing verified/validated technique that could apply | Cost and precedent `[inference]` |
|---|---|---|---|
| 1 | **Pick the contract**: typed subset (scriptc/Perry) vs full language with runtime (Static Hermes/Porffor) | Verified compilers universally restrict the source language to one with a formal semantics (CakeML's ML subset; CompCert's C subset). A typed-subset contract with a small formally defined core is the only tractable option; full ECMAScript has no mechanised semantics in the sources found | No precedent for ECMAScript; the cheapest path is to define a core language formally and reject the rest. Paper-scale to define and mechanise the core; multi-year to cover a useful subset |
| 2 | **Precise value model**: IEEE-754 doubles with `-0`/`NaN`, BigInt, symbols, UTF-16 strings with lone surrogates, property keys and enumeration order, prototype chains, getters/setters, `Symbol.toPrimitive` | Mechanised operational semantics of the core values plus per-operation lowering lemmas; CompCert's IEEE-754 reasoning and CakeML's word/byte semantics are the closest precedents; none covers ECMAScript coercions or property-order semantics | High cost; no precedent for any of the ECMAScript-specific parts. The value model is where most conversion bugs live (raw docs §4.1 item 3) |
| 3 | **Garbage collector compatible with C++ ownership** | Verified GCs exist: CertiGC (C, Coq + VST, CompCert-compatible, x86 targets) and CakeML's verified generational GC. A converter could reuse a verified collector instead of proving a new one | A verified GC is a multi-author effort (CertiGC: four contributors; two x86 targets). No precedent for a JS-semantics GC (weak refs, `FinalizationRegistry`) or for C++ objects with destructors/RAII reachable from JS |
| 4 | **Exceptions and unwinding** across the C++/JS boundary | CakeML's verified backend compiles ML exceptions that unwind the call stack; C++ exception unwinding has no verified model here; a converter in route 3 generating C could lower JS exceptions to explicit error returns (C has no exceptions) | No precedent for C++ exception tables or for JS completion records crossing an FFI boundary; research-scale |
| 5 | **Event loop**: promises, `async`/`await`, generators, microtask ordering | None found. Would need a mechanised model of the job queue and a proof that the lowered state machines/coroutines preserve ordering | No precedent; research-scale |
| 6 | **`eval` / `new Function` / dynamic `require`** | A verified parser and interpreter for the dynamic fragment, or a documented refusal (JROC and Okojo exclude `eval`; Static Hermes embeds an unverified interpreter). Refusal is the only step with a precedent in practice | Verified parser+interpreter would be CakeML-scale; refusal is free |
| 7 | **Conformance evidence** | test262 and differential testing (tested), plus per-output translation validation (Alive2) or verified passes. TurboTV shows validation is feasible in a JavaScript engine's JIT; it does not cover source conversion | Test262 infrastructure already exists; a validator needs a formal semantics of source and target fragments — paper-scale per fragment; bounded like Alive2 |
| 8 | **Interop** with C++/C# hosts | CakeML models external calls through an FFI oracle in its semantics; a verified Coq–C FFI appeared at POPL 2025 (Korkut, Stark, Appel; talk title). No verified model of JS host objects (e.g. JSI `HostObject`) was found | No precedent for JS↔C++ host-object semantics |
| 9 | **Build and debugging ergonomics** | Verified toolchains can be practical (CakeML bootstraps; CompCert is an industrial-grade compiler). Proofs about source maps / stack traces — relating generated code back to source positions — have no precedent found | Unaddressed by any verified compiler in the sources found |

**Cost anchors.** No published person-year figure was confirmed from a fetched source in this session (the CompCert effort figures are covered by the sibling CompCert topic). Scale visible in the fetched sources `[inference]`: a single verified transformation or validator is a paper-scale effort (the Isabelle SSA construction is one AFP entry by two authors; the verified alias analysis, each validated pass and the verified LICM are single papers); a verified GC is a multi-author verification unit; an end-to-end verified compiler backend is a multi-year, multi-author programme (CakeML: POPL 2014 to active in 2026, 12 intermediate languages, six authors on the 2016 backend paper; Vellvm: 2013 to 2025). By analogy, the smallest credible assurance deliverable for a JavaScript → C++ converter — a validated checker for one lowering stage over a formally defined fragment — would be a paper-scale project (order of one to a few researchers for one to a few years) `[inference]`, while a verified end-to-end converter for a JavaScript subset comparable to CakeML's scope would be a multi-person, multi-year programme `[inference]`. Nothing in the sources supports an estimate for full ECMAScript, C++ or C#.

**Parts with no precedent at all** `[inference]`: a mechanised semantics of (a subset of) ECMAScript; any mechanised semantics of C++ or C#; a verified or validated JavaScript parser; a verified pretty-printer for C++/C# source emission; a JS-semantics GC with `WeakRef`/`FinalizationRegistry`; verified event-loop/microtask semantics; verified JS↔native interop; a proof relating generated code positions to source positions for debugging.

---

## 4. Gaps and observations

1. **The gap is semantics, not proof technique.** Every verified transformation found relies on a formal semantics of an intermediate language that was designed to be formalised (CakeML's ML subset, CompCert's C, Vellvm's LLVM IR, Sail's ISAs). The step from "verified pass on a formal IL" to "verified JavaScript → C++/C# converter" is blocked by the absence of mechanised semantics for the source (ECMAScript) and the targets (C++ and C#). This is consistent with the sibling JavaScript-semantics topic's scope.
2. **Validation is the pragmatic middle ground but is bounded and conditional.** Alive2 validates per optimisation on LLVM IR and reports real bugs, but it is bounded, relies on a specific formalisation of UB and memory, and found gaps between the written specification and the implementation (eight patches to the Language Reference). A JavaScript converter validator would face the same specification-gap problem with a far less formal specification.
3. **Certification certifies safety, not equivalence.** The certifying-compiler line (PCC, TAL, Necula & Lee) guarantees type safety and memory safety, not that the binary computes the same function. It is useful for sandboxing/host safety, not for "the C++ keeps the JavaScript's meaning".
4. **Verified compiler front ends reject programs.** CakeML's parser and type inferencer are sound and complete, so failure means the input is not in the language. A front end for JavaScript cannot use a static type discipline to reject programs without changing the contract to a typed subset (item 1 of §3.8).
5. **Refactoring verification is small-scale and language-specific.** Sultana and Thompson's Isabelle/HOL proofs and Garrido and Meseguer's Maude semantics cover a handful of refactorings on models of Haskell and Java; none covers a JavaScript or TypeScript refactoring, and none provides a verified refactoring tool for a production language.
6. **Language-migration research is mostly not formal.** C-to-Rust translation and its variants use testing, ownership inference and static analysis. The word "verification" in that literature refers to Rust's own type system after translation, not to a proof or validation of the translation.
7. **Proof-assistant translations are trusted bridges.** Aeneas, SMLtoCoq and Sail translate into proof assistants without validating their own output; confidence comes from the target kernel. CakeML's HOL4 translator is the exception: it is proof-producing.
8. **Negative results carry a caveat.** Many searches in this session ran against a degraded backend (Google SERP rate-limited on roughly half the calls; Semantic Scholar, arXiv, GitHub-repos and several other providers gated or timed out). The absence of a formal claim for Babel, SWC, TypeScript emit, Emscripten, Cheerp, c2rust, J2K and the JavaScript converters is the result of the queries named in §3.7 and §6; it should be re-checked if a cleaner search channel is available.
9. **For the wiki's decision guide** `[inference]`: when correctness must be argued rather than tested, embedding an engine (route 6) avoids the translation problem; a compiler that emits C and is built on CompCert (route 3) confines the unverified part to JavaScript → C and the runtime; route 1 has no verified precedent and route 2 none at all; any claim that a converter "preserves semantics" should today be read as "passes these tests".

---

## 5. Sources

### 5.1 Pages fetched directly

- https://users.cs.utah.edu/~regehr/alive2-pldi21.pdf — Alive2, PLDI 2021: abstract, introduction, refinement relation, bounded validation, 47 bugs reported / 28 fixed, eight LangRef patches, open source, no claim that LLVM conforms to the formalisation. (Fetched partially; budget-trimmed.)
- https://cakeml.org/ — CakeML project page: verified compiler backend over 6 architectures; two frontends (proof-producing synthesis; verified parser and type inferencer); bootstrapping; Candle; PureCake; POPL 2014 Most Influential Paper award; active developer list.
- https://cakeml.org/icfp16.pdf — Tan, Myreen, Kumar, Fox, Owens, Norrish, "A New Verified Compiler Backend for CakeML", ICFP 2016: 12 intermediate languages, closure conversion, pattern-match compilation, constant folding, DCE, instruction selection, SSA-like renaming, register allocation via Iterated Register Coalescing, GC primitive, five targets, HOL4, top-level compiler function. (Fetched partially.)
- https://www.isa-afp.org/entries/Formal_SSA.html — Ullrich & Lohner, "Verified Construction of Static Single Assignment Form", AFP 2016-02-05: Braun et al. algorithm, small-step semantic equivalence, minimal SSA for reducible inputs, OCaml extraction replacing unverified SSA construction in CompCertSSA.
- https://github.com/vellvm/vellvm — Vellvm repository: "formal verification in the Rocq proof assistant of a compilation infrastructure inspired by the LLVM compiler"; Rocq 9.1.1; directory layout.
- https://github.com/CertiGraph/CertiGC — CertiGC README: verified generational GC, C implementation, Coq model, VST and CertiGraph, CompCert-compatible, x86_64-linux and x86_32-linux, contributors, packages.
- https://arxiv.org/abs/2206.07185 — Ho & Protzenko, "Aeneas: Rust Verification by Functional Translation" (ICFP 2022): LLBC, pure lambda-calculus translation, theorem prover of choice, Rust/OCaml implementation, journal reference and DOI 10.1145/3547647.

### 5.2 Search-result records and abstracts relied on (not separately fetched)

These were returned by the web-search tool (OpenAlex/Crossref records, Google SERP snippets, consolidated passages). Only the bibliographic record or abstract snippet was read; full texts were not fetched.

- https://doi.org/10.1145/277650.277752 — Necula & Lee, "The design and implementation of a certifying compiler" (PLDI 1998); abstract snippet.
- https://doi.org/10.1145/358438.349314 — Necula, "Translation validation for an optimizing compiler" (PLDI 2000); abstract snippet.
- https://doi.org/10.1145/358438.349315 — "A certifying compiler for Java" (2000); abstract snippet.
- https://doi.org/10.1145/319301.319345 — Morrisett et al., "From System F to typed assembly language" (1999); abstract snippet.
- https://courses.grainger.illinois.edu/cs421/fa2010/papers/necula-pcc.pdf — Necula, "Proof-Carrying Code"; snippet.
- Foundational Proof-Carrying Code (Appel), Princeton PDF; search snippet only (URL truncated in the result).
- https://doi.org/10.1145/3453483.3454030 — Alive2 DOI (from the fetched PDF).
- https://web.ist.utl.pt/nuno.lopes/pubs.php?id=alive2-mem-cav21 — "An SMT Encoding of LLVM's Memory Model for Bounded Translation Validation" (CAV 2021); consolidated citation line.
- https://doi.org/10.1145/3597503.3639189 — TurboTV, "Translation Validation for JIT Compiler in the V8 JavaScript Engine" (2024); abstract snippet.
- https://doi.org/10.1145/3729275 — "Optimization-Directed Compiler Fuzzing for Continuous Translation Validation" (PLDI 2025); abstract snippet.
- https://doi.org/10.1145/3527328 — "End-to-end translation validation for the Halide language" (2022); abstract snippet.
- https://doi.org/10.1016/j.entcs.2005.01.030 — "Into the Loops: Practical Issues in Translation Validation for Optimizing Compilers" (2005); abstract snippet.
- https://doi.org/10.1142/s0218194024500475 — "Enhancing Translation Validation of Compiler Transformations with Large Language Models" (2024); abstract snippet.
- https://ora.ox.ac.uk/objects/uuid:1a027679-1e2b-4fb5-a6ff-3270f15154a1/files/md15ea63930772bdc65ee3cb07e5aa606 — Schaefer, "Specification, Implementation and Verification of Refactorings" (2010): cites Sultana & Thompson, PEPM 2008, pp. 51–60.
- https://dl.acm.org/doi/pdf/10.1145/1481848.1481859 — Schäfer, "Challenge Proposal: Verification of Refactorings" (2009): "Sultana and Thompson have succeeded in mechanically verifying refactorings using the theorem prover Isabelle/HOL"; also cites Garrido & Meseguer SCAM 2006, pp. 165–174.
- https://openalex.org/W765698519 — "Verification of Refactorings in Isabelle/HOL" (2008); abstract snippet.
- https://doi.org/10.5287/ora-mqmngrxxj — "Specification, implementation and verification of refactorings" (2010); abstract snippet.
- https://doi.org/10.1109/scam.2006.16 — Garrido & Meseguer, "Formal Specification and Verification of Java Refactorings" (SCAM 2006); abstract snippet (Maude, three Java refactorings).
- https://experts.illinois.edu/en/publications/formal-specification-and-verification-of-java-refactorings/ — IDEALS record; snippet.
- https://doi.org/10.14232/actacyb.284349 — Horpácsi, "Towards a Generic Framework for Trustworthy Program Refactoring" (2021); abstract snippet.
- https://doi.org/10.1016/j.infsof.2021.106675 — "On preserving the behavior in software refactoring: A systematic mapping study" (2021); title/snippet.
- https://openalex.org/W7132663314 — "Refactoring proofs" (2013 thesis); abstract snippet.
- https://www.cst.cam.ac.uk/~mom22/itp17.pdf — "A Verified Generational Garbage Collector for CakeML" (ITP 2017); abstract snippet ("by AS Ericsson").
- https://doi.org/10.1007/s10817-025-09743-8 — "Candle: A Verified Implementation of HOL Light (Extended Version)" (JAR); abstract snippet.
- https://doi.org/10.1007/s10817-020-09559-8 — "Proof-Producing Synthesis of CakeML from Monadic HOL Functions"; abstract snippet.
- https://doi.org/10.1007/978-3-319-89884-1_35 — "A Verified Compiler from Isabelle/HOL to CakeML"; title.
- https://www.cse.chalmers.se/ — "CakeML: A Verified Implementation of ML" (Kumar et al., POPL 2014); snippet (URL truncated in result; the canonical page is cakeml.org/popl14.pdf).
- https://dl.acm.org/doi/10.1145/2892208.2892211 — "Verified Construction of static single assignment form" (CC 2016); title/snippet.
- https://doi.org/10.1145/2892208.2892222 — "Mechanizing conventional SSA for a verified destruction with coalescing" (2016); title.
- https://doi.org/10.1145/2579080 — "Formal Verification of an SSA-Based Middle-End for CompCert" (2014); abstract snippet.
- https://www.cis.upenn.edu/ — Zhao, "Formalizing an SSA-based Compiler for Verified Advanced Program Transformations" (2013); snippet (URL truncated).
- https://doi.org/10.1145/3473572 — "Modular, Compositional, and Executable Formal Semantics for LLVM IR" (2021); video-title snippet with DOI.
- Vellvm, "Vellvm: Formalizing the Informal", CoqPL 2025 (Beck, Chen, Zdancewic); video-title snippet.
- https://doi.org/10.1145/1328438.1328444 — "Formal verification of translation validators: a case study on instruction scheduling optimizations" (POPL 2008); abstract snippet.
- https://jtristan.github.io/ — "Verified Validation of Lazy Code Motion" (2009); snippet ("by JB Tristan").
- https://xavierleroy.org/publi/validation-regalloc.pdf — Rideau, Serpette, Leroy, "Validating Register Allocation and Spilling"; snippet ("proof was mechanized using the Coq proof assistant").
- https://www.cs.princeton.edu/ — "Formal Verification of Coalescing Graph-Coloring Register Allocation" (Blazy et al.); snippet (URL truncated).
- https://kentdlee.github.io/Pages/_build/html/_static/papers/formalregs.pdf — "A Formally Verified Register Allocation Framework" (2003); snippet.
- https://xavierleroy.org/publi/alias-analysis.pdf and https://doi.org/10.1007/978-3-642-35308-6_5 — "A Formally-Verified Alias Analysis" (2012); abstract snippet ("by V Robert").
- https://dl.acm.org/doi/10.1145/3689739 — "Fully Verified Instruction Scheduling" (2024); title and date from search result.
- https://doi.org/10.1145/3529507 — "Formally Verified Loop-Invariant Code Motion and Assorted Optimizations" (2022); abstract snippet.
- https://github.com/bytecodealliance/wasmtime/blob/main/cranelift/isle/veri/README.md — VeriISLE README snippet: "in-development SMT-based verifier for the ISLE language".
- https://dl.acm.org/ — VanHattum et al., "Lightweight, Modular Verification for WebAssembly-to-Native Instruction Selection" (2024); snippet (URL truncated).
- https://dl.acm.org/doi/10.1145/3764383 — "Scaling Instruction-Selection Verification against …" (2025); title.
- https://arxiv.org/ — "AI-Assisted Completion of CertiGC Proofs: An Experience …" (2026-06-19); snippet ("the original CertiGC proof did not cover …"; URL truncated).
- https://doi.org/10.1145/3290384 — Armstrong et al., "ISA Semantics for ARMv8-A, RISC-V, and CHERI-MIPS" (POPL 2019); abstract snippet.
- https://github.com/rems-project/sail — Sail repository; snippet (generates Coq, HOL4, Isabelle).
- https://doi.org/10.1145/3519939.3523434 — Islaris, PLDI 2022; abstract snippets ("first system to support verification of machine code above these complete and authoritative real-world ISA specifications"; Armv8-A and RISC-V; post-hoc validation against Sail-generated Coq semantics).
- https://github.com/rems-project/islaris — Islaris Coq development; snippet.
- https://github.com/PrincetonUniversity/VST and https://vst.cs.princeton.edu/ — Verified Software Toolchain; snippets.
- https://plv.mpi-sws.org/ — RefinedC, "Automating the Foundational Verification of C Code with Refined Ownership Types" (PLDI 2021); snippet.
- https://xavierleroy.org/publi/validated-parser.pdf and https://cambium.inria.fr/ — Jourdan, Pottier, Leroy, "Validating LR(1) Parsers" (ESOP 2012); abstract snippets.
- https://jhjourdan.mketjh.fr/ — "A simple, possibly correct LR parser for C11"; abstract snippet.
- https://arxiv.org/ — El-Beheiry et al., "SMLtoCoq: Automated Generation of Coq Specifications and Proof Obligations from SML Programs with Contracts" (2021); snippet (URL truncated).
- https://doi.org/10.1145/3586046 — Emre et al., "Aliasing Limits on Translating C to Safe Rust" (OOPSLA 2023); snippet citing Laertes [Emre et al. 2021] acting on c2rust-translated code.
- https://oro.open.ac.uk/89190/8/89190VOR.pdf — Zhang et al., "Ownership Guided C to Rust Translation" (2023); abstract snippet.
- https://www.darpa.mil/ — TRACTOR programme; snippet.
- https://arxiv.org/ — "Adversarial Agent Collaboration for Correctness …" (ACToR, 2026); snippet (URL truncated).
- https://news.google.com/rss/articles/CBMidEFVX3lxTE02QXFPMHBfX2dZZXh0WW9fWjhOSmp0TU5WNDl1VUk3WGZwVW5SenZzRFU5ZjlSSUJIZVNZbHVCUXJHRzl2ZkdJR2toTUdfWjJhUFRYZzctWnp0djJSV2lFY0ZESTNvUmY5TTkxM29LNVJCSXJY?oc=5 — "Automatically Translating C to Rust", Communications of the ACM (2025); headline snippet.
- https://arxiv.org/ — "Renaming Global Variables in C Mechanically Proved Correct" (2016); Google SERP snippet only (URL truncated in the result).
- https://dl.acm.org/ and https://www.youtube.com/ — several items seen only as titles: Gabriel Scherer, "Translation validation of a pattern-matching compiler" (ML 2020); "A Verified Foreign Function Interface between Coq and C" (POPL 2025, Korkut, Stark, Appel); "EverParse: A Verifying Compiler from Data Format Specifications to Verified Efficient Parsers" (PriSC'20); "The Cerberus Memory Object Semantics for ISO and De Facto C" (EuroLLVM 2018, Sewell); Creusot talk titles (Xavier Denis); "An Iris Instance for Verifying CompCert C Programs" (2024); "Bringing Iris into the Verified Software Toolchain" (2022).

### 5.3 Local documents used (not web sources)

- `docs/raw/converters/js-to-c-cpp.md` — §1, §4.1–4.4 (including the nine items of §4.3), §6.
- `docs/raw/converters/js-to-csharp.md` — §1, §3.6, §3.10, §4.3.
- `docs/raw/converters/js-to-wasm.md`, `js-to-python-ruby.md`, `js-to-php-lua.md`, `js-to-go-rust.md` — evidence and status for JS², Jawsm, Javy, Js2Py, CASTL, Godzilla.
- `docs/wiki/analyses/js-to-cpp-csharp-path.md` — the six routes used in §3.8.
- `docs/SCHEMA.md` §6 and `docs/wiki/conventions.md` — labelling rules.

---

## 6. Unverified / could not confirm

**Named items from the task brief that could not be confirmed**

- **Pnueli, Siegel and Singerman, "Translation Validation" (1998).** Did not appear in any fetched search result; the earliest primary record fetched is Necula 2000. `[unverified]`
- **VeRA (brief said register allocation).** Clarified in `javascript-engines-and-jit-verification.md`: VeRA (Brown et al., PLDI 2020) is SMT/Z3 verification of Firefox SpiderMonkey JIT range-analysis flow functions, not a register allocator.
- **Polakow and Yi (ML to Coq).** Two searches ("Polakow Yi machine learning ML Coq translation correctness paper"; `"Polakow" "Yi" Coq ML compiler correctness`, the latter failed at the provider level) found nothing. Not confirmed. `[unverified]`
- **HOL4 `ml_translator` by that name.** The fetched CakeML page describes the proof-producing HOL4 frontend ("the translator") but does not use the name; the name is not confirmed. `[unverified]`
- **Lean 4 verified front end.** No primary source found; a search for "Lean 4 verified front end kernel elaboration parser formal verification" returned only talks and unrelated items. `[unverified]`
- **coq-of-rust; Creusot; Ducker; Crown; CRUST.** No primary source fetched. Creusot appeared only in talk titles (Xavier Denis), not evaluated; coq-of-rust, Ducker, Crown and CRUST did not surface. `[unverified]`
- **"Verified parser combinators" and verified pretty-printers with round-trip theorems.** Searches returned no primary source. `[unverified]`
- **A verified or validated JavaScript parser.** Searches returned no primary source; the JavaScript-related validation result found is TurboTV (V8 JIT), not a parser. `[unverified]`
- **Verified refactoring in Coq, Scala, Haskell beyond Sultana & Thompson, or any for JavaScript/TypeScript.** No result beyond the Isabelle/Haskell and Maude/Java work. `[unverified]`
- **C → Ada; Java → Kotlin (J2K) validation; Python 2 → 3; JavaScript → TypeScript; C++ → C.** A combined academic search returned no relevant records; not investigated further. `[unverified]`
- **Formal-verification claims by or about Babel, SWC, TypeScript's emitter, Emscripten, Cheerp, c2rust, J2K.** The queries `Babel SWC TypeScript Emscripten formal verification correctness proof translation validation` and `translation validation JavaScript transpiler formal verification test262 proving compiler correct` returned no relevant results, but Google SERP was rate-limited on those calls and those repositories were not inspected in this session. Report as "none found", not "none exists". `[unverified]`

**Details not captured or not fetched**

- **TurboTV** (2024): abstract first sentence only; authors, venue name and whether the validation is bounded were not fetched.
- **"Fully Verified Instruction Scheduling"** (2024, DOI 10.1145/3689739): title and date only; abstract and authors not fetched.
- **"Verified Validation of Lazy Code Motion"** (2009) and **"Formal verification of translation validators …"** (POPL 2008): author lists beyond "J.-B. Tristan" not captured from snippets.
- **"A Formally-Verified Alias Analysis"** (2012): authors truncated to "V. Robert" in the snippet.
- **"Formal Verification of Coalescing Graph-Coloring Register Allocation"**: authors truncated to "S. Blazy".
- **"A Verified Generational Garbage Collector for CakeML"** (ITP 2017): author list truncated to "A. S. Ericsson" in the snippet.
- **"Verified Construction of Static Single Assignment Form"** CC 2016 paper: venue inferred as CC 2016 from the shared proceedings DOI prefix (the AFP page cites "CC 2016").
- **CertiGC arXiv 2026 paper ("AI-Assisted Completion of CertiGC Proofs")**: snippet says "the original CertiGC proof did not cover …"; the covered/uncovered scope was not fetched.
- **Note on the LR(1) parser validator (Jourdan, Pottier, Leroy, ESOP 2012)**: confirmed in `compcert-family-deep-dive.md` — the validator is implemented and proved correct in Coq (`MenhirLib`) and integrated in CompCert (`cparser/Parser.vy`).
- **Whether Sail's generator or generated definitions are verified**: not confirmed.
- **HOL4/CakeML parser paper (POPL 2014) and type-inferencer paper (IFL 2015)**: only the descriptions on cakeml.org were fetched.
- **CompCert's ANF conversion (Cminor → Csharpminor)** and other CompCert passes: not re-fetched here; left to the sibling CompCert topic.
- **Effort figures (person-years)**: no published person-year figure was confirmed from any fetched source; §3.8's cost estimates are `[inference]` from project scale only.
- **"Refactoring proofs" (2013)**, **"On Proving the Correctness of Refactoring Class Diagrams"** (Altoayan 2023): titles/abstract snippets only.
- **"A Simple, Possibly Correct LR Parser for C11"**: abstract snippet only.
- **SMLtoCoq**, **EverParse**, **Cerberus**, **VST** details: snippets or talk titles only.

**Fetch and search failures in this session**

- Search call `"Laertes" C to Rust translation validation` (with page fetching) returned `all_failed` ("0 of 1 fetched source(s) usable"); the follow-up SERP-only query "Laertes C to Rust translation validation verified translator" returned no relevant hits.
- Search call `"Polakow" "Yi" Coq ML compiler correctness` returned `all_failed` (all providers failed or empty; Google SERP rate-limited).
- Repeated provider-level degradation: `google_serp` returned `rate_limited` on many calls (retry windows up to 60 s); `semanticscholar`, `crossref`, `openalex`, `arxiv`, `github_repos` were alternately `gated`, `rate_limited` or timing out; `google_youtube` was the only consistently available provider on some calls and often supplied noise. Negative search results in §3.6 and §3.7 are therefore weaker than a clean search would give.
- All seven direct `fetch_url` calls succeeded (some budget-trimmed: Alive2 PDF, cakeml.org, CakeML ICFP'16 PDF, Vellvm repository page).
- Two general searches returned results dominated by non-technical or unrelated items ("Sultana Thompson Mechanical verification of refactorings" early search; "Polakow Yi machine learning …" early search).