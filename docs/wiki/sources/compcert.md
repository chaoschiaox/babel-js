---
title: CompCert
type: source
summary: The formally verified C compiler — 21 proved passes through 10 languages, a backward-simulation theorem from CompCert C to assembly, a trust base that sits at both ends, and what the approach would mean for a JavaScript converter.
tags: [cpp, aot, transpiler, converters]
sources: [raw/formal-verification/compcert.md]
updated: 2026-12-20
---

# CompCert

Covers CompCert in depth: what it is, how the verification works, what the theorem says, what is not verified, the evidence for it, its industrial use and its family of derived work. The raw document has six sections.

The document uses three labels: **verified** (machine-checked proof in a proof assistant), **validated** (a checker runs on each result) and **tested** (fuzzing or test suites only).

## What it is

| Item | Value |
|---|---|
| What | A compiler for C whose assembly output is proved, in Rocq (formerly Coq), to behave as the formal semantics of the source prescribes |
| Who | Xavier Leroy (Inria and Collège de France) with Sandrine Blazy and collaborators; copyright held by Inria and AbsInt |
| History | Work began around 2004; first public release 1.2 in March 2008; latest release 3.18 in August 2026 |
| Input | CompCert C: almost all of ISO C99 and C11. No variable-length arrays; `setjmp`/`longjmp` not guaranteed; `long double` is `double` |
| Targets | PowerPC, 32-bit ARM, AArch64, x86, RISC-V |
| Licence | Not free software. Non-commercial Inria licence for evaluation, research, education and personal use; commercial version from AbsInt; files dual-licensed LGPL 2.1 and Inria non-commercial since 3.9 |
| Proof size | "100,000 lines of Coq and 6 person-years of effort" (ERTS2 2018 paper) |
| Awards | 2021 ACM Software System Award; 2022 ACM SIGPLAN Programming Languages Software Award |

## How the verification works

**The chain.** CompCert C source is parsed, type-checked and elaborated into a CompCert C AST. From there the 3.18 driver composes **21 pass relations across 10 languages** (8 intermediate ones) to reach an abstract syntax for assembly.

| Language | What the step into it does |
|---|---|
| CompCert C → Clight | Removes side effects from expressions; block-scoped variables become function-local |
| Clight → Csharpminor | Type elimination and stack pre-allocation; bit-fields are lowered here |
| Csharpminor → Cminor | An untyped language with structured and `goto` control |
| Cminor → CminorSel | Instruction selection for the target |
| CminorSel → RTL | Control-flow graph construction |
| RTL → RTL | Tail-call elimination, inlining, constant propagation, common subexpression elimination, dead-code elimination |
| RTL → LTL | Register allocation. The allocator is an untrusted OCaml oracle whose result is checked by a verified checker |
| LTL → Linear | Branch tunneling and code linearisation |
| Linear → Mach | Spilling, calling conventions and stack-frame layout |
| Mach → Asm | Target code generation |

The project's prose and the code disagree on the count: the 3.18 manual says 15 passes and 8 intermediate languages, the web page says 16 and 10, a 2018 paper says 20 and 11. The raw document treats the driver source as authoritative.

**The theorem.** If compilation succeeds, every observable behaviour of the compiled code is an allowed behaviour of the source, or *improves* on one: a run-time error may be replaced by a more defined behaviour. Observable behaviour is termination, divergence or "going wrong", plus the trace of I/O calls and volatile-memory accesses. Execution time and memory use are not observed.

In the proof, each pass has a forward simulation; these compose, and a backward simulation is derived from the receptiveness of the source semantics and the determinacy of the assembly semantics. The top-level statement is `transf_c_program p = OK tp -> backward_simulation (Csem.semantics p) (Asm.semantics tp)`. There is a second theorem for separate compilation.

**What follows.** No new undefined behaviour: a source program free of run-time errors yields an executable free of them. Any property proved on the source carries over to the executable.

## What is not verified

The manual puts the verified share at "about 90% of the compiler's algorithms". The rest is the trusted computing base:

| Component | Status |
|---|---|
| Preprocessor | External, unverified |
| Parser (LR(1), Menhir-generated) | Verified (see "Unverified" for a conflict with the sibling document) |
| Pre-parser (typedef disambiguation) | Unverified |
| Elaboration and pre-simplification | Unverified |
| Type checker | Verified |
| Compilation proper, CompCert C AST → Asm AST | Verified |
| Expansion of pseudo-instructions and assembly printing | Unverified OCaml |
| Assembler and linker | External, unverified; AbsInt's Valex validates the linked executable |
| ABI and calling conventions | Not formalised |
| Runtime system and C library | Assumed; `malloc` is modelled as always succeeding |
| Rocq kernel, extraction to OCaml, the OCaml compiler | Trusted |

The 2022 analysis of the trust base by Monniaux and Boulmé found that none of the bugs it catalogued were in the verified parts. Most were in the unverified expansion and printing of assembly instructions at the very end of the back end; two were in front-end elaboration.

## Evidence

- **Csmith (PLDI 2011).** More than 325 bugs were reported across the compilers tested (79 in GCC, 202 in LLVM). In CompCert 1.6, wrong-code bugs were found only in the unverified front end. The paper called the under-development CompCert "the only compiler we have tested for which Csmith cannot find wrong-code errors", after about six CPU-years of trying.
- **Later testing (TAP 2023).** Csmith, YarpGen and GCC torture tests on seven targets; "each newly added generator or suite triggered new bugs".
- **Performance (project claims).** About 90% of GCC 11 at `-O1` on ARM64. A 2026 third-party blog (not peer-reviewed) measures the CompCert benchmark suite about 28% slower than `gcc -O2` and PolyBench about 55% slower, mostly from missing loop optimisations.
- **No public bug dashboard.** The evidence rests on the 2011 study, the 2022 bug survey and the issue tracker.

## Industrial use

- **MTU Friedrichshafen** uses CompCert for the diesel-engine control unit of emergency generators in civil nuclear power plants (IEC 60880 and IEC 61508). The qualification rested on three columns: test-suite validation, the CompCert proof, and Valex translation validation. The paper reports worst-case execution time about 28% smaller than the legacy compiler's.
- **Airbus** evaluated CompCert 1.9 for DO-178B Level A flight-control software (2012).
- **ATR 42/72.** In March 2026 AbsInt announced that CompCert had been qualified for the aircraft's Multi-Function Computer New Generation, with certification credits claimed under DO-178C, DO-333 and DO-330. This is AbsInt's and the project's announcement.

## The family

| Project | Relationship |
|---|---|
| VST / Verifiable C | A program logic for C proved sound against CompCert C's semantics |
| CompCertS | Pointer-as-integer memory model; allocation may fail |
| CompCertM, CompCertELF | C-assembly linking; verified assembling and linking into ELF objects |
| CompCertTSO | Relaxed-memory concurrency (research) |
| CompCert-KVX, CompCert-SSA | Forks adding a VLIW back end and SSA optimisations |
| Velus, Œuf, CertiCoq, HACL* | Other languages that target Clight or Cminor and then use CompCert as the back end |
| `clightgen`, `ccomp -interp`, Valex | C-to-Coq AST tool, reference interpreter, assembly/link validator |

## What it would mean for a JavaScript converter

This is §4 of the raw document and is the researcher's own reasoning, marked `[inference]` there.

- **The theorem is relative to a formal semantics of both languages.** A verified JavaScript converter would need a mechanised semantics of the JavaScript it accepts. CompCert subsets C to make the proof possible; the JavaScript converters subset JavaScript to make conversion feasible at all.
- **The boundary is the same one a converter would face.** Everything before the verified core (preprocessor, pre-parser, elaboration) and after it (expansion, printer, assembler, linker, ABI, runtime) is trusted, and the empirical record is that the bugs live there. A converter's trusted base would also include its parser, the host C++ or C# compiler, and its runtime.
- **Composition is not covered.** CompCert's theorem covers whole programs compiled by CompCert. A converter's output is compiled by someone else and linked against a runtime, which puts an unproved interface at the centre.
- **Validation is the cheaper middle ground.** An untrusted translator with a verified checker costs less than proving the translator.
- **"Improvement" fits C better than JavaScript.** CompCert may replace undefined behaviour with any behaviour. ECMAScript has little undefined behaviour and a specified evaluation order, so the analogous theorem would be a stronger, harder claim.
- **Garbage collection, concurrency and dynamic code are outside the mainline model.**
- **No C++ front end exists.** The project gives no reason in the sources fetched.

## Related pages

- [Verified compilers beyond CompCert](verified-compilers.md) · [Verified source-to-source transformation](source-to-source-verification.md)
- [JavaScript to C and C++](js-to-c-cpp.md) · [C++ standard](cpp-standard.md)
- [JavaScript to C++ and C#: the conversion path](../analyses/js-to-cpp-csharp-path.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)
- [AOT compilers](../concepts/aot-compilers.md) · [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md)

## Sources

- [raw/formal-verification/compcert.md](../../raw/formal-verification/compcert.md) — §1 summary, §2 tables (passes, languages, targets, trust base, milestones, bugs, derivatives), §3.1–3.9 detail, §4 gaps, §6 unverified.

## Unverified

- Nothing was built or run. Every performance, effort and bug-count figure is a source's own report.
- **Parser status conflicts with the sibling document.** The CompCert document lists the LR(1) parser as verified, citing Monniaux and Boulmé (2022). The [source-to-source document](source-to-source-verification.md) lists it as validated and says it could not confirm whether the validator is itself proved in Coq. Both are recorded here; neither is silently preferred.
- **The "x86-64 `va_list` front-end bug found by fuzzing around 2020" could not be found.** The related, confirmed items are a 2019 fix for `NULL` as a variadic argument, a 2023 fix for tail calls in variadic functions, and two arm(hf) issues closed in 2023.
- **Not confirmed**: Framatome as a user; why there is no C++ front end; any WebAssembly back end; Fiat-Crypto or EverCrypt using CompCert end to end; CompCertM's contents (the ACM page was blocked); a 2026 blog post on "three bugs at the edges of a proven-correct compiler"; the exact 3.18 release date; the 2026 line count and any build or proof-checking time.
- **Counts differ between the project's own documents** for passes and intermediate languages; the driver source is taken as authoritative.
