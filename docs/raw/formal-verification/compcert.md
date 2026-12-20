# CompCert: formally verified compilation from C to assembly — deep dive

*Research snapshot 2026-12-20 (UTC). Labels used throughout: **verified** = machine-checked proof in a proof assistant; **validated** = a checker is run on each result (the text says whether the checker itself is proved); **tested** = fuzzing or test suites only. "the project reports" / "the paper reports" marks a source's own claim. **[inference]** marks my own reasoning from the sources; **[unverified]** marks something I looked for and could not confirm (all such items are collected in §6). No program was built and no benchmark or test suite was run for this research.*

---

## 1. Summary

**What CompCert is.** CompCert C is a compiler for the C programming language that is *formally verified*: it comes with a machine-checked proof (in the Rocq/Coq proof assistant) that the assembly code it generates behaves as prescribed by the formal semantics of the source program (compcert.org; manual ch. 1; GitHub README). It is developed by Xavier Leroy (Inria; the 3.18 manual lists "Collège de France and Inria") with Sandrine Blazy and other collaborators; the copyright is held by Inria and AbsInt Angewandte Informatik GmbH. A non-commercial release is distributed from compcert.org and GitHub (`AbsInt/CompCert`); a commercial version with support is sold by AbsInt. It is *not* free software: the public release is licensed for evaluation, research, education and personal use only; since release 3.9, dual-licensed source files are offered under LGPL 2.1 plus the Inria non-commercial licence (previously GPL 2).

**Status as of 2026-12-20.** The latest release is **3.18** (August 2026; the manual is dated 30 August 2026). It builds with the Rocq/Coq proof assistant at any version between 9.2 and 8.15, OCaml 4.05 or later (OCaml 5 is officially supported in 3.18) and Menhir 20200624 or later. The repository is still active: issue #631 was opened on 2026-12-16. CompCert received the 2021 ACM Software System Award (announced May 2022) and the 2022 ACM SIGPLAN Programming Languages Software Award (announced January 2023).

**Input and output.** It accepts "almost all of the ISO C 2011, ISO C 1999 and ANSI C languages, with some exceptions and a few extensions" (manual ch. 1). The main exceptions are variable-length arrays, `setjmp`/`longjmp` (not guaranteed to work), and unstructured `switch` statements (structured as in MISRA-C by default; Duff's device needs `-funstructured-switch`, an optional **unverified** code rewrite since 3.12). `long double` is treated as `double`. It targets PowerPC (32/64), ARM (v6/v7/v8, 32-bit, VFP), AArch64, x86-32, x86-64 and RISC-V (32/64) — five `Asm` language variants (manual §1.4.1).

**How the verification works.** CompCert C source is parsed, type-checked and elaborated into a *CompCert C* AST; from there, a chain of 10 languages (8 intermediate ones between CompCert C and `Asm`) and 21 pass relations in the 3.18 driver (`driver/Compiler.v`) reaches an abstract syntax for assembly. Every pass has a proof of semantic preservation (a forward simulation for each pass, composed; backward simulations are derived using receptiveness of the source semantics and determinacy of `Asm`), and the top-level theorem is a `backward_simulation` from the big-step semantics `Csem` of the CompCert C program to the semantics of the generated `Asm`. The theorem says: if compilation succeeds, every observable behaviour of the compiled code is an allowed behaviour of the source or *improves* on one (a "going wrong" run-time error may be replaced by a more defined behaviour). Observable behaviour is termination, divergence or "going wrong", plus the trace of I/O calls and volatile-memory accesses; execution time and memory consumption are not observed.

**What is not verified.** The proof covers the compilation proper (CompCert C AST → Asm AST) and the LR(1) parser. The preprocessor (external), the unverified "pre-parser" and elaboration pass, the expansion of assembly pseudo-instructions and the assembly printer (`Asmexpand`, `PrintAsm`, in OCaml), the assembler and linker (GNU binutils or Diab), the ABI/calling-convention compatibility with other compilers, the runtime system (standard library, `malloc` model), the Coq kernel, the extraction to OCaml and the OCaml compiler are all in the trusted computing base (TCB). The manual (ch. 1) puts it at "about 90% of the compiler's algorithms … proved correct in Rocq/Coq", with elaboration, presimplifications, assembling and linking unverified. The definitive analysis of the TCB is Monniaux & Boulmé, "The Trusted Computing Base of the CompCert Verified Compiler" (ESOP 2022): none of the bugs it catalogues were in the verified parts; most were in the unverified expansion and printing of assembly instructions at the very end of the back-end, and two were in the front-end elaboration rules.

**Evidence.** Csmith (Yang, Chen, Eide, Regehr, PLDI 2011) reported more than 325 bugs across the compilers it tested (79 in GCC, 202 in LLVM) — and found wrong-code bugs only in CompCert's unverified front-end (CompCert 1.6) and a missing constraint in the PowerPC semantics. It concluded that as of early 2011 the under-development CompCert was "the only compiler we have tested for which Csmith cannot find wrong-code errors", after about six CPU-years of trying. Performance is "decent but not outstanding" by the project's own account: about 90% of GCC 11 `-O1` on ARM64 (manual ch. 1); a 2026 third-party blog reports the CompCert benchmark suite ~28% slower than `gcc -O2` and PolyBench ~55% slower.

**Industrial use.** AbsInt sells CompCert commercially (since 2015) together with the Valex translation-validation tool and a Qualification Support Kit; Astree is used alongside it to prove the absence of run-time errors. Documented applications: MTU Friedrichshafen's diesel-engine control unit for emergency generators in civil nuclear power plants (IEC 60880 and IEC 61508, ERTS2 2018), and Airbus's evaluation for DO-178B Level A flight-control software (ERTS2 2012). In March 2026 AbsInt announced that CompCert had been qualified for the Multi-Function Computer New Generation (MFC_NG) of ATR 42/72 aircraft, with certification credits claimed under DO-178C, DO-333 and DO-330 for the first time.

**Family.** VST/Verifiable C (a program logic for C proved sound against CompCert C's semantics), CompCertS (pointer-as-integer memory model, allocation may fail), CompCertM (modular verification with C-assembly linking), CompCertTSO (relaxed-memory concurrency), CompCertELF, CompCert-KVX and CompCert-SSA forks, the reference C interpreter (`ccomp -interp`), `clightgen`, and use as a back end for Velus (Lustre), Œuf, CertiCoq and HACL*'s generated C.

---

## 2. Landscape tables

### 2.1 At a glance

| Item | Value (source) |
|---|---|
| Name | CompCert C ("The CompCert formally-verified C compiler") |
| Origin | Inria; Xavier Leroy; work in progress since ca. 2004 ("for the last five years" in the 2009 CACM paper) |
| First public release | Version 1.2, March 2008 (compcert.org news) |
| Latest release (2026-12-20) | **3.18**, August 2026; manual version 3.18 dated 30 August 2026 |
| Proof assistant | Rocq (formerly Coq); versions 8.15 to 9.2 supported by 3.18; Flocq 4.2.2; Menhir ≥ 20200624 |
| Implementation language | Coq/Rocq, extracted to OCaml, plus hand-written OCaml driver/tools (OCaml ≥ 4.05; OCaml 5 supported since 3.18) |
| Source language | CompCert C: ISO C99/C11 almost entirely, minus VLAs, `setjmp`/`longjmp` guarantee, (by default) unstructured `switch`; plus GNU/Diab extensions |
| Targets (mainline) | PowerPC 32/64, ARM v6/v7/v8 32-bit, AArch64, x86-32, x86-64, RISC-V 32/64 |
| Licence | Inria non-commercial licence (evaluation, research, education, personal); commercial licence from AbsInt; dual-licensed files LGPL 2.1 + Inria non-commercial since 3.9 |
| Top-level theorem | `transf_c_program p = OK tp -> backward_simulation (Csem.semantics p) (Asm.semantics tp)` (`driver/Compiler.v`, v3.18) |
| Size of proof | "100,000 lines of Coq and 6 person-years of effort" (ERTS2 2018 paper) |
| Commercial distributor | AbsInt Angewandte Informatik GmbH (agreement June 2014; commercially available since 2015) |

### 2.2 The compilation chain of CompCert 3.18 (passes in `driver/Compiler.v` order)

The `CompCert's_passes` list in `driver/Compiler.v` (v3.18) has **21 `mkpass` entries**; each is a proved `match_prog` relation, and the whole-compiler relation `match_prog` is their composition (`compose_passes`). The `match_if` entries are conditional on a command-line optimisation flag (identity relation if the flag is off); `partial_if` entries may fail. Labels for "what it does" come from the pass names in `Compiler.v` and `Driver.ml`, the manual ch. 1, the CACM 2009 paper's Figure 1, and the 3.18 changelog.

| # | Pass (`Compiler.v`) | Language step | What the step does (source) | Proof status |
|---|---|---|---|---|
| 1 | `SimplExpr` | CompCert C → Clight | "Clight generation": removes side effects from expressions and de-sugars block-scoped variables (CACM 2009: Clight expressions are side-effect free; Clight has only global and function-local variables) | **verified** (`SimplExprproof.match_prog`) |
| 2 | `SimplLocals` | Clight → Clight | "Simplification of locals"; the 3.14 changelog describes two models for Clight function arguments: stack-allocated variables or register-like temporaries | **verified** |
| 3 | `Cshmgen` | Clight → Csharpminor | "C#minor generation": type elimination and stack pre-allocation (CACM 2009 fig. 1 labels); bit-field accesses are lowered here to bit-level manipulations since 3.10 (changelog 3.10) | **verified** |
| 4 | `Cminorgen` | Csharpminor → Cminor | "Cminor generation"; Cminor is an untyped language with structured (`if`/`else`, loops) and unstructured (`goto`) control (ERTS2 2018) | **verified** |
| 5 | `Selection` | Cminor → CminorSel | "Instruction selection": combined instructions and addressing modes of the target (manual ch. 1) | **verified** |
| 6 | `RTLgen` | CminorSel → RTL | "RTL generation": CFG construction (CACM 2009 fig. 1) | **verified** |
| 7 | `Tailcall` | RTL → RTL | tail-call elimination ("tail recursion in constant stack space", manual ch. 1); on by default (`-ftailcalls [on]`) | **verified**, conditional on `optim_tailcalls` |
| 8 | `Inlining` | RTL → RTL | function inlining (`-finline [on]`, `-finline-functions-called-once [on]`) | **verified** |
| 9 | `Renumber` | RTL → RTL | "Renumbering" | **verified** |
| 10 | `Constprop` | RTL → RTL | global constant propagation (`-fconst-prop [on]`) | **verified**, conditional on `optim_constprop` |
| 11 | `Renumber` | RTL → RTL | "Renumbering" (again) | **verified**, conditional |
| 12 | `CSE` | RTL → RTL | common subexpression elimination (`-fcse [on]`) | **verified**, conditional (`partial_if`) |
| 13 | `Deadcode` | RTL → RTL | "Redundancy elimination" / dead code elimination (`-fredundancy [on]`) | **verified**, conditional |
| 14 | `Unusedglob` | RTL → RTL | "Unused globals" | **verified** |
| 15 | `Allocation` | RTL → LTL | register allocation by graph colouring with iterated register coalescing (manual ch. 1); since 2.0 "a new register allocator based on a posteriori validation" (compcert.org news) — the allocator is an untrusted OCaml oracle and the result is checked | **verified** checker (`Allocproof`); allocator is an oracle (validated) |
| 16 | `Tunneling` | LTL → LTL | branch tunneling | **verified** |
| 17 | `Linearize` | LTL → Linear | CFG linearisation ("code linearization", CACM 2009 fig. 1) | **verified** |
| 18 | `CleanupLabels` | Linear → Linear | label cleanup | **verified** |
| 19 | `Debugvar` | Linear → Linear | "Debugging info for local variables"; only when debugging information is requested (`partial_if Compopts.debug`) | **verified**, conditional |
| 20 | `Stacking` | Linear → Mach | "Mach generation": spilling/reloading, calling conventions, stack-frame layout (CACM 2009 fig. 1; manual ch. 1) | **verified** |
| 21 | `Asmgen` | Mach → Asm | "Asm generation": target code generation | **verified** |

*After the verified part (not in `Compiler.v`):* `Asmexpand.expand_program` (OCaml, **unverified**) expands pseudo-instructions (stack-frame allocation, memory copy, jump tables, builtins, constant pools), then `PrintAsm.print_program` prints textual assembly, which an external assembler and linker turn into an object file and executable (`Driver.ml`; Monniaux & Boulmé 2022 §5).

**Counts disagree between documents.** The 3.18 manual ch. 1 says "8 intermediate languages and 15 compilation passes"; compcert-C.html says "16 passes and 10 intermediate language"; the ERTS2 2018 paper says "20 compilation passes … 11 intermediate languages"; the CACM 2009 paper says "14 passes that go through 8 intermediate languages". `Compiler.v` (v3.18) lists 21 pass relations between 10 languages (8 intermediate languages between CompCert C and `Asm`). The discrepancies are between documents of different vintages; the `Compiler.v` list is the authoritative one for 3.18 **[inference: the manual and web page text lag behind the code]**.

### 2.3 Intermediate languages

Ten languages in `Compiler.v`: CompCert C (`Csyntax`), `Clight`, `Csharpminor`, `Cminor`, `CminorSel`, `RTL`, `LTL`, `Linear`, `Mach`, `Asm` (8 intermediate between the first and the last). "All intermediate languages are given formal semantics, and each of the transformation passes is proved to preserve semantics" (compcert-C.html).

| Language | Role (as documented) | Notes on semantics |
|---|---|---|
| CompCert C (`Csyntax.program`) | Source AST after parsing, type-checking and elaboration; side effects allowed inside expressions; no local `static` variables (pulled to global scope) | Big-step relational semantics `Csem`; evaluation order is nondeterministic, and a "strategy" semantics `Cstrategy` picks an evaluation order (`Compiler.v` comments) |
| Clight | "A large subset of the C language" with side-effect-free expressions and only global and function-local variables (CACM 2009) | "Formally defined in big-step operational style … deterministic" (CACM 2009); the 3.14 changelog extended the big-step semantics to two models of function arguments |
| Csharpminor | Result of type elimination and stack pre-allocation (CACM 2009 fig. 1); bit-fields lowered here (changelog 3.10) | Shared trace-semantics framework (`Smallstep` is imported by `Compiler.v`); not inspected file by file for this research |
| Cminor | Simple, untyped intermediate language with structured control (`if`/`else`, loops) and `goto` (ERTS2 2018) | as above |
| CminorSel | Cminor with target instructions and addressing modes selected | as above |
| RTL | Control-flow graph of basic blocks; 3-address-style instructions over pseudo-registers; "CFG construction" (CACM 2009 fig. 1) | as above |
| LTL | RTL after register allocation (physical registers and stack slots); "register allocation", "spilling, reloading" (CACM 2009 fig. 1) | as above |
| Linear | Linearly ordered instructions with labels (CFG linearisation) | as above |
| Mach | Machine-level code: stack frames, calling conventions ("calling conventions; layout of stack frames", CACM 2009 fig. 1) | as above |
| Asm | Abstract syntax for assembly; "five different versions, one each for PowerPC, ARM 32 bits, AArch64, x86, and RISC-V" (manual ch. 1); contains pseudo-instructions expanded by unverified OCaml | Small-step semantics (Monniaux & Boulmé 2022 §5.2: "CompCert's framework for assembly-level small-step semantics") |

**Memory model.** Memory is a collection of disjoint blocks accessed through byte offsets; pointers are pairs of a block identifier and an offset (CACM 2009; Leroy & Blazy's CompCert memory model). Pointer arithmetic and casts between incompatible pointer types are modelled this way. "One past the end of an array" pointer semantics was made to match ISO C in release 1.13 (compcert.org news). "Going wrong" (undefined behaviour) is a distinct behaviour in the semantics.

### 2.4 Supported targets and operating systems (manual ch. 1, §1.4.1, v3.18)

| Architecture | ABI | OS |
|---|---|---|
| PowerPC 32/64 (64-bit in 32-bit pointer mode) | EABI and ELF/SVR4 | Linux (32-bit distributions) |
| ARM v6, v7, v8 (32-bit, VFP coprocessor) | EABI | Debian/Ubuntu GNU/Linux armel or armeb |
| ARM (32-bit) | EABI-HF | Debian/Ubuntu GNU/Linux armhf or armebhf |
| AArch64 | AAPCS | Linux (all distributions); macOS 11 and later |
| x86-32 (IA32; SSE2 required) and x86-64 | ELF/SVR4 | Linux (i686 and x86_64) |
| x86-64 | macOS | macOS 10.9 and later (64-bit only) |
| x86 (32/64) | COFF | Microsoft Windows with Cygwin (Cygwin 64 only since 3.13; x86-32 Cygwin removed 3.13; x86-32 macOS removed 3.8) |
| RISC-V 32/64 (ILP32D, LP64D) | ELF psABI | Linux |

Additions since: position-independent code/executables (`-fpic`, `-fpie`) for x86-64, AArch64 and RISC-V since 3.16 (changelog 3.16; compcert.org news). AbsInt's commercial announcement (2026) also lists **TriCore** among the supported target architectures (AbsInt press release, 2026-03-20).

### 2.5 Trust base: what is verified, validated or unverified

| Component | Status | Source |
|---|---|---|
| Parser (LR(1), Menhir-generated, with Coq proof of correctness against an attribute LR(1) grammar) | **verified** | Monniaux & Boulmé 2022 §4; Jourdan, Pottier & Leroy, "Validating LR(1) parsers", ESOP 2012; 2.3 news "formally-verified parser"; 3.6 changelog "fewer run-time checks, faster validation, no axioms" |
| Pre-parser (typedef-name disambiguation) | **unverified** | Monniaux & Boulmé 2022 §4 |
| Elaboration and pre-simplification (Phase 2) | **unverified** | manual ch. 1; Monniaux & Boulmé 2022 §4 ("two bugs were found in the front-end elaboration rules") |
| Type checker | **verified** | 2.5 news (2015) "a formally-verified type checker for CompCert C"; Monniaux & Boulmé 2022 §4 |
| Compilation proper: CompCert C AST → Asm AST (21 passes) | **verified** | manual ch. 1; `Compiler.v` |
| Preprocessor | external tool, **unverified** | manual ch. 1 ("not part of the CompCert distribution") |
| Expansion of pseudo-instructions (`Asmexpand`) and assembly printing (`PrintAsm`) | **unverified** OCaml | Monniaux & Boulmé 2022 §5 ("most bugs were found in the very last part of the back-end, which expands and prints assembly instructions") |
| Assembler and linker | external (GNU binutils or Diab), **unverified**; Valex (AbsInt) provides a posteriori **validation** | manual ch. 1; ERTS2 2018 §4.4 |
| ABI / calling conventions / compatibility with other compilers | **not formalised**; manual states differences and does not claim proof of ABI compatibility | Monniaux & Boulmé 2022 §6.2 |
| Runtime system, C standard library | calls are observable external events; `malloc`/`free` have special semantics in the memory model; CompCert assumes an infinite memory model in which `malloc` always succeeds | Monniaux & Boulmé 2022 §6.3 |
| Floating point | IEEE-754 round-to-nearest with Flocq (formalised since 1.11, 2012); assumes the rounding mode is not changed; no fast-math/FMA contraction | Monniaux & Boulmé 2022 §6.3; compcert.org news 1.11; 3.11/3.18 changelogs (Flocq 4.1, 4.2.2) |
| `long double` | treated as `double` (`sizeof(long double) = sizeof(double)`) | 3.2 changelog |
| `setjmp`/`longjmp` | "not guaranteed to work" | manual ch. 1; compcert-C.html |
| Variable-length arrays | not supported | manual ch. 1 |
| Inline assembly (`-finline-asm`) | supported extension; semantics: clobbers registers/memory as specified and emits an observable event | Monniaux & Boulmé 2022 §4; manual ch. 6 |
| `-fstruct-passing`, `-fbitfields` (pre-3.10), `-finline-asm`, `-funstructured-switch` | optional **unverified** preprocessing rewrites | Monniaux & Boulmé 2022 §4; 3.12 changelog |
| Coq kernel, `vm_compute` | in TCB; `coqchk` can re-check the whole development since 3.5; Monniaux reports no disabled guard conditions; `vm_compute` used a few times, `native_compute` not at all | Monniaux & Boulmé 2022 §2.1; 3.5 changelog |
| Coq extraction to OCaml, OCaml compiler and runtime | in TCB; extractor emits `Obj.magic`; no extractor bug known to cause miscompilation | Monniaux & Boulmé 2022 §2.2 |
| Axioms: excluded middle, functional extensionality, proof irrelevance | used; do not introduce inconsistency per the cited metatheory | Monniaux & Boulmé 2022 §3.1 |
| External OCaml oracles (e.g. register allocator) | untrusted; checked by verified validators or treated as pure functions | Monniaux & Boulmé 2022 §3.3; 2.0 news |
| Whole-program assumption | "the formal guarantees of semantic preservation apply only to whole programs that have been compiled as a whole by CompCert C" | compcert-C.html |

### 2.6 Release milestones (from compcert.org news and the 3.18 changelog)

| Version | Date | Milestone (source) |
|---|---|---|
| work begun | ca. 2004 | "For the last five years, we have been working…" (CACM 2009); web site created Feb 2008 |
| 1.2 | 2008-03 | First public release (compcert.org news) |
| 1.5 | 2009-08 | Full support for `goto` |
| 1.8 | 2010-09 | Larger C subset incl. side effects in expressions; x86-32 port |
| 1.9 | 2011-08 | Reference C interpreter; "stronger semantic preservation results" |
| 1.11 | 2012-07 | Full formalisation and proof of floating-point arithmetic; inlining, constant propagation, CSE |
| 1.13 | 2013-03 | One-past-the-end pointer semantics as in ISO C |
| 2.0 | 2013-06 | `long long`; register allocator based on a posteriori validation |
| 2.3 | 2014-05 | Formally verified parser; C99 designated initializers |
| 2.5 | 2015-06 | Formally verified type checker; GCC-style extended inline `asm`; better ABI compatibility |
| 2.7 | 2016-06 | Formal account of separate compilation and linking; DWARF for ARM and IA32 |
| 3.0 | 2017-02 | 64-bit targets; x86-64 (first release "that fully supports 64-bit architectures") |
| 3.1 | 2017-08 | RISC-V port (32/64) |
| 3.5 | 2019-02 | Coq development can be rechecked in full with `coqchk` |
| 3.6 | 2019-09 | AArch64 port; if-conversion (`-Obranchless`) |
| 3.8 | 2020-11 | `_Static_assert`; x86-64 Windows (Cygwin 64) |
| 3.9 | 2021-05 | AArch64 on macOS ("Apple silicon"); LGPL 2.1 dual licence; `__builtin_expect`/`__builtin_unreachable` |
| 3.10 | 2021-11 | Bit-fields moved into the verified part; ELF ABI bit-field layout; `clightgen -csyntax` |
| 3.11 | 2022-06 | `_Generic`; Flocq 4.1 |
| 3.12 | 2022-11 | Unstructured `switch` (Duff's device) via optional unverified rewrite; C11 Unicode literals |
| 3.13 | 2023-07 | Fixes in unverified front-end; ARM Thumb compactness; tail-call/`va_list` fix |
| 3.14 | 2024-05 | `free` on zero-size blocks; Clight big-step semantics with two argument models |
| 3.15 | 2024-12 | Value-analysis precision; `_Float16` parsed but rejected on use |
| 3.16 | 2025-09 | PIC/PIE on x86-64, AArch64, RISC-V; 64-bit integer analyses; Rocq 9.0 |
| 3.17 | 2026-02-13 | RISC-V compressed instructions; switch elaboration fixes; Rocq 9.1 |
| 3.18 | 2026-08 | Alignment modelling; stricter `free` semantics; branch relaxation; Flocq 4.2.2; Rocq 9.2; OCaml 5 supported |

### 2.7 Known bugs, evaluations and measurements (by source)

| Item | What it says | Source |
|---|---|---|
| Csmith, 2011 | 325+ bugs reported overall (79 GCC, 202 LLVM); CompCert 1.6: wrong code from `-1 <= (1 && x)` and five similar bugs — all in the unverified front end; a PowerPC stack-frame immediate overflow (a missing constraint in the PPC semantics, caught by the assembler); "a handful of crash errors"; "the only compiler we have tested for which Csmith cannot find wrong-code errors" | Yang, Chen, Eide, Regehr, PLDI 2011 |
| Release 3.5 (2019) | Two ISA-modelling errors — PowerPC `r0` as base register, x86 ZF from FP comparisons — where "the code generated by CompCert was correct, but was proved correct against the wrong specification" | 3.5 changelog |
| Issue #312 (2019) | "A possible case of miscompilation in CompCert 3.5": mbed-crypto test failure on x86-64 with `-fbitfields -fstruct-passing -finline-asm` | GitHub issue #312 |
| Issue #265 (fixed 3.5) | `NULL` as argument to a variadic function on 64-bit platforms | 3.5 changelog; issue search |
| Issue #412 (2021) | "Miscompilation on riscv64 when `-fstruct-passing` is used in CompCert 3.9" | GitHub issue search |
| Issues #473/#474 (closed 2023-01-23) | "possible miscompilation of variable argument access on arm(hf)" (opened by D. Monniaux) | GitHub issue search |
| Issue #418 | Bit-field write to an uninitialised word yields "undefined" in the semantics; found with the reference interpreter; "the only semantic issue that we know of regarding CompCert's forthcoming version 3.10" | Monniaux & Boulmé 2022 §4; TAP 2023 §5 |
| Release 3.13 (2023) | Tail-call optimisation must be disabled in variadic functions, "otherwise a `va_list` structure can get out of scope" | 3.13 changelog |
| Release 3.18 (2026) | x86-64 `Pjmptbl`: zero-extend the 32-bit argument to 64 bits before indexing the jump table (#595); Win64 ABI callee-save XMM registers (#584) | 3.18 changelog |
| Issue #631 (opened 2026-12-16) | PowerPC `set_cr6` clobbers `CR1_2` but this is not reflected in the instruction semantics; "This does not cause any miscompilation" | GitHub issue #631 |
| Monniaux & Boulmé 2022 | Bugs in: FMA printing (argument order), KVX `nand` printed as `and`, `__builtin_memcpy_aligned` wrong offsets (AArch64; and on ARM/AArch64/PowerPC/RISC-V producing wrong code), wrong clobbered-register specifications (AArch64, ARM, RISC-V); none in the verified parts | ESOP 2022 paper §5, §7 |
| TAP 2023 testing | Csmith 2.3.0, YarpGen 1.1, CCG and GCC 12.2.0 torture tests on x86, x86-64, AArch64, ARMv7 (soft/hard FP), PowerPC 32, RISC-V 64, KVX; "each newly added generator or suite triggered new bugs"; "a rarely selected instruction was misprinted; our macro-instruction for stack frame allocation did something incorrect but that almost always worked" | Monniaux, Gourdin, Boulmé, Lebeltel, TAP 2023 |
| Project claim: performance | "about 90% of the performance of GCC version 11 at optimization level 1" on ARM64; "twice as fast as `gcc -O0`" and "approximately 10% slower than GCC at `-O1`" (3.18 manual ch. 1) | manual ch. 1 |
| Project claim: older benchmarks | ~10% slower than GCC 4 `-O1`, 15% slower `-O2`, 20% slower `-O3` (PowerPC/ARM; IBM Power7) | compcert-C.html |
| Third-party 2026 measurement | CompCert benchmark suite ~28% slower than `gcc -O2`; PolyBench ~55% slower; even with GCC's `-fwrapv -fno-strict-aliasing -ffp-contract=off -fno-tree-vectorize`, 26% and 54% slower | InfraAI & LDOS blog, 2026-11-13 (blog; not peer-reviewed) |
| Airbus evaluation (2012) | Average WCET improvement per task 10.6%; code size −13.8% vs the unoptimised legacy compiler (3600 files, CompCert 1.9, PowerPC MPC755) | Bedin França et al., ERTS2 2012 |
| MTU evaluation (2018) | Total processor load (WCET) ~28% smaller; worst-case stack usage ~40% smaller; code segment slightly smaller, vs the unoptimised legacy compiler | Kästner et al., ERTS2 2018 |

### 2.8 Derivatives and related work (see §3.8 for detail)

| Project | Relationship to CompCert | Source |
|---|---|---|
| VST / Verifiable C (Princeton) | Program logic for C proved sound w.r.t. CompCert C's operational semantics; "Compositional CompCert" (POPL 2015); uses the CompCert semantics down to assembly | vst.cs.princeton.edu |
| `clightgen` | CompCert tool that emits a Coq AST (Clight, or CompCert C syntax with `-csyntax`) from C | Changelog 3.1, 3.8, 3.10 |
| Reference interpreter (`ccomp -interp`) | Executable interpreter for CompCert C in the CompCert distribution since 1.9 | compcert.org news; `Driver.ml`; manual ch. 4 |
| CompCertS | Memory-aware verified compiler with pointer-as-integer semantics and failure-capable allocation (Besson, Blazy, Wilke, JAR 2019) | Springer article page |
| CompCertM | "CompCert with C-Assembly Linking and Lightweight Modular Verification" (Song et al., POPL 2020) | Monniaux & Boulmé 2022 ref. [49]; ACM DOI 10.1145/3371091 |
| CompCertTSO | Verified compiler for relaxed-memory concurrency (Ševčík et al., J. ACM 2013) | CompCertS reference list; search snippet |
| CompCertELF | Verified separate compilation of C into ELF object files (Wang et al., OOPSLA 2020) | Monniaux & Boulmé 2022 §5.4 ref. [56] |
| CompCert-KVX | Fork with optimisations and a Kalray KVX VLIW back end; scheduling, hash-consing | Monniaux & Boulmé 2022 §1, §3.4, §5.3 |
| CompCert-SSA | Fork adding SSA-based optimisations; "fuel" axiom | Monniaux & Boulmé 2022 §1, §3.3 |
| Velus | Formally verified compiler for Lustre targeting CompCert's Clight semantics (Bourke et al., PLDI 2017) | Monniaux & Boulmé 2022 §4 ref. [9] |
| Œuf | Extracts Gallina to Cminor, then uses CompCert (Mullen et al., CPP 2018) | Monniaux & Boulmé 2022 §2.2 ref. [40] |
| CertiCoq | Extracts to Clight for compilation by any C compiler | Monniaux & Boulmé 2022 §2.2 ref. [43] |
| HACL* | Verified F* library compiled to C; "the generated C code can itself be compiled via the CompCert verified C compiler or mainstream compilers like GCC or CLANG" | eprint.iacr.org/2017/536 |
| Valex (AbsInt) | A posteriori translation validation of assembling and linking (PowerPC, as of 2018) | manual ch. 1; ERTS2 2018 §4.4 |

---

## 3. Per-topic detail

### 3.1 What CompCert is and its history

**Origin and people.** CompCert is the main result of the CompCert project at Inria (the 2009 CACM paper is by Xavier Leroy at INRIA Paris-Rocquencourt; the 3.18 manual is by "Xavier Leroy, Collège de France and Inria"). The award citations on compcert.org name Xavier Leroy, Sandrine Blazy, Zaynah Dargaye, Jacques-Henri Jourdan, Michael Schmidt, Bernhard Schommer and Jean-Baptiste Tristan. The project's own framing: "The CompCert project investigates the formal verification of realistic compilers usable for critical embedded software" (compcert.org).

**Timeline.** The 2009 CACM paper says the work had been under way "for the last five years" (so from about 2004). The web site was created in February 2008 and the first public release, version 1.2, followed in March 2008. Working sources moved to GitHub in September 2014; a licensing agreement with AbsInt was announced in June 2014, and the ERTS2 2018 paper says "since 2015 the CompCert compiler has been commercially available". Version 3.18 (August 2026) is the latest release as of 2026-12-20. Milestones are listed in table 2.6.

**The source language.** The manual (ch. 1 and ch. 5) and compcert-C.html describe the accepted dialect:

- "almost all of the ISO C 2011, ISO C 1999 and ANSI C languages, with some exceptions and a few extensions" (manual ch. 1);
- exceptions: **variable-length arrays are not supported**; **`setjmp`/`longjmp` are not guaranteed to work**; by default `switch` statements must be structured as in MISRA-C, and unstructured `switch` (Duff's device) requires `-funstructured-switch`, which the 3.12 changelog describes as "an optional, unverified code rewrite";
- ISO C11 features supported: `_Alignof` and `_Alignas`, anonymous structures and unions, `_Static_assert` and `_Generic`, Unicode string literals and character constants (manual ch. 1);
- extensions taken from GNU and Diab C: pragmas and attributes (alignment, section placement, struct packing, inlining), built-in functions, inline assembly with GNU-style arguments;
- restrictions/quirks: `long double` is the same size as `double` (3.2 changelog: "make sure `sizeof(long double) = sizeof(double)` in all contexts"); `_Complex` and `_Imaginary` are reserved keywords that are rejected (3.6 changelog); CompCert C "has no notion of local static variable" (local statics are pulled to global scope during elaboration, manual ch. 1); two optional unverified preprocessing modes (`-fstruct-passing`, `-finline-asm`) and `-fall` "activates structure passing, bitfields, and inline assembly" (Monniaux & Boulmé 2022 §4). Bit-fields were implemented by an unverified source-to-source translation until release 3.10 moved them into the verified part (compcert.org news 3.10; changelog 3.10).

**Licence.** "CompCert is not free software. This non-commercial release can only be used for evaluation, research, educational and personal purposes. A commercial version of CompCert, without this restriction and with professional support and extra features, can be purchased from AbsInt" (GitHub README). Copyright: "Institut National de Recherche en Informatique et en Automatique (INRIA) and AbsInt Angewandte Informatik GmbH". Release 3.9 (2021) relicensed the dual-licensed source files from GPL 2 to LGPL 2.1, "plus the Inria non-commercial license" (3.9 changelog; compcert.org news).

**Targets.** Five `Asm` language variants: PowerPC, ARM 32-bit, AArch64, x86, RISC-V (manual ch. 1). Table 2.4 gives the architectures, ABIs and operating systems. Version 3.16 (2025) added position-independent code and executables for x86-64, AArch64 and RISC-V (changelog 3.16). AbsInt's commercial announcement of March 2026 also names TriCore among the supported architectures (AbsInt press release).

**Status and activity (2026-12-20).** Release 3.18 (August 2026) "improves the formal modeling of alignment constraints and the `free()` function, fixes a number of minor bugs, and adds full compatibility with Rocq 9.2" (compcert.org news). The changelog shows continued work: 3.17 on 2026-02-13, 3.18 in August 2026; the GitHub issue tracker shows a new issue (#631, "Incorrect modeling of some PowerPC instructions") opened on 2026-12-16. The repository is `https://github.com/AbsInt/CompCert`.

### 3.2 The chain of intermediate languages and passes

**Three parts.** compcert-C.html describes the compiler as three parts:

1. **Parsing, type-checking, pre-simplifications** ("not formally verified", except the parser). Unsupported constructs (e.g. VLAs) are rejected; block-scoped local variables are renamed and lifted to function-local scope; unstructured `switch` statements are rewritten to structured `switch` with `goto`. The result can be printed in concrete C syntax with `-dc` for inspection (compcert-C.html).
2. **Compilation of CompCert C AST to assembly AST** — "the bulk of the compiler and the one that is proved correct in Coq" (compcert-C.html). The manual calls this "phase 3" and describes it as 8 intermediate languages and 15 compilation passes; `Compiler.v` v3.18 contains 21 pass relations across 10 languages (table 2.2).
3. **Assembling and linking** — "not yet formally verified" (compcert-C.html); the system assembler and linker are called.

**The pass list.** Table 2.2 lists the 21 pass relations in the order composed in `transf_c_program` (`driver/Compiler.v`, v3.18): `SimplExpr`, `SimplLocals`, `Cshmgen`, `Cminorgen`, `Selection`, `RTLgen`, `Tailcall`, `Inlining`, `Renumber`, `Constprop`, `Renumber`, `CSE`, `Deadcode`, `Unusedglob`, `Allocation`, `Tunneling`, `Linearize`, `CleanupLabels`, `Debugvar`, `Stacking`, `Asmgen`. Optional passes are wrapped in `match_if Compopts.<flag>` (so the pass identity relation is used when the flag is off) and `partial_if`. `Compiler.v` notes that the `mkpass`/`:::` combinators "ensure that the passes are composable … and that they commute with linking (property `TransfLink`, inferred by the type class mechanism of Coq)".

**What each language adds.** The CACM 2009 Figure 1 labels the chain as: simplifications, type elimination, stack pre-allocation (Clight → C#minor → Cminor), instruction selection (Cminor → CminorSel), CFG construction (RTL), register allocation, branch tunneling, code linearisation, spilling/reloading, calling conventions, layout of stack frames, target code generation (Mach → PPC/Asm). Cminor is "a simple, untyped intermediate language featuring both structured (if/else, loops) and unstructured control (goto)" (ERTS2 2018). The `Asm` target language is per architecture, and its pseudo-instructions (stack-frame (de)allocation, memory copy, jump tables, builtins, constant loading, symbol addresses) are expanded by unverified OCaml in `Asmexpand` (Monniaux & Boulmé 2022 §5.2).

**Semantics of the languages.** "All intermediate languages are given formal semantics, and each of the transformation passes is proved to preserve semantics" (compcert-C.html). The CACM 2009 paper says Clight's semantics is "formally defined in big-step operational style", is deterministic, and "makes precise a number of behaviors left unspecified or undefined in the ISO C standard, such as the sizes of data types, the results of signed arithmetic operations in case of overflow, and the evaluation order. Other undeclared C behaviors are consistently turned into 'going wrong' behaviors, such as dereferencing the null pointer or accessing arrays out of bounds." CompCert C (`Csyntax`) is the language with nondeterministic evaluation order; `Cstrategy` is a "strategy" semantics that fixes an evaluation order, and `Compiler.v` proves a strategy simulation between `Csem` and `Cstrategy`. At the bottom, the `Asm` semantics is small-step (Monniaux & Boulmé 2022 §5.2). The proof framework is a trace semantics (`Smallstep` is imported by `Compiler.v`; the `Compiler.v` comments speak of "forward simulations", "receptiveness of the source language" and "determinacy of `Asm`"). The 3.14 changelog notes the Clight big-step semantics now supports two models for function arguments ("either as stack-allocated variables or as register-like temporaries").

**Optimisations performed** (manual ch. 1): register allocation using graph colouring and iterated register coalescing; instruction selection; constant propagation; common subexpression elimination; dead-code elimination; function inlining; tail-call elimination; if-conversion. "Loop optimizations are not performed yet" (manual ch. 1). The driver options (`Driver.ml`, v3.18) confirm the optimisations are on by default at `-O` (`-O` is on by default; `-O0` turns them off; `-Os`, `-Obranchless`, `-fpic`/`-fpie`, `-ffpu`, alignment flags). Instruction scheduling was developed in a research extension (Tristan & Leroy) but "their developments were not integrated into CompCert releases" (Monniaux & Boulmé 2022 §5.3, footnote 37); CompCert-KVX adds scheduling.

**Reference interpreter.** Since 1.9 (2011) the distribution includes a reference C interpreter (`ccomp -interp`, with `-trace`, `-random`, `-all`, `-main`, manual ch. 4; `Driver.ml`). Monniaux & Boulmé mention it as a way to witness undefined behaviour (e.g. the bit-field issue #418). The 1.9 news entry says it came with "stronger semantic preservation results".

### 3.3 The theorem

**Informal statement (manual ch. 1).**

> "Semantic preservation theorem: For all source programs S and compiler-generated code C, if the compiler, applied to the source S, produces the code C, without reporting a compile-time error, then the observable behavior of C improves on one of the allowed observable behaviors of S."

The manual adds that in CompCert this is proved "taking S to be abstract syntax trees for the CompCert C language (after preprocessing, parsing, type-checking and elaboration), and C to be abstract syntax trees for the assembly-level Asm language (before assembling and linking)", and highlights three points: the compiler may fail at compile time; it may select one of the possible behaviours of the source (C evaluation order is nondeterministic); and it may *improve* behaviour by converting a run-time error into a more defined behaviour (e.g. if the erroneous computation is optimised away). If the source is known to be free of run-time errors, improvement never takes place.

**Observable behaviour.** Following the ISO C standards, the manual lists: whether the program terminates or diverges, and if it terminates whether normally or on an error (an undefined behaviour such as integer division by zero); all calls to standard library functions performing I/O (`printf`, `getchar`, …); all reads and writes to global variables of volatile type. "The observable behavior of a program is, therefore, a *trace* of all I/O and volatile operations it performs, plus an indication of whether it terminates and how it terminates (normally or on an error)." Execution time and memory consumption are explicitly not observed (manual ch. 1).

**The 2009 formulation (CACM).** Leroy defines the strongest notion as equality of behaviours (1), relaxes it to (2): `S safe ⇒ (∀B, C ⇓ B ⇒ S ⇓ B)`, where `S safe` means no possible behaviour of S is a "going wrong" behaviour; and, for deterministic source and target languages, to (3): `∀B ∉ Wrong, S ⇓ B ⇒ C ⇓ B`. A "verified compiler" is defined by (6): `∀S, C, Comp(S) = OK(C) ⇒ S ≈ C` — a compiler that always fails is trivially verified, "although useless". The consequence for source-level verification (property (4)) is that if a sound source-level tool establishes a property Spec of S, the compiled code satisfies Spec too (manual ch. 1 gives the same corollary).

**The Coq statements (`driver/Compiler.v`, v3.18).** The file defines, in order:

- `CompCert's_passes`: the list of 21 `mkpass …match_prog` relations (table 2.2); `match_prog` is `pass_match (compose_passes CompCert's_passes)`; `Theorem transf_c_program_match: transf_c_program p = OK tp -> match_prog p tp`.
- `Theorem cstrategy_semantic_preservation: match_prog p tp -> forward_simulation (Cstrategy.semantics p) (Asm.semantics tp) /\ backward_simulation (atomic (Cstrategy.semantics p)) (Asm.semantics tp)`.
- `Theorem c_semantic_preservation: match_prog p tp -> backward_simulation (Csem.semantics p) (Asm.semantics tp)` — proved by composing a backward simulation from `Csem` to `atomic (Cstrategy)` (`Cstrategy.strategy_simulation`, `Csem.semantics_single_events`) with the `Cstrategy`→`Asm` backward simulation.
- `Theorem transf_c_program_correct: transf_c_program p = OK tp -> backward_simulation (Csem.semantics p) (Asm.semantics tp)`.
- `Theorem separate_transf_c_program_correct`: separate compilation. The comment in `Compiler.v` states: given a nonempty list of C compilation units `C1 … Cn` that compile to Asm units `A1 … An` and that link together to a whole C program, the Asm units link together to a whole Asm program which preserves the semantics of the C program, "in the sense that there exists a backward simulation of the dynamic semantics of `asm_program` by the dynamic semantics of `c_program`". (The fetched text of the theorem's proof was truncated on the line after `exists asm_program, link_list asm_units = Some asm_program /\`; the backward-simulation conclusion is stated in the comment above it.) The formal account of separate compilation and linking was added in release 2.7 (compcert.org news, 2016), following the approach of Kang et al., "Lightweight verification of separate compilation" (POPL 2016) (cited as [24] by Monniaux & Boulmé 2022).

**Forward and backward simulation.** The header comment of the semantic-preservation section of `Compiler.v` describes the structure exactly: "Forward simulations from `[Cstrategy]` to `[Asm]` (composition of the forward simulations for each pass). Backward simulations for the same languages (derived from the forward simulation, using receptiveness of the source language and determinacy of `[Asm]`). Backward simulation from `[Csem]` to `[Asm]` (composition of two backward simulations)." `forward_to_backward_simulation` is applied with `atomic_receptive (Cstrategy.semantics_strongly_receptive)` and `Asm.semantics_determinate`.

**External functions and the ABI.** The theorem relates a whole program started from `main` to the generated assembly program. Calls to functions outside the compiled code are modelled as observable external-call events: "Calls to the standard library are just calls to external functions, and the sequence of these calls, as observable events, in the source semantics is reflected in the assembly code — except for the heap memory allocation and deallocation functions `malloc()` and `free()`, which have special treatment and are given specific semantics (creation and destruction of memory blocks in the CompCert memory model)" (Monniaux & Boulmé 2022 §6.3). The theorem "does not discuss functions compiled with other compilers calling a function compiled using CompCert", and "none of these other ABIs were formalized" (Monniaux & Boulmé 2022 §6.2, quoting the manual's statement that CompCert "attempts to generate object code that respects the Application Binary Interface of the target platform"). compcert-C.html states the same scope: "the formal guarantees of semantic preservation apply only to whole programs that have been compiled as a whole by CompCert C."

**What follows.** From the manual ch. 1 and the CACM paper: (a) no new "going wrong" behaviour, so a source program proved free of run-time errors yields an executable free of them ("if S does not go wrong, neither does C"); (b) every observable I/O and volatile trace of the compiled code is an allowed trace of the source, and termination/divergence is preserved; (c) any safety or liveness property proved on the source carries over to the executable (the manual's corollary); (d) the compiler may reduce nondeterminism and may replace undefined behaviour with defined behaviour; (e) compilation may fail.

### 3.4 Proof engineering

**Proof assistant and size.** The proof is in the Rocq/Coq proof assistant (the manual calls it "the Rocq prover, previously known as the Coq proof assistant"). The ERTS2 2018 paper reports: "At 100,000 lines of Coq and 6 person-years of effort, CompCert's proof is among the largest ever performed with a proof assistant." (This is the paper's figure; the 2009 CACM paper's own line-count figure was not captured in the portion fetched — see §6.) The 3.18 manual is distributed under CC BY-NC-SA 4.0.

**Tooling and compatibility (2026).** 3.18 builds with Rocq/Coq "any version between 9.2 and 8.15", OCaml 4.05 or later, and Menhir 20200624 or later (download page); 3.18 changelog: "OCaml 5 is now officially supported", Flocq updated to 4.2.2, Rocq 9.2 supported, `rocq` called directly instead of the `coq*` wrappers. The vendored Flocq library supplies the floating-point formalisation (used since 1.11; Flocq 4.1 in 3.11, 3.2.2/4.2.1/4.2.2 in later releases).

**Extraction.** "CompCert is not directly executed within Coq. Instead, the Coq code is *extracted* to OCaml code, then linked with some manually written OCaml code" (Monniaux & Boulmé 2022 §2.2). The extractor, the OCaml compiler and runtime are in the TCB; the extractor emits `Obj.magic` to bridge Coq's dependent types. No extractor bug is known to cause CompCert miscompilation (Monniaux & Boulmé 2022 §2.2). The extracted compiler together with the hand-written OCaml driver is the `ccomp` executable (`driver/Driver.ml`).

**Independent checking.** Since 3.5 (2019) "the Coq development can now be rechecked in full using `coqchk`" (compcert.org news; 3.5 changelog, contributed by Vincent Laporte). Monniaux & Boulmé note that `coqchk -o` lists disabled guard conditions and that there are none in CompCert; `vm_compute` is called a few times, `native_compute` never (§2.1).

**Axioms and oracles.** The development uses classical logic (excluded middle), functional extensionality and proof irrelevance; Monniaux & Boulmé cite models showing they do not introduce inconsistency (§3.1). External OCaml functions are axiomatised as pure functions; "CompCert calls a number of OCaml auxiliary functions as pure functions, most notably the register allocator. These functions are 'oracles', in the sense that they are not trusted to return correct results; their results are used to guide compilation choices, and may be submitted to checks" (§3.3). The register allocator has been "based on a posteriori validation" since 2.0 (compcert.org news). Non-terminating searches in the dataflow analyses use a "fuel" constant, `Iteration.PrimIter` with `num_iterations = 10^12` (§3.3).

**Proof structure.** The proof is split into one semantic-preservation proof per pass (the manual says "15 separate proofs of semantic preservation, one for each pass" — an older count; `Compiler.v` v3.18 composes 21 pass relations, each with a `match_prog` lemma), and the top-level theorem follows by composition (`compose_forward_simulations`, `compose_backward_simulation`). The CACM paper's section 4 uses register allocation as the worked example of the proof technique. The proof has been maintained across Coq/Rocq versions for nearly two decades; the changelogs record routine adaptation work (e.g. 3.14 "Revised most uses of the `intuition` tactic"; 3.18 "Cleaned-up the Rocq code to address Rocq 9.2 warnings").

**Cost of a pass.** The 2026 InfraAI & LDOS blog (third-party) contrasts the two styles the CompCert code base uses — direct verified dataflow passes (`Constprop.v`, `CSE.v`, `Deadcode.v`) whose algorithm and proof are "inseparable", versus translation-validation-style passes where an untrusted oracle proposes and a verified checker validates — and notes that with direct verification "a change to a single analysis rule can invalidate proof chains across hundreds of lines of Rocq". Monniaux & Boulmé make a related observation for the may-return monad used in CompCert-KVX: rewriting CompCert's proof style around it "represents a lot of reengineering work" (§3.3). No build or proof-checking time measurement was found in the sources fetched (§6).

### 3.5 What is NOT verified — the trust base

The project's own statement (manual ch. 1): "only phase 3 (from CompCert C AST to Asm AST) and the parser in phase 2 are formalized and proved correct in Rocq/Coq"; "as of this writing, about 90% of the compiler's algorithms (including all optimizations and all code generation algorithms) are proved correct in Rocq/Coq, but the remaining 10% (including elaboration, presimplifications, assembling and linking) are not verified". For assembling and linking "we have no formal guarantees yet, but the Valex tool, available from AbsInt, provides additional assurance via *a posteriori* validation of the executable produced by the external assembler and linker." Table 2.5 summarises the items; the detail follows.

**Before the verified core.**

- **Preprocessor**: an external C preprocessor, not part of the CompCert distribution (manual ch. 1). In the MTU qualification, the gcc preprocessor was "validated using a preprocessor testsuite" (ERTS2 2018 §6).
- **Parsing**: "significant parts of the parser and the typechecker of CompCert C are formally verified. The formally verified parser is implemented using the Menhir parser generator, and there is a formal verification of its correctness with respect to an attribute LR(1) grammar. It relies on an unverified 'pre-parser' to distinguish identifier types introduced by `typedef` from other identifiers (a well-known issue of context-free parsing of C programs)" (Monniaux & Boulmé 2022 §4). The parser work is Jourdan, Pottier & Leroy, "Validating LR(1) parsers" (ESOP 2012), referenced in ERTS2 2018; release 2.3 (2014) announced "a formally-verified parser"; 3.6 improved it ("fewer run-time checks, faster validation, no axioms").
- **Elaboration and pre-simplification**: "It produces an AST which is then simplified and annotated with types, by another unverified pass, called *elaboration*. Finally, the resulting CompCert C program is typechecked, by the formally verified typechecker" (Monniaux & Boulmé 2022 §4). The type checker was added in 2.5 (2015).
- **Semantics mismatches**: the paper lists observed divergences between CompCert's formal C semantics and the standard: a scoping-rule misimplementation (commit 99918e4), an anonymous-fields initialisation difference (issue #411), the bit-field "undefined" issue (#418), and two mismatches found by testing (TAP 2023 §5): "memory allocation is supposed to always return a valid pointer (e.g. not NULL), unlike the standard's malloc function" and "storing a bitfield in an otherwise uninitialized structure, then reading from it, yields an undefined (uninitialized) value whereas it should yield the value stored". TAP 2023 adds that neither currently causes miscompilation because CompCert's optimisations do not exploit these shortcuts.

**After the verified core.**

- **Pseudo-instruction expansion and printing**: the verified part "do[es] not output machine code, let alone textual assembly code. Instead, they construct a data structure describing a set of global definitions"; pseudo-instructions "are expanded by unverified OCaml into a sequence of actual processor instructions", and `TargetPrinter` prints the textual assembly (Monniaux & Boulmé 2022 §5). The paper's conclusion: "most bugs were found in the very last part of the back-end, which expands and prints assembly instructions", caused by "the tedium of writing correct printers for each instruction with appropriate operand ordering, and the lack of systematic unit testing of the printers", "the number of different cases … in the expansion of pseudo-instructions", and "the difficulties in keeping synchronized the specification of the pseudo-assembly instructions (in Coq) and the code performing their expansion, in two different files" (§7). TAP 2023 repeats that "the expansion of macro-instructions … has been identified as the main source of miscompilation bugs in CompCert (which, however, remain rare)".
- **Assembler and linker**: external (GNU binutils or Diab); Valex checks "that every function defined in a C source file compiled by CompCert and not optimized away by it can be found in the linked executable and that its disassembled machine instructions match the abstract assembly code", plus symbol usage, variable size/initialisation and section placement; as of 2018 Valex could check "linked PowerPC executables … using the Diab assembler and linker … or the GCC tool chain (version 4.8, together with GNU binutils 2.24)" (ERTS2 2018 §4.4). This is validation, not proof, and the checker is a separate tool. CompCertELF (research) extends CompCert "with a verified assembler for the x86 target" and a verified linker for a subset of ELF on x86-32 (Monniaux & Boulmé 2022 §5.4).
- **ABI and calling conventions**: "CompCert's application binary interface (ABI) is not specified in a single point… none of these other ABIs were formalized, so the statement of differences in the manual is not based on formal analysis of compatibility, but rather on human analysis" (§6.2). The manual describes ABI differences with other compilers.
- **Runtime system and C library**: "CompCert makes no assumption about it — calls to the standard library are just calls to external functions"; `malloc`/`free` are special. "CompCert assumes that this allocator is correct with respect to CompCert's *infinite* memory model. In particular, CompCert assumes that malloc always succeeds and never returns the null pointer, which seems unsound… This assumption of infinite memory has been removed in CompCertS" (§6.3). Basic floating-point operations "have a semantics defined according to IEEE-754 in round-to-nearest mode. This assumes no change to the rounding mode through a library call or direct access to special CPU registers." Software-emulated arithmetic (e.g. division on targets without hardware support) is either trusted hardware, a trusted runtime call, or — if expanded inside CompCert — proved (§6.3).
- **Coq kernel and extraction**: "on average, one critical bug has been found every year in Coq" (Monniaux & Boulmé quoting Sozeau et al.); the kernel is in the TCB; `vm_compute` is used a few times; the extractor and OCaml are in the TCB (§2).
- **The compiler's own assumptions**: compilation succeeds (a compiler that always fails is trivially correct); the program is compiled as a whole; the source program is free of undefined behaviour for the strongest guarantees.

**Bugs that actually occurred (verified parts vs TCB).** Monniaux & Boulmé's summary: "None of the problems found were in the verified parts of CompCert… Two bugs were found in the front-end elaboration rules, 'corner cases' that should be rarely found in real programs… A few subtle semantic bugs were also found in some back-ends. However, most bugs were found in the very last part of the back-end, which expands and prints assembly instructions." Examples they cite: FMA instructions printed with arguments in the wrong order (commit 2ce5e496); KVX `nand` printed as `and` (commit e2618b31); `__builtin_memcpy_aligned` not checking alignment and generating improper offsets on AArch64 (commit c8ccecc); a wrong register-aliasing test in the same builtin on ARM, AArch64, PowerPC and RISC-V "resulted in successful compilation, assembly and linking with incorrect code being emitted" (commit c2c871c); wrong clobbered-register specifications on AArch64, ARM and RISC-V (commits 0df99dc4, a4cfb9c2, 39710f78) where "it seems that none of these bugs could result in the generation of incorrect code". Release 3.5 fixed two specification errors where "the code generated by CompCert was correct, but was proved correct against the wrong specification" (PowerPC base register 0; x86 ZF flag after FP comparisons). Release 3.18 fixed an x86-64 `Pjmptbl` truncation (#595) and a Win64 callee-save XMM inconsistency (#584). Issue #631 (2026-12-16) reports a PowerPC instruction-model omission (`set_cr6` clobbers `CR1_2`, not reflected in the semantics) that the reporter says does not cause miscompilation.

**The va_list item.** The brief for this research mentioned an "x86-64 `va_list` front-end bug found by fuzzing around 2020". I could not find such a bug (see §6). What the sources do show: issue #265 ("NULL as argument to a variadic function on 64-bit platforms", fixed in 3.5, 2019); the 3.13 changelog fix that tail-call optimisation must be disabled in variadic functions so that a `va_list` structure does not get out of scope; the 3.9 fix for PowerPC variadic functions' first variadic parameter position; and issues #473/#474 ("possible miscompilation of variable argument access on arm(hf)", closed 2023-01-23).

### 3.6 Evidence and evaluation

**Csmith (Yang, Chen, Eide, Regehr, PLDI 2011, "Finding and understanding bugs in C compilers").** Csmith is a random C program generator that avoids the 191 undefined and 52 unspecified behaviours of C99, used for randomized differential testing. The paper reports:

- "we have reported more than 325 previously unknown bugs to compiler developers"; 79 GCC bugs and 202 LLVM bugs; 11 compiler teams; "Every compiler we tested was found to crash and also to silently generate wrong code when presented with valid input."
- On CompCert 1.6 (PowerPC): the first silent wrong-code error was `int bar (unsigned x) { return -1 <= (1 && x); }`, for which CompCert 1.6 generated code returning 0 instead of 1; "This bug and five others like it were in CompCert's unverified front-end code. Partly in response to these bug reports, the main CompCert developer expanded the verified portion of CompCert to include C's integer promotions and other tricky implicit casts."
- A second problem: a large PowerPC stack frame `stwu r1, -44432(r1)` whose 16-bit displacement field overflowed; "CompCert's PPC semantics failed to specify a constraint on the width of this immediate value, on the assumption that the assembler would catch out-of-range values." They "also found a handful of crash errors in CompCert."
- "The striking thing about our CompCert results is that the middle-end bugs we found in all other compilers are absent. As of early 2011, the under-development version of CompCert is the only compiler we have tested for which Csmith cannot find wrong-code errors. This is not for lack of trying: we have devoted about six CPU-years to the task."

The manual (ch. 1) quotes the same passage. Note that Csmith does not generate variadic functions, floating point, unions, dynamic allocation or recursion (per the paper's list of features not supported).

**Later testing.** Monniaux, Gourdin, Boulmé and Lebeltel, "Testing a Formally Verified Compiler" (TAP 2023), report a testing and continuous-integration framework for CompCert and its extensions: Csmith 2.3.0, YarpGen 1.1, CCG and the GCC 12.2.0 torture test suite, run on x86, x86-64, AArch64, ARMv7 (soft/hard FP), PowerPC 32, RISC-V 64 and KVX, with C-Reduce for test-case reduction and Valgrind/sanitizers to avoid undefined-behaviour reductions. "Each newly added generator or suite triggered new bugs (in our own extensions, or in upstream recent extensions not yet covered by AbsInt's tests)." They note that the test suite used for the AbsInt qualification (which "involves a large test suite, including the standard compliance suite SuperTest") is not publicly available. They also describe the six classes of failure not prevented by the proof (compilation failure, timeout, assemble/link error, source-semantics mismatch, assembly-semantics mismatch, macro-instruction mis-expansion/misprinting) and say "our testing approach currently lacks a complete unit testing system that would match the semantics of abstract (pseudo-)instructions … to that on the target processor".

**Performance.** The project's own figures:

- 3.18 manual ch. 1: "on ARM 64 bits, about 90% of the performance of GCC version 11 at optimization level 1"; "on a variety of benchmarks and platforms, the code generated by CompCert runs generally twice as fast as the code generated by GCC without optimizations (`gcc -O0`), and approximately 10% slower than GCC at optimization level 1 (`gcc -O1`)"; "By lack of aggressive loop optimizations, performance is lower on codes involving lots of matrix computations."
- compcert-C.html: "on PowerPC and ARM … approximately 10% slower than GCC 4 at optimization level 1 (`gcc -O1`), 15% slower at optimization level 2 (`gcc -O2`) and 20% slower at optimization level 3 (`gcc -O3`)"; measurements on an IBM Power7 running Linux (older numbers).
- A 2026 third-party blog post ("Can a formally-verified C compiler be as performant as gcc -O2?", InfraAI & LDOS, 2026-11-13) reports that "the CompCert benchmarks, a suite of test programs that ships with CompCert, run roughly 28% slower than when compiled by `gcc -O2`, and the PolyBench loop-nest benchmarks run about 55% slower", and that disabling GCC's signed-overflow, strict-aliasing, FMA-contraction and vectorisation optimisations (`-fwrapv -fno-strict-aliasing -ffp-contract=off -fno-tree-vectorize`) still leaves CompCert 26% (CompCert benchmarks) and 54% (PolyBench) slower — attributing the gap mainly to missing optimisations (e.g. loop-invariant code motion, loop rotation, better dead-store and stack-aliasing analysis, false-dependency breaking). This is a blog, not peer-reviewed.
- Industrial WCET/code-size comparisons are given in §3.7 (Airbus: average WCET −10.6%, code size −13.8%; MTU: WCET ~28% smaller, stack ~40% smaller than an unoptimised legacy compiler).

No benchmark or test suite was run for this research; all figures are the sources' own reports.

### 3.7 Industrial use

**The commercial channel.** AbsInt markets CompCert, the Valex translation-validation tool and a "Qualification Support Kit" (AbsInt press release 2026-03-20; ERTS2 2018). ERTS2 2018: "AbsInt markets a version of CompCert suitable for qualification for safety-critical applications, e.g. nuclear power plants and avionics" (TAP 2023 §3). AbsInt's own claim (press release): CompCert "has been successfully deployed in commercial projects for many years, and previously achieved qualification for safety-critical industry applications certified under IEC 60880 and IEC 61508", and is "the first commercially available optimizing compiler that has been formally verified".

**MTU Friedrichshafen — nuclear emergency-generator engine control (ERTS2 2018).** Kästner, Barrho, Wünsche, Schlickling, Schommer, Schmidt, Ferdinand, Leroy and Blazy, "CompCert: Practical Experience on Integrating and Qualifying a Formally Verified Optimizing Compiler" (ERTS2 2018):

- Application: MTU develops diesel engines "deployed in civil nuclear power plants as drivers for emergency generators"; the ECU software "performs only safety functions"; it consists of handwritten C and SCADE-generated C; standards IEC 60880 and IEC 61508:2010 part 3 (SCL3); C subset restricted (integers only, no enums, unions or bit-fields).
- Integration: CompCert "focuses on the task of compilation and includes neither preprocessor, assembler, nor linker"; the legacy toolchain's gcc preprocessor and assembler/linker are kept; Valex checks the linked executable against CompCert's abstract assembly (in JSON via `-sdump`). CompCert did not accept the legacy compiler's interrupt pragma or inline assembly, so those were hand-coded in separate assembly files.
- Qualification strategy ("three columns"): testsuite validation (gcc preprocessor validated with a preprocessor testsuite; Astree with RuleChecker for coding rules and runtime errors), formal verification (the CompCert proof), translation validation (Valex). "Behaviors undefined according to the C semantics are not covered by the formal correctness proof of CompCert… Therefore we use Astree to complement the formal correctness argument of CompCert."
- Results: code segment slightly smaller and data segment "almost identical" compared with the legacy compiler configured without optimisation; total processor load (WCET, computed with aiT) "about 28% smaller"; worst-case stack usage (StackAnalyzer) "around 40% smaller"; "all functional tests passed".
- "For more than five years CompCert has fully covered the chosen range of constructs even during earlier phases of its development."

The ERTS2 2018 abstract states the paper "gives an overview of the use of CompCert to gain certification credits for a highly safety-critical industry application, certified according to IEC 60880".

**Airbus — DO-178B Level A flight-control software (ERTS2 2012, and the 2026 qualification).**

- Bedin França, Blazy, Favre-Felix, Leroy, Pantel and Souyris, "Formally verified optimizing compilation in ACG-based flight control software" (ERTS2 2012), all but Blazy, Leroy and Pantel at AIRBUS Operations SAS: "an evaluation of the CompCert formally specified and verified optimizing compiler for the development of DO-178 level A flight control software". The application is ACG-generated C from SCADE sheets compiled with CompCert 1.9 for an MPC755 PowerPC; about 3600 files (≈ 3600 SCADE sheets, 3.96 MB of assembly with the default compiler); the `__builtin_annot` annotation mechanism carries traceability and timing information into the assembly for the a3 WCET analyser. "CompCert is used only to generate Assembly code from the ACG-coded files." Results table: all application tasks WCET −10.6%, size −13.8%; "the average WCET improvement per task was 10.6%"; "the traditional compiler was configured not to use any optimization to ensure traceability". The paper frames the motivation: with a COTS compiler treated as a black box, "the safest solution … is to forbid compiler optimizations"; CompCert's proof makes optimised code feasible.
- compcert.org news (March 2026): "Qualification: the CompCert compiler was successfully qualified for the Multi-Function Computer New Generation (MFC_NG) of ATR 42/72 aircraft. For the first time, certification credits for compliance with DO-178C, DO-333, and DO-330 could be claimed for critical avionics software from compiler usage. This qualification was a huge effort, developed by AbsInt with guidance from Airbus."
- AbsInt press release (2026-03-20): "CompCert was successfully qualified for the Multi-Function Computer New Generation (MFC_NG) of ATR 42 and ATR 72 aircraft"; "certification credits for compliance with DO-178C, DO-333, and DO-330 have been successfully claimed for critical avionics software from compiler usage"; claiming credits "allows applicants to eliminate, reduce, or automate specific objectives defined by DO-178C"; the "Qualification Support Kit" assists qualification "at the highest assurance levels under DO-178C".

**Other names.** No source fetched mentions Framatome, or any other specific industrial user. AbsInt says "customers from 40+ countries" across "aerospace, automotive, healthcare, and energy" (company boilerplate, not specific to CompCert). See §6.

### 3.8 The CompCert family and derivatives

**VST / Verifiable C.** The Verified Software Toolchain project (Princeton; Appel, Beringer, Cao, Stewart and others) defines "Verifiable C, a program logic for the C programming language. Verifiable C is proved sound with respect to the operational semantics of CompCert C; in turn, the CompCert verified optimizing C compiler is proved correct with respect to the assembly-language semantics of the PowerPC, ARM, and x86 processors" (vst.cs.princeton.edu). The page lists "Compositional CompCert" (Stewart, Beringer, Cuellar, Appel, POPL 2015) and applications such as verified OpenSSL HMAC, mbedTLS HMAC-DRBG and SHA-256. CompCert ships `clightgen`, which translates C to a Coq AST — Clight, or CompCert C syntax with `-csyntax` (3.10 changelog), with `-canonical-idents` and `-short-idents` options (3.8 changelog) and `-normalize` (3.1 changelog); the tool is part of the CompCert distribution rather than of the verified core. **[inference]** `clightgen` is the usual bridge from C to the CompCert semantics in VST developments; the VST project page fetched does not name it.

**CompCertS** (Besson, Blazy, Wilke, JAR 63:369–392, 2019; "CompCertS: A Memory-Aware Verified C Compiler Using a Pointer as Integer Semantics"). Abstract: "essentially the CompCert compiler, albeit with a stronger formal guarantee: it gives a semantics to more programs and ensures that the memory consumption is preserved by the compiler. CompCertS is based on an enhanced memory model where, unlike CompCert but like Gcc, the binary representation of pointers can be manipulated much like integers and where, unlike CompCert, allocation may fail if no memory is available. The whole proof of CompCertS is a significant proof-effort and we highlight the crux of the novel proofs of 12 passes of the back-end and a challenging proof of an essential optimising pass of the front-end." Monniaux & Boulmé note that this removes CompCert's "infinite memory" assumption "at the price of a large extension of CompCert".

**CompCertM** (Song, Cho, Kim, Kim, Kang, Hur, "CompCertM: CompCert with C-Assembly Linking and Lightweight Modular Verification", Proc. ACM Program. Lang. 4(POPL), 2020, DOI 10.1145/3371091). Listed as reference [49] in Monniaux & Boulmé 2022, in the context of "more ambitious formalizations of the linking process". The ACM DL page was blocked by an anti-bot wall, so only the title and citation were verified (§6).

**CompCertTSO** (Ševčík, Vafeiadis, Zappa Nardelli, Jagannathan, Sewell, "CompCertTSO: A verified compiler for relaxed-memory concurrency", J. ACM 60(3), 2013). Cited in the CompCertS reference list; a search-result snippet describes it as "the semantic design and verified compilation of a C-like programming language for concurrent shared-memory computation on x86" (TSO). It is a research compiler, not part of mainline CompCert.

**Other CompCert-derived work cited by Monniaux & Boulmé 2022.**

- **CompCert-KVX** (`gricad-gitlab.univ-grenoble-alpes.fr/certicompil/compcert-kvx`): "adding various optimizations and a backend for the Kalray KVX VLIW core"; instruction scheduling, hash-consing, the "may-return" monad for untrusted oracles.
- **CompCert-SSA** (`gitlab.inria.fr/compcertssa/compcertssa`): "adding optimizations based on single static assignment (SSA) form".
- **CompCertELF** (Wang, Xu, Wilke, Shao, OOPSLA 2020): "Verified Separate Compilation of C Programs into ELF Object Files"; extends CompCert "with a verified assembler for the x86 target" and a verified linker for a subset of ELF on x86-32 (§5.4, ref. [56]).
- **Velus** (Bourke et al., PLDI 2017, "A formally verified compiler for Lustre"): a verified compiler for a subset of Lustre that targets CompCert's Clight (Monniaux & Boulmé 2022 §4, ref. [9]).
- **Œuf** (Mullen et al., CPP 2018): "extracts Gallina to Cminor, one of the early intermediate languages of CompCert, then produces code using CompCert" (§2.2, ref. [40]).
- **CertiCoq** (Paraskevopoulou, Li, Appel, ICFP 2021): extracts to Clight, "which may be compiled with any C compiler" (§2.2, ref. [43]).
- **Verified Polyhedron Library**: uses the may-return monad technique (§3.3, ref. [8]).
- **Compositional CompCert** (VST page, POPL 2015); **Verified peephole optimizations for CompCert** (Mullen et al., PLDI 2016, ref. [41]); **Verified compilation of C programs with a nominal memory model** (Wang, Zhang, Shao, Koenig, POPL 2022 — seen as a search result, not fetched).

**Crypto and other verified tools.** HACL* (Zinzindohoué, Bhargavan, Protzenko, Beurdouche, 2017; eprint.iacr.org/2017/536) is a verified C cryptographic library written in F* and compiled to C: "The translation from F* to C preserves these properties and the generated C code can itself be compiled via the CompCert verified C compiler or mainstream compilers like GCC or CLANG." The abstract's performance numbers are for GCC. I did not verify equivalent CompCert-compilation claims for Fiat-Crypto or EverCrypt from a fetched source (§6).

**`clightgen`, the reference interpreter, Valex.** `clightgen` (see above) and the reference C interpreter (`ccomp -interp`) are part of the public distribution. Valex is an AbsInt tool for a posteriori validation of assembling and linking (PowerPC in 2018).

**Mechanised C semantics compared.** CompCert's C semantics is one of several mechanised or executable C semantics; the sources fetched name:

- **CompCert C** (Coq): big-step deterministic semantics for Clight (with a strategy-based treatment of evaluation order for CompCert C), block-and-offset memory model, undefined behaviour as "going wrong"; "makes precise a number of behaviors left unspecified or undefined in the ISO C standard" (CACM 2009); one-past-the-end pointers aligned with ISO C in 1.13.
- **CH2O** (Krebbers): "aims at formalizing the ISO C11 standard in Coq. This development is unrelated to the formalization inside CompCert" (Monniaux & Boulmé 2022 §4, footnote 21). Related work cited: Krebbers, "A Formal C Memory Model for Separation Logic" (JAR 2016); "Formal C semantics: CompCert and the C standard" (Krebbers, Leroy, Wiedijk, ITP 2014), a comparison of CompCert's semantics with the standard (Monniaux & Boulmé ref. [28]).
- **Cerberus** (Cambridge: Sewell, Memarian et al.): "semantic models for a substantial fragment of C"; follows ISO C11 where clear, clarifies de facto standards (pointers, provenance, uninitialised values); "precisely defines the range of allowed behaviour, not just that of some specific implementation"; executable; front-end written from scratch from the C11 grammar; an elaboration into a "Core" language linked to memory object models; a BMC tool; versions supporting an operational C/C++11 concurrency model (cl.cam.ac.uk/~pes20/cerberus). Papers listed on the project page include "Into the depths of C: elaborating the de facto standards" (PLDI 2016, Distinguished Paper), "Exploring C Semantics and Pointer Provenance" (POPL 2019, also ISO/IEC JTC1/SC22/WG14 N2311), "Cerberus-BMC" (CAV 2019), and work building on it (CN, VIP, RefinedC). The CompCertS reference list also cites the 2023 journal article "The Cerberus C semantics".
- **K's C**: Ellison & Roşu, "An executable formal semantics of C with applications" (POPL 2012) and Hathhorn, Ellison, Roşu, "Defining the undefinedness of C" (PLDI 2015), cited in the CompCertS reference list.
- **Norrish**, "C formalised in HOL" (PhD thesis, Cambridge, 1998), cited in the CompCertS reference list.
- **CompCertS** itself: pointer-as-integer memory model, allocation may fail, memory consumption preserved.

The comparison that matters for CompCert's trust base: its C semantics is *not* the ISO standard; Monniaux & Boulmé document divergences and note that "CompCert semantics has also evolved to get closer to the standard" (citing Krebbers, Leroy & Wiedijk 2014). Gernot Heiser (seL4) is quoted by Monniaux & Boulmé as preferring translation validation of gcc output over CompCert because "It uses a different logic to our Isabelle proofs, and we cannot be certain that its assumptions on C semantics are the same as of our Isabelle proofs" (§4).

**WebAssembly and other source languages.** No CompCert WebAssembly back end or Wasm-specific work was found in the sources fetched; the five `Asm` targets are the native architectures listed above. The way other source languages go through CompCert is by targeting one of its intermediate representations: Velus targets Clight (Lustre), CertiCoq extracts to Clight, Œuf extracts to Cminor (§2.2, §4 of Monniaux & Boulmé 2022). Monniaux & Boulmé also mention that "another option, for C code produced from a higher-level language by code generators, is to replace CompCert's frontend by a verified code generator for that language, directly targeting one of CompCert's intermediate representations (e.g. Clight)".

### 3.9 Limits and open problems

**No C++.** The documented input language is CompCert C (ISO C99/C11 subset); no C++ front end exists in CompCert. The sources fetched give no statement by the project explaining why; see §6. **[inference]** The engineering reason visible from the structure of the work is that the whole method rests on a complete formal semantics of the source language (CompCert C's `Csem`/`Cstrategy`, the memory model, the "going wrong" notion) — the theorem is stated *relative to that semantics* — and the CACM 2009 paper stresses that choosing "a large subset of the C language" was forced by the need for a realistic yet formally tractable language.

**No concurrency in the mainline compiler.** "CompCert has no notion of concurrency" (Monniaux & Boulmé 2022 §5.2). Concurrency appears only in research derivatives: CompCertTSO (relaxed-memory concurrency), CompCertM.

**No aggressive loop optimisations; no scheduling; no SIMD.** "Loop optimizations are not performed yet" (manual ch. 1); "By lack of aggressive loop optimizations, performance is lower on codes involving lots of matrix computations." ERTS2 2018: "Loop optimizations and instruction scheduling optimizations are not implemented yet." Instruction scheduling written by Tristan & Leroy "were not integrated into CompCert releases" (Monniaux & Boulmé 2022 §5.3). The 2026 InfraAI blog adds, as observed gaps: CSE forgets facts at loop heads (missing LICM and loop rotation), over-conservative stack aliasing in dead-store elimination, redundant zero-extension and false register dependencies in the x86-64 back end; and notes semantic restrictions of CompCert's model (signed overflow wraps, no type-based alias analysis, no FMA contraction, no vector instructions) — though its measurements suggest these restrictions explain only a small part of the gap to `gcc -O2`.

**Unverified parts and the cost of closing them.** Section 3.5 lists the TCB. The manual says "complete, end-to-end formal verification has not been achieved yet" and that "future evolutions of CompCert will move more of phase 2 (unverified simplifications) into the verified phase 3". Monniaux & Boulmé's conclusion recommends "a validation mechanism of its assembly and ABI specification with respect to the actual execution platform" (mentioning SAIL's ARMv8 semantics), moving case distinctions (register aliasing, sizes, alignments) out of untrusted expansion into trusted pseudo-instructions, and systematic unit testing of macro-instructions; they also note that the effort spent in academia on eliminating axioms and the extractor "may not reflect the most pressing needs", since no bugs were found there.

**Cost of adding or changing a pass.** The proof is per pass and compositional, but each pass carries its own simulation proof; the CACM 2009 paper notes that "many of the non-optimizing translations performed, while often considered obvious in the compiler literature, are surprisingly tricky to formally prove correct." Adding a validated pass is cheaper (the register allocator; the translation-validation approach of CACM §2.2), and CompCert-KVX/CompCert-SSA show both styles. The 2026 InfraAI blog describes the direct-verification style as tightly coupled ("a change to a single analysis rule can invalidate proof chains across hundreds of lines of Rocq"). The whole development has taken "6 person-years" by 2018 (ERTS2 2018).

**The source-language subset is itself a limit.** VLAs, `setjmp`/`longjmp`, `long double` precision, `_Complex`, unstructured `switch` (unless the unverified rewrite is enabled), and non-ISO extensions are outside or only partly inside. C11 `_Generic`, `_Static_assert`, `_Alignas`/`_Alignof` and anonymous members are inside (manual ch. 1). Bit-fields only entered the verified part in 3.10.

**ABI and interoperation.** The theorem is about whole programs "[compiled] as a whole by CompCert C"; linking with objects from other compilers is outside the proof, and ABI compatibility is not formalised (Monniaux & Boulmé 2022 §6.2; compcert-C.html). The `malloc` infinite-memory assumption is another limit (removed in CompCertS).

**Performance.** See §3.6: a modest but real gap to GCC `-O2`, driven mainly by missing optimisations rather than by the semantic model (per the 2026 blog's experiments).

---

## 4. Gaps and observations

**Gaps in the documentation and evidence.**

- **Pass counts differ across the project's own documents**: 15 (manual ch. 1, v3.18), 16 (compcert-C.html), 20 (ERTS2 2018), 14 (CACM 2009), and 21 `mkpass` entries in `Compiler.v` v3.18. The code is the authority; the prose lags.
- **No public bug-count statistics.** The evidence that the verified core has no known wrong-code bugs rests on Csmith (2011) plus the absence of reports in the issue tracker and the Monniaux & Boulmé bug survey (2022); there is no continuously updated public dashboard. Issue #631 (Dec 2026) shows that specification gaps in the *unverified* instruction models are still being found in 2026.
- **The proof-size and effort numbers are from 2018** (100,000 lines, 6 person-years); the 3.18 development is larger and no current line count was found in the sources.
- **No source fetched quantifies build or `coqchk` checking time** for 3.18.

**Observations on what the CompCert approach would mean for JavaScript-to-C++/C# converters** (all **[inference]**, drawing on the facts above):

1. **The theorem is relative to a formal semantics of both languages.** CompCert's guarantee is a statement about `Csem.semantics p` and `Asm.semantics (transf p)`: the entire edifice (big-step semantics with nondeterministic evaluation order resolved by a strategy semantics, block-and-offset memory model, "going wrong" behaviours, trace semantics) had to be built first. For JavaScript, the corresponding prerequisite would be a mechanised semantics of ECMAScript rich enough to cover the converter's input; the wiki's JavaScript research records no such standard machine-checked semantics. Without it, a "verified JS→C++ converter" can only be verified against a *hand-written* subset semantics, which is exactly the subsetting strategy of CompCert C itself (no VLAs, no `setjmp`, `long double` = `double`) — except that CompCert subsets C for the proof, while the JS→C converters in the wiki subset JavaScript to make conversion feasible at all.
2. **The boundary is the same boundary a JS converter would face.** CompCert verifies from a C AST to an assembly AST. Everything before (preprocessor, pre-parser, elaboration) and after (pseudo-instruction expansion, printer, assembler, linker, ABI, runtime library) is the TCB, and the empirical record (Csmith 2011; Monniaux & Boulmé 2022; TAP 2023) is that bugs live *there*, not in the verified middle. A JS→C++ or JS→C# converter that emits C++/C# and links a runtime (garbage collector, string/Unicode library, dynamic-object runtime, exceptions) would have a comparable or larger TCB: its parser, its type/code-generation pass, the semantics of the emitted subset of C++/C#, the target compiler (GCC/Clang/MSVC/Roslyn), and the runtime.
3. **Composition and interoperation are not covered.** CompCert's theorem covers whole programs compiled by CompCert and says nothing about calls to or from code compiled by other compilers; its own manual says CompCert merely "attempts to generate object code that respects the Application Binary Interface". A converter emitting C++/C# that is then compiled by a general-purpose compiler, and linked with a runtime library, would have exactly that unproved interface at its centre. CompCertM, CompCertELF and Valex are the research and tooling responses to this gap.
4. **Validation is the cheaper middle ground.** The register allocator (untrusted oracle + verified checker since 2.0), the Valex a posteriori validator for assembly/linking, and the translation-validation pattern described in CACM §2.2 show a spectrum: prove the algorithm, or let an untrusted algorithm produce a result and prove a checker. For a JS→C++ converter, a validated translation (checking each emitted program against a specification, or a verified checker on the generated code) is much less effort than proving the converter, though the checker must still be proved and the semantics still fixed.
5. **"Improvement" semantics is a poor fit for JavaScript.** CompCert may replace undefined behaviour with any behaviour ("improve"), and allows choosing an evaluation order. ECMAScript is far more total than C (much less undefined behaviour; specified evaluation order), so the analogous theorem for JavaScript would be closer to exact trace refinement (plus termination and host-call ordering), which is a *stronger* requirement per program and correspondingly harder to prove.
6. **Concurrency, dynamic allocation, GC, and dynamic code are outside the mainline model.** CompCert has no concurrency and an infinite `malloc` model; CompCertTSO/CompCertM and CompCertS are research answers. JavaScript depends on all of these: a GC'd heap, closures, exceptions, asynchronous tasks, `eval`. Nothing in mainline CompCert's proof architecture covers a garbage-collected heap or a dynamic language runtime.
7. **The cost is in the semantics and the trusted ends, not the passes.** CompCert's record suggests that the largest reusable lesson for language-conversion work is architectural: define small intermediate languages with formal semantics, prove per-pass simulations, compose them, and keep untrusted heuristics behind validated checkers — while budgeting for an unverified perimeter that must be tested. But the scale (100,000 lines of Coq, six person-years by 2018) also shows why no JavaScript-to-C/C++ converter in the wiki attempts formal verification today.
8. **No C++ front end exists to serve as a model.** CompCert's existence as a *verified C compiler* does not provide a verified C++ semantics; a JS→C++ converter whose target is C++ would sit on a language with no comparable mechanised semantics in the CompCert lineage, leaving the target end of any end-to-end argument unverified. The C++ and C# specifications research in this wiki would be the starting point for that analysis.

---

## 5. Sources

All URLs below were fetched on 2026-12-20 unless noted. Each is followed by what it supports.

### 5.1 Primary CompCert sources

- https://compcert.org/ — project home page: description ("almost all of the C language (ISO C 2011)", ARM, PowerPC, RISC-V, x86), news items 2008–2026 (releases 1.2 through 3.18, awards, Airbus/ATR qualification news), history.
- https://compcert.org/compcert-C.html — "The CompCert C compiler": three-part architecture (16 passes / 10 intermediate languages), supported C subset and extensions, performance numbers vs GCC 4, scope statement (whole programs only).
- https://compcert.org/download.html — latest release 3.18 (August 2026), build requirements (Rocq/Coq 9.2–8.15, OCaml ≥ 4.05, Menhir ≥ 20200624), licence statement.
- https://compcert.org/man/index.html — manual index, version 3.18, Xavier Leroy, Collège de France and Inria, 30 August 2026; chapter list.
- https://compcert.org/man/manual001.html — manual ch. 1 "CompCert C: a trustworthy compiler": semantic-preservation theorem statement, observable behaviours, 90% verified figure, three parts, optimisations, targets/ABI table, C dialect, performance figures, Valex mention.
- https://github.com/AbsInt/CompCert — repository README: "not free software", commercial version via AbsInt, copyright INRIA and AbsInt, project description.
- https://raw.githubusercontent.com/AbsInt/CompCert/v3.18/driver/Compiler.v — the pass list `CompCert's_passes` (21 `mkpass` entries), `match_prog`, `transf_c_program_match`, `cstrategy_semantic_preservation`, `c_semantic_preservation`, `transf_c_program_correct`, `separate_transf_c_program_correct`, comments on forward/backward simulations and `TransfLink`.
- https://raw.githubusercontent.com/AbsInt/CompCert/v3.18/driver/Driver.ml — the `ccomp` driver: `-O`/`-O0`/`-Os`/`-Obranchless` and `-f*` optimisation flags, `-fpic`/`-fpie`, tracing options, interpreter mode (`-interp`, `-trace`, `-random`, `-all`, `-main`), `sdump`.
- https://raw.githubusercontent.com/AbsInt/CompCert/v3.18/Changelog.md — release notes from 3.18 back to 3.0 (two fetches covering the file's first ~40,000 characters; releases 2.x were not read in the changelog but appear in compcert.org news).
- https://github.com/AbsInt/CompCert/issues?q=va_list — issue search results (7 issues mentioning `va_list`).
- https://github.com/AbsInt/CompCert/issues?q=miscompilation — issue search results (#631, #605, #604, #474, #473, #472, #412, #312).
- https://github.com/AbsInt/CompCert/issues/631 — "Incorrect modeling of some PowerPC instructions" (opened 2026-12-16 by monniaux; `set_cr6` clobbers `CR1_2` not in semantics; "does not cause any miscompilation").
- https://github.com/AbsInt/CompCert/issues/312 — "A possible case of miscompilation in CompCert 3.5" (2019; mbed-crypto on x86-64 with `-fbitfields -fstruct-passing -finline-asm`).

### 5.2 Papers

- https://xavierleroy.org/publi/compcert-CACM.pdf — Leroy, "Formal verification of a realistic compiler", CACM 52(7), 2009 (first ~20,000 characters fetched): definitions of semantic preservation (1)–(6), verified/validated/certifying compilers, composition of passes, Clight source language, 14 passes / 8 intermediate languages, big-step Clight semantics.
- https://arxiv.org/abs/2201.10280 — Monniaux & Boulmé, "The Trusted Computing Base of the CompCert Verified Compiler", ESOP 2022 (LNCS pp. 204–233; DOI 10.1007/978-3-030-99336-8_8); abstract and metadata.
- https://arxiv.org/html/2201.10280v2 — full text of the same paper (v2, erratum): Coq kernel/extraction/axioms/oracles, front-end and semantics issues, assembly back-end issues (printers, pseudo-instructions, clobbered registers), ABI and runtime system, conclusion listing the bugs found and where.
- https://hal.inria.fr/hal-01643290 (redirects to https://inria.hal.science/hal-01643290) and https://inria.hal.science/hal-01643290v1/document — Kästner, Barrho, Wünsche, Schlickling, Schommer, Schmidt, Ferdinand, Leroy, Blazy, "CompCert: Practical Experience on Integrating and Qualifying a Formally Verified Optimizing Compiler", ERTS2 2018: MTU nuclear application, Valex, qualification strategy, WCET/stack results, "100,000 lines of Coq and 6 person-years", "20 compilation passes … 11 intermediate languages", "since 2015 commercially available".
- https://hal.inria.fr/hal-00653367 (redirects to https://inria.hal.science/hal-00653367) and https://inria.hal.science/hal-00653367v1/document — Bedin França, Blazy, Favre-Felix, Leroy, Pantel, Souyris, "Formally verified optimizing compilation in ACG-based flight control software", ERTS2 2012: Airbus DO-178B Level A evaluation, SCADE/ACG, CompCert 1.9, annotation mechanism, WCET/code-size table.
- https://www.cs.utah.edu/~regehr/papers/pldi11-preprint.pdf (redirected to https://users.cs.utah.edu/~regehr/papers/pldi11-preprint.pdf) — Yang, Chen, Eide, Regehr, "Finding and Understanding Bugs in C Compilers", PLDI 2011: Csmith design, 325+ bugs (79 GCC, 202 LLVM), the CompCert section and results.
- https://hal.science/hal-04096390 and https://hal.science/hal-04096390v1/document — Monniaux, Gourdin, Boulmé, Lebeltel, "Testing a Formally Verified Compiler", TAP 2023: testing framework (Csmith, YarpGen, CCG, GCC torture tests), six failure classes, C-semantics mismatches (malloc, bit-fields), TCB unit-testing gap.
- https://link.springer.com/article/10.1007/s10817-018-9496-y — Besson, Blazy, Wilke, "CompCertS: A Memory-Aware Verified C Compiler Using a Pointer as Integer Semantics", J. Autom. Reasoning 63:369–392 (2019): abstract; reference list (includes CompCertTSO, K's C, Norrish, Krebbers, Memarian et al.).
- https://eprint.iacr.org/2017/536 — Zinzindohoué, Bhargavan, Protzenko, Beurdouche, "HACL*: A Verified Modern Cryptographic Library" (2017): abstract stating that the generated C can be compiled with CompCert.

### 5.3 Project and tool pages

- https://vst.cs.princeton.edu/ — Verified Software Toolchain: "Verifiable C is proved sound with respect to the operational semantics of CompCert C; in turn, the CompCert verified optimizing C compiler is proved correct with respect to the assembly-language semantics…"; list of publications incl. "Compositional CompCert" (POPL 2015).
- https://www.cl.cam.ac.uk/~pes20/cerberus/ — Cerberus project page: aims, features, publications (PLDI 2016, POPL 2019, CAV 2019, POPL 2022, POPL 2023).
- https://www.absint.com/releases/260320.htm — AbsInt press release, 2026-03-20: CompCert qualified for MFC_NG of ATR 42/72; DO-178C, DO-333, DO-330 credits; Qualification Support Kit; previously qualified under IEC 60880 and IEC 61508; target list incl. TriCore.
- https://ut-infraai.github.io/2026/11/13/trying-to-make-compcert-as-fast-as-gcc-o2/ — InfraAI & LDOS blog, 2026-11-13: third-party performance analysis (CompCert benchmarks ~28% slower than `gcc -O2`, PolyBench ~55%; semantic restrictions vs missing optimisations; direct verification vs translation validation).
- https://www.cantina.security/ and https://www.cantina.security/blog — Cantina Security site and blog index (page 1); neither shows the CompCert article (see §6).
- https://dl.acm.org/doi/10.1145/3371091 — **blocked** (anti-bot wall); intended for CompCertM (title and citation taken from Monniaux & Boulmé 2022 ref. [49]).
- https://compcert.org/faq.html — **404 not found** (no FAQ page at this URL).
- https://www.cantina.security/blog/three-bugs-at-the-edges-of-a-proven-correct-compiler — **404 not found** (URL guessed from the search-result title; the article was not retrieved).

### 5.4 Search queries used for discovery (result snippets only; no page fetched for these unless listed above)

- `CompCert formally verified C compiler Leroy INRIA history release 2026` — located compcert.org, GitHub, and older pages.
- `CompCert "va_list" x86-64 bug found 2020 variadic unverified front-end issue` and `CompCert x86-64 va_list bug miscompilation 2020 found AbsInt CompCert bug report` — no result describing such a bug.
- `"The Trusted Computing Base of the CompCert Verified Compiler" Monniaux arXiv` — located arXiv:2201.10280 and the TAP 2023 paper; snippets included the "two bugs were found in the front-end elaboration rules" line.
- `"Testing a Formally Verified Compiler" 2023 CompCert fuzzing bugs` — located hal-04096390.
- `CompCertS memory-aware verified C compiler pointer as integer CompCertM C-assembly linking CompCertTSO relaxed memory concurrency` — snippets for CompCertS and CompCertTSO (the latter: "semantic design and verified compilation of a C-like programming language for concurrent shared-memory computation on x86").
- `HACL* EverCrypt Fiat-Crypto CompCert verified compilation generated C compiled with CompCert` — snippets only (HACL*/Fiat-Crypto "compile it to portable C code"; a Low* paper snippet "CompCert formally proves the preservation of functional correctness guarantees from C down to assembly code").
- `Xavier Leroy CompCert "why not C++" C++ formal semantics not verified` — no relevant result.
- `cantina.security blog CompCert "proven-correct compiler" bugs Apex jump table` — snippet: "Three Bugs at the Edges of a Proven-Correct Compiler" (2026-08-18): "Apex returned to CompCert and found a bug in code added after its famous fuzzing campaign. A 32-bit choice became a 64-bit jump-table index."
- `CompCert verified compiler WebAssembly backend target OR "CompCert" source language other than C Clight Velus Lustre` — no WebAssembly CompCert back end found; surfaced the "CompCert: a journey through the landscape of mechanized semantics for verified compilation" (CPP 2023 talk) and a December 2026 arXiv item "Performance and Verification in a Certified C Compiler…" (not fetched).
- `"CompCert" C++ not supported "subset of C" why no C++ front-end Leroy interview` — no project statement on C++ found.

---

## 6. Unverified / could not confirm

1. **The "x86-64 `va_list` front-end bug found by fuzzing around 2020".** Not found. The 3.7 (2020-03-31) and 3.8 (2020-11-16) changelogs do not mention `va_list`; the GitHub issue search for `va_list` returns seven issues (#15, #63, #126, #131, #265, #473, #474), of which #265 is "NULL should be defined to be ((void*)0) and not 0" / NULL as a variadic argument on 64-bit platforms (fixed in 3.5, 2019) and #473/#474 are "possible (other) miscompilation of variable argument access on arm(hf)" by D. Monniaux, closed 2023-01-23. Related, verified facts are in §3.5 (3.13 tail-call/`va_list` fix; 3.9 PowerPC variadic parameter position fix). The 2020 x86-64 claim should be treated as unconfirmed.
2. **Framatome as a CompCert user.** No fetched source mentions Framatome. The documented nuclear-domain use is MTU Friedrichshafen (ERTS2 2018); AbsInt's boilerplate mentions energy-sector customers generally.
3. **Why CompCert has no C++ front end.** No project statement was found (compcert.org has no FAQ at `/faq.html`; searches returned nothing authoritative). Only the documented fact that the input language is CompCert C.
4. **CompCert and WebAssembly.** No CompCert WebAssembly back end or Wasm-targeted CompCert work was found. (Mainline targets are the five native architectures.)
5. **Fiat-Crypto and EverCrypt specifically using CompCert.** Only HACL*'s abstract was verified ("can itself be compiled via the CompCert verified C compiler"). Search snippets mention HACL* and Fiat-Crypto compiling to portable C and a Low* paper's statement that CompCert proves preservation from C to assembly, but no page stating a Fiat-Crypto/EverCrypt/CompCert end-to-end claim was fetched.
6. **CompCertM's contents.** The ACM DL page (DOI 10.1145/3371091) was blocked by an anti-bot wall; only the title, authors, venue and its listing in Monniaux & Boulmé 2022 ("CompCert with C-Assembly Linking and Lightweight Modular Verification") were confirmed.
7. **"Three Bugs at the Edges of a Proven-Correct Compiler" (Cantina Security, 2026-08-18).** Seen only as a search-result snippet; the guessed URL returned 404 and the blog index page 1 did not list it. The snippet describes a bug in code added after "its famous fuzzing campaign" where "a 32-bit choice became a 64-bit jump-table index", which matches the 3.18 changelog entry for x86-64 `Pjmptbl` zero-extension (#595) — but the article's own claims are not verified here.
8. **The exact date of release 3.18.** "August 2026" (compcert.org news, download page); the manual title page says 30 August 2026. The tag date on GitHub was not fetched.
9. **Line count of the Coq development in 2026, and build/check time.** The only size figure obtained is "100,000 lines of Coq and 6 person-years" from ERTS2 2018. The CACM 2009 paper's own line-count figure lies beyond the portion fetched (the PDF fetch was truncated at ~20,000 characters). No build-time or `coqchk`-time figure was found.
10. **The conclusion of `separate_transf_c_program_correct`.** The fetched text of `Compiler.v` was truncated immediately after `exists asm_program, link_list asm_units = Some asm_program /\`; the backward-simulation conclusion is taken from the comment above the theorem (`Compiler.v`) and the shape of the proof pattern — marked here as [inference] for the exact second conjunct.
11. **Per-language semantics style for Csharpminor, Cminor, CminorSel, RTL, LTL, Linear, Mach.** Only Clight (big-step, CACM 2009), CompCert C (`Csem`/`Cstrategy`) and Asm (small-step, Monniaux & Boulmé 2022 §5.2) were confirmed; the middle languages were not inspected file by file (the `Smallstep` framework is imported by `Compiler.v`).
12. **CompCert's own C++ statement / lack of C++ support rationale** — see item 3.
13. **EMI ("Equivalence Modulo Inputs") testing of CompCert** — not researched; the brief mentioned Csmith/EMI but only the Csmith PLDI 2011 paper was fetched.
14. **The December 2026 arXiv item "Performance and Verification in a Certified C Compiler…"** — seen only as a search snippet ("8 days ago"), not fetched.
15. **Details of the CompCert reference interpreter's limitations** (manual ch. 4) — the chapter was not fetched; only its existence, options (`Driver.ml`) and use in TAP 2023 testing examples were verified.
16. **Searches that failed or were rate-limited:** several `search_web` calls returned "all_failed"/"rate_limited" from google_serp (retried later); the dl.acm.org fetch was blocked by an anti-bot wall; `compcert.org/faq.html` and the guessed Cantina article URL returned 404.