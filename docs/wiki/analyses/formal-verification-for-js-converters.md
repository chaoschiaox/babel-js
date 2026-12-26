---
title: Formal verification for a JavaScript-to-C++/C# converter
type: analysis
summary: What it would take to give a JavaScript-to-C++ or C# converter a formal guarantee — three missing prerequisites, the six conversion routes ranked by the assurance each could reach, and the nine hard items mapped to existing verified technique; no route has a verified precedent and every converter in the wiki is tested only.
tags: [converters, cpp, csharp, aot, transpiler, conformance]
sources: [raw/formal-verification/source-to-source-verification.md, raw/formal-verification/compcert.md, raw/formal-verification/javascript-formal-semantics.md, raw/formal-verification/wasm-and-machine-code.md, raw/formal-verification/translation-validation.md, raw/formal-verification/verified-compilers.md, raw/formal-verification/latest-verified-compilers-2026.md, raw/formal-verification/llm-assisted-translation-and-verification.md, raw/formal-verification/cpp-csharp-java-formal-semantics.md, raw/formal-verification/javascript-engines-and-jit-verification.md, raw/formal-verification/verified-runtimes-and-gc.md, raw/formal-verification/verified-source-to-source-latest.md, raw/formal-verification/compcert-family-deep-dive.md, raw/formal-verification/translation-validation-deep.md, raw/formal-verification/rattle-deep-investigation.md, raw/formal-verification/rattle-key-learnings.md, raw/formal-verification/rattle-babel-js-common-research.md, raw/converters/js-to-c-cpp.md, raw/converters/js-to-csharp.md, raw/lifetime-management/javascript-lifetime-management.md, raw/lifetime-management/verified-memory-management.md]
updated: 2026-12-26
---

# Formal verification for a JavaScript-to-C++/C# converter

This page combines the eighteen formal-verification documents — six from the first pass, eight 2026 deep dives, and four Rattle + `babel` investigations — into one answer: what would it take to give a JavaScript-to-C++ or JavaScript-to-C# converter a formal guarantee that its output preserves the source's meaning? The formal-verification research did not set out to answer that question alone; each document draws its own conclusions for converters, and they agree. Where a statement is a researcher's reasoning rather than a source's finding, it is marked `[inference]`, as it is in the raw documents. For this repository's concrete implementation of that layered path (`Typed JS → Structured JS-MIR → C++20 / C# 13`), see [`docs/verification-plan/`](../../verification-plan/README.md). Status is as of 2026-12-20.

## The short answer

- **No JavaScript converter has any formal guarantee.** No JavaScript-to-C++/C# converter — and no JavaScript-to-other-language converter in the wiki's corpus — claims formal verification, mechanised semantics, translation validation, SMT-based equivalence checking or proof-carrying output. Every converter surveyed is **tested** only: test262 figures (project claims), own test suites, differential testing against Node, V8 or QuickJS, or fuzzing. The same holds for Babel, SWC, TypeScript's emitter, Emscripten and Cheerp.
- **No verified compiler takes JavaScript as source or C++ or C# as target.** The verified source languages are small and precisely delimited: an SML subset (CakeML), Gallina (CertiRocq), a Dafny subset, Cogent, bedrock2, Low*, and assembly (Jasmin, Vale).
- **Three prerequisites are missing** for a CompCert-style proof, and the documents are explicit that the gap is semantics, not proof technique: a mechanised semantics of the accepted JavaScript subset, a mechanised semantics of the emitted C++ or C# fragment, and the machine-checked proof between them.
- **The credible path is layered** `[inference]`: a typed subset with a small formally defined core, verified passes over a core intermediate language, translation validation for the unverified generation step, reusable verified runtime pieces such as a garbage collector, and honest refusal of `eval`. Even the smallest component is paper-scale work.
- **The 2026 deep dives change the detail, not the verdict.** They add the first Lean-verified JavaScript-subset engine, with a speculating JIT proved memory-safe down to machine code (SafeJIT); a verified multi-generation collector (CertiGC); a per-translation Rocq refinement proof for C-to-Rust (R2C2); a verified Dafny-subset-to-CakeML compiler (CPP 2026); and verified lexer and parser building blocks. They again find no verified or validated JavaScript parser, no mechanised C++ or C# semantics, no full-language mechanised ECMAScript, and no verified translator between two full real languages.

## What the 2026 deep dives add

Eight documents extend the first pass to 2024–2026 work: verified compilers and mechanised semantics; LLM-assisted translation and proof writing; C++, C#, Java and the JVM/CLR semantics; JavaScript engines and JITs; runtimes and garbage collection; source-to-source translation; the CompCert family; and translation validation. Their headline items:

- **SafeJIT (2026)** — a Lean 4 proof, down to machine code, that a speculating baseline JIT engine for a small JavaScript subset is memory-safe (`NotStuck`: "never gets stuck, on any input", in a model of a Linux user process on Sail ISA models). It is the closest thing to a verified JavaScript runtime found and is not ECMAScript correctness: no closures, exceptions, `eval`, regular expressions, typed arrays or concurrency, and no optimising tier. Size: about 502,000 lines of Lean for 6,808 lines of C (about 74:1; 63:1 excluding generated code), built in about four weeks by one researcher directing AI agents. Its trusted base excludes the C compiler, assembler, linker, libc and floating point, but keeps the Sail RISC-V and x86-64 models, a hand-written process model and 12-syscall contract, the ELF loader, Lean's kernel and the compiled LRAT checker of `bv_decide`.
- **CertiGC (2026)** — a Rocq/VST-verified multi-generation copying collector in C with mutable references and updatable arrays, compatible with OCaml data layout, for CertiRocq: 30,211 Rocq lines for 272 lines of stripped C. It proves graph isomorphism across a collection (`garbage_collect_isomorphism`) and that the API is strong enough to verify client programs; its axioms are seven logical axioms, four `malloc` axioms and four assumed C functions (`malloc`, `test_int_or_ptr`, `Is_from`, `abort_with`).
- **Verified source-to-source translation** — R2C2 (2026) proves, per translation and in Rocq, that a C-to-Rust translation at LLVM IR level refines the C source: 486 of 519 LLM translations proved correct, 3 incorrect ones found with counterexamples, 23.3 minutes and US$2.91 per validation, and the proof-writing agents need not be trusted. A verified compiler from an imperative Dafny subset to CakeML exists (CPP 2026). Verified lexers and parsers arrived (Coqlex, ZipLex, Earley, VUPER) and verified refactoring proofs remain small-scale. Still none between two full real languages at source level; no verified JavaScript parser and no verified C++ or C# pretty-printer was found.
- **Translation validation** — Alive2 remains the unverified workhorse (its bug list records 101 LLVM bugs and 24 Z3 bugs); arm-tv, TurboTV, Optimuzz and mlir-tv extend SMT validation to AArch64, V8's TurboFan and MLIR; Trivet (Lean, 147 of 148 LLVM transformations decided) and DeCompCert (a verified AArch64 decompiler) move the final check into a proof assistant.
- **JavaScript engines and JITs** — SafeJIT is the 2026 headline; before it VeRA, Icarus, TurboTV, Optimuzz and CoreJIT were component- or model-level. V8's Turboshaft and Maglev, SpiderMonkey's Ion, JavaScriptCore and Hermes have no formal work found.
- **Runtimes and garbage collection** — no proof-assistant mechanisation of ECMAScript promises, the job queue or an event loop was found; no mechanised Wasm 3.0 GC and no mechanised Wasm threads; the closest 2026 work on async/await is an executable semantics that is fuzz-tested against real runtimes, not verified.
- **C++, C#, Java and the JVM** — no mechanised semantics of C++ or C#: proof-assistant work covers C++ fragments (the object model, C/C++11 concurrency) and Java/JVM is the richest (Jinja, Bali, K-Java); C# formal type-safety work is paper-level. Verified compilers target Java bytecode only; Crane (2026), an extraction from Rocq to C++, is unverified.
- **LLM-assisted translation** — almost every "validated" LLM code translator is tested-grade; Trivet (Lean) and R2C2 (Rocq) are the two formally checked LLM-in-the-loop validators; LLM agents wrote proofs in CertiRocq, CertiGC and CakeML; no LLM work was found on JavaScript-to-C++ or TypeScript-to-C#.
- **Trust base and the CompCert family** — CompCert 3.18 (2026-08-31) is the latest release; the 2026 Lean ports CompCert4Lean and VessaCC are agent-driven, and an audit of the port caught 1,091 statements reduced to `True`; Zero-Trust Formal Methods reports soundness defects in three proof checkers and five solvers. Verified separate compilation covers only CompCert-linked units; no C++ front end and no CompCert ABI validation exists.

## The three prerequisites

| Prerequisite | State for JavaScript | State for C++ and C# | Closest thing that exists |
|---|---|---|---|
| A mechanised semantics of the source | Full-language proofs only for ES5 (JSCert, 2014) and ES5.1 (KJS, 2015); clause-level Rocq proofs for the clause 29 memory model and the 2026 Rocq mechanisation of the §22.2 regular-expression semantics; ESMeta, an executable model extracted from the current specification, is not a proof. No new full-language mechanisation was found in 2024–2026 | No mechanised semantics: the 2026 deep dive found C++ fragments only (the object model, C/C++11 concurrency — in proof assistants) and C# at paper level (Gordon & Syme; Fruja); Java and the JVM are the richest mechanised targets (Jinja, Bali, K-Java) | [Mechanised semantics](../concepts/mechanised-semantics.md) collects the table |
| A mechanised semantics of the target | — | None found; CompCert has no C++ front end and gives no reason in the sources fetched; a 2026 Lean 4 formal-semantics proposal for a C# core is a discussion item only | CompCert C (ISO C99/C11 subset); LLVM IR (Vellvm); Wasm 2.0 plus subtyping and tail calls (WasmCert-Rocq; Wasm 3.0 GC not mechanised) |
| A proof that the translation preserves behaviour | No verified or validated JavaScript parser was found (verified lexer and parser building blocks exist — Coqlex, ZipLex, Earley, VUPER — but none for JavaScript); no verified pretty-printer with a round-trip theorem was found | No verified compiler targets either language; no verified C++ or C# pretty-printer was found; R2C2 (2026) validates C-to-Rust translations per translation over LLVM IR | [Verified program transformations](../concepts/verified-transformations.md) lists what has been proved, including R2C2 and a verified Dafny-subset-to-CakeML compiler (CPP 2026) |

The source-to-source document's first finding is the summary: every verified transformation it could confirm is either a pass inside a verified compiler over an intermediate language designed to be formalised, or a proof about individual refactorings on a small model of a language. Both are real proofs; neither is a language-to-language converter.

## The six routes, by what assurance each could reach

The routes are those of [JavaScript to C++ and C#: the conversion path](js-to-cpp-csharp-path.md). The assurance column is the source-to-source document's reasoning, marked `[inference]` there.

| Route | Assurance path available today `[inference]` | Precedent |
|---|---|---|
| 1. Source-to-source to C/C++ | The only route that literally resembles a converter. A credible design is a typed-subset input, a small formal core, verified core passes, and translation validation for emission. Output over CompCert C would let CompCert's verified back end cover everything downstream of the generated C | CompCert's back end and validated parser; Alive2-style validation; R2C2 validates C-to-Rust per translation at LLVM IR level, and a verified Dafny-subset-to-CakeML compiler exists (CPP 2026). No precedent for a C++ target or for JavaScript source |
| 2. Source-to-source to C# | No mechanised C# semantics found; no verified C#-target compiler in the survey. Testing is the only current option | None |
| 3. Full-language AOT to native (via C or LLVM) | If the compiler emits C accepted by CompCert, the trust base for everything after emission is CompCert's verified back end. The unverified part is JavaScript → C plus the runtime (garbage collector, built-ins, promises, interpreter for `eval`). For the JavaScript → C step, translation validation against a mechanised semantics of the JavaScript fragment is the natural technique — but that semantics does not exist yet | CompCert; Vellvm for an LLVM-IR target; CertiGC for a runtime collector; SafeJIT proves memory safety of a JavaScript-subset engine and its JIT down to machine code |
| 4. Bytecode in C (QuickJS `qjsc`) | Trust shifts to the QuickJS bytecode interpreter and the bytecode format; verifying that interpreter would be a CakeML-scale project | None found |
| 5. AOT to .NET IL (JROC, YantraJS, Jurassic) | Requires a formal semantics of the IL and the CLR; none found. Testing only | None; C# and CLR formalisations are paper-level (Gordon & Syme; Fruja), and a 2026 Lean 4 semantics proposal is a discussion item |
| 6. Embed an engine | No translation at all; assurance is the engine's own testing. Orthogonal to verified conversion | — |

The source-to-source document's summary of this table: when correctness must be argued rather than tested, embedding an engine avoids the translation problem; a compiler that emits C and sits on CompCert confines the unverified part to JavaScript → C and the runtime; route 1 has no verified precedent and route 2 none at all; and any claim that a converter "preserves semantics" should today be read as "passes these tests".

## The nine items a new converter must solve

The C/C++ document's §4.3 lists nine things a new JavaScript-to-C++ converter would have to solve. The source-to-source document maps each to the closest verified or validated technique and to its cost and precedent, marked `[inference]` there.

| # | Item | Existing verified or validated technique that could apply | Cost and precedent |
|---|---|---|---|
| 1 | Pick the contract: typed subset (scriptc, Perry) or full language with a runtime (Static Hermes, Porffor) | Verified compilers restrict the source to a language with a formal semantics. A typed-subset contract with a small formally defined core is the only tractable option | Paper-scale to define and mechanise the core; multi-year to cover a useful subset. No precedent for ECMAScript |
| 2 | A precise value model: IEEE-754 doubles with `-0` and `NaN`, BigInt, symbols, UTF-16 strings with lone surrogates, property keys and enumeration order, prototype chains, getters and setters | Mechanised semantics of the core values plus per-operation lowering lemmas. CompCert's IEEE-754 reasoning and CakeML's word and byte semantics are the closest precedents; none covers ECMAScript coercions or property order | High cost; no precedent for any ECMAScript-specific part |
| 3 | A garbage collector compatible with C++ ownership | Verified collectors exist and could be reused: CertiGC (2026: C, Rocq with VST over CompCert C, multi-generation, mutable references, OCaml data layout), the verified OCaml GC (2025, F*/Low*), CakeML's generational collector, and the verified allocators StarMalloc and Verified Sequential Malloc/Free | A verified collector is a multi-author effort (CertiGC: 30,211 Rocq lines for 272 lines of C). No precedent for a collector with JavaScript semantics (`WeakRef`, `FinalizationRegistry`) or for C++ objects reachable from JavaScript |
| 4 | Exceptions and unwinding across the boundary | CakeML's verified back end compiles ML exceptions that unwind the stack; a C-emitting route could lower JavaScript exceptions to explicit error returns | No precedent for C++ exception tables or for JavaScript completion records crossing an FFI boundary |
| 5 | The event loop: promises, `async`/`await`, generators, microtask ordering | None found; would need a mechanised model of the job queue and a proof that lowered state machines preserve ordering. The closest 2026 work is an executable Redex semantics of seven async systems, ECMAScript 2025 included, that is fuzz-tested against real runtimes — tested, not verified | No precedent; research-scale |
| 6 | `eval`, `new Function`, dynamic `require` | A verified parser and interpreter for the dynamic fragment, or a documented refusal (JROC excludes `eval`; Static Hermes embeds an unverified interpreter). Verified lexer and parser building blocks now exist (Coqlex, ZipLex, Earley, VUPER); none is a JavaScript parser | Refusal is the only step with a precedent in practice; a verified interpreter would be CakeML-scale |
| 7 | Conformance evidence | test262 and differential testing (tested), plus per-output translation validation or verified passes. TurboTV shows validation is feasible inside a JavaScript engine's JIT; it does not cover source conversion. 2026: Trivet (Lean-checked LLVM verdicts) and R2C2 (Rocq-checked C-to-Rust refinements) show proof-assistant-backed per-translation checks are practical; the LLM-VeriOpt case study (December 2026) found 46 of 65 Alive2-approved loop rewrites (71%) fail a deeper check under Alive2's default loop bound | Test262 already exists; a validator needs a formal semantics of both fragments — paper-scale per fragment, bounded like Alive2 |
| 8 | Interop with C++ or C# hosts | CakeML models external calls through an FFI oracle in its semantics; a verified Coq–C FFI appeared at POPL 2025 (talk title); SafeJIT models 12 Linux system calls as a contract and treats floating point as opaque | No precedent for JavaScript host-object semantics |
| 9 | Build and debugging ergonomics | Verified toolchains can be practical (CakeML bootstraps; CompCert is industrial-grade). Proofs about source maps and stack traces have no precedent found | Unaddressed by any verified compiler in the sources found |

## The ladder

The translation-validation document proposes four rungs, as its own reasoning; the JavaScript-semantics document suggests a step before the first.

1. **Differential testing** of generated code against a JavaScript engine, including mutation of the source where observable outputs agree (the Equivalence Modulo Inputs idea, demonstrated on GCC and LLVM).
2. **A specification-derived executable oracle.** ESMeta, extracted from the current ECMA-262 text, is the only artefact found that follows today's specification; it checks Test262 against ECMA-262 and synthesises tests. This yields tested assurance, not a proof.
3. **A validated checker for simple, locally checkable conditions** — CompCert's register-allocation checker is the model: an untrusted producer and a small verified checker.
4. **A verified validator per translation rule.** DeCompCert (2026 preprint) is evidence that this is feasible for a source-to-source translator when an existing verified front and back end supplies the semantics. The 2026 deep dives add R2C2's Rocq-checked refinement proofs for C-to-Rust translations (486 of 519 proved) and Trivet's Lean-checked verdicts for LLVM transformations (147 of 148 decided).
5. **A verified compiler for a small core.** The verified Dafny-subset-to-CakeML compiler (CPP 2026) is the first such compiler between a real language subset and an existing verified ecosystem.

The 2026 deep dives leave JavaScript below the top rungs. SafeJIT proves memory safety of a speculating JIT for a JavaScript subset down to machine code, but that is a property of the engine, not of a translation; no verified or validated JavaScript parser, no mechanised ECMAScript beyond clause level, and no validated translator whose endpoints are JavaScript and C++ or C# were found.

## Where the trusted base would sit

The CompCert document draws the parallel. A converter's trusted computing base would include:

- its **parser** — no verified or validated JavaScript parser was found (verified lexer and parser building blocks exist — Coqlex, ZipLex, Earley, VUPER — but none for JavaScript);
- the **semantics of the emitted C++ or C# subset** — no mechanised semantics of either language was found;
- the **host compiler** (GCC, Clang, MSVC, Roslyn) — unverified unless the converter emits C for CompCert;
- its **runtime**: garbage collector, string and Unicode library, dynamic objects, exceptions, promise machinery;
- the **ABI and interop boundary** — CompCert's theorem covers whole programs compiled by CompCert and says nothing about calls to or from code compiled by another compiler;
- the **theorem's statement** — CompCert may replace undefined behaviour with any behaviour and choose an evaluation order, while ECMAScript has little undefined behaviour and a specified order, so the analogous theorem would be a stronger, harder claim;
- the **proof-assistant kernel and any solver** — the 2026 deep dives show that kernel-checked work still trusts the kernel's build (the OCaml compiler and runtime for Rocq; Lean's kernel and compiler), the axioms a development assumes, and, for SMT-backed validators, the solver (24 Z3 bugs in Alive2's list; soundness defects in five solvers reported by Zero-Trust Formal Methods in 2026).

[The trusted computing base of a verified compiler](../concepts/compiler-trust-base.md) collects what each verified system trusts and where real bugs were found: at the edges of the proof, not inside it. The deep dives fill in the same picture for the two closest artefacts: SafeJIT's trusted base for a verified JavaScript-subset runtime is the Sail ISA model, a hand-written process model and 12-syscall contract, the ELF loader, Lean's kernel and the LRAT checker of `bv_decide`; CertiGC's for a verified collector is the Rocq kernel and its OCaml build, the C compiler for the OCaml runtime, seven logical axioms, four `malloc` axioms and four assumed C functions.

## What could be reused

The Wasm and machine-code document lists the parts of verified machinery that could, in principle, serve a converter, and their caveats.

| Result | Why a converter could use it | Caveat |
|---|---|---|
| WasmCert-Rocq: semantics, verified type checker, verified interpreter | A target-side theorem for a JavaScript-to-Wasm compiler could be stated against it | Wasm 2.0 plus subtyping and tail calls; no GC instructions; SIMD opaque; binary parser unverified |
| WasmRef-Isabelle, a verified interpreter | An oracle for differential testing of a converter's output — the role it already plays for Wasmtime | Testing, not a proof of the converter |
| CertiRocq's Wasm back end | A converter could target its ANF intermediate language instead of Wasm directly | Marked verified on the project wiki, whereas the 2026-12-04 end-to-end blog covers the C route only; requires a verified JavaScript-to-ANF translation |
| Rattle's structured MIR + untrusted-advice validator pattern (2026) | Structured control-flow IR (no basic blocks), 6-state `Status` + `NonVacuousProgress` refinement, and untrusted optimizations gated by verified/Z3 validators with baseline fallback | Rattle itself targets x86-64 Linux; adapted to multi-target source emission in `babel` and `babel-js` |
| CompCert | If a converter emits C that CompCert accepts, the proof covers C to assembly for PowerPC, 32-bit ARM, AArch64, x86 and RISC-V | The JavaScript-to-C translation remains unverified; no C++ or C# target |
| VeriISLE's method | Verifying lowering rules one chain at a time with an SMT solver, against specifications derived from Arm's ASL | Not a whole-compiler proof; hand-written specifications and solvers trusted; covers Cranelift's rules |
| Whisk's self-certifying pattern | Translation validation for Wasm-to-Wasm passes: the validator is the only trusted component | The validator is trusted, not verified; pass-level only |
| Islaris, Sail, seL4's binary step | Methods for a proof down to machine code against an authoritative instruction-set model | Demonstrated on small kernels, not on a JavaScript runtime or JIT |
| CertiGC, CakeML's collector | A verified garbage collector instead of a new one | Not a collector with JavaScript semantics |
| CertiGC (2026) | A verified multi-generation collector for a language runtime, with mutable references and an OCaml-compatible layout; its proof also verifies client ("mutator") programs against the API | Tied to CompCert C semantics via VST; OCaml data layout, not JavaScript's; 7 logical axioms, 4 `malloc` axioms, 4 assumed C functions; no `WeakRef` or finalisation semantics |
| SafeJIT's two-layer pattern (2026) | A worked example of verifying a JavaScript-subset engine and its speculating JIT down to machine code: the JIT proof is split between a Lean model and the C code that emits the model's bytes; its "GC epochs" technique is reusable for a moving collector | Proves only "never crashes", not ECMAScript correctness; a small subset without closures, exceptions, `eval` or regular expressions; trusted Sail models, process model and syscall contract; about 74:1 proof-to-code |
| R2C2's pattern (2026) | Per-translation refinement proofs in Rocq with untrusted AI agents proposing proofs; a chain of refinement relations and "common abstractions" relating different data representations | Needs a shared mechanised IR (LLVM IR here); assumes the compilers from C and Rust to LLVM IR; no counterpart for JavaScript's value model |
| Verified lexers and parsers (2024–2026): Coqlex, ZipLex, Earley, VUPER; Biparsers, ZipLex for round-trip printing | Building blocks for a verified JavaScript parser and for round-trip pretty-printing | None is a JavaScript parser; no verified C++ or C# pretty-printer was found |
| Trivet (2026) | LLM proof scaffolds for LLVM transformations with every verdict checked by the Lean kernel: 147 of 148 decided (74 proved valid, 73 refuted) | LLVM transformations only; a research prototype |
| StarMalloc, Verified Sequential Malloc/Free | Verified allocators behind a runtime | C-style `malloc`/`free`; StarMalloc trusts F*/Steel and Z3 and is single-threaded only in the Appel–Naumann system |

The CompCert and source-to-source documents add the **validated-component pattern** itself: untrusted oracle plus verified checker (register allocation, the LR(1) parser, the schedulers), and DeCompCert's untrusted candidate proposers plus verified validators. The 2026 deep dives extend it: the generator can be a language model or an AI agent, and the final check is a proof-assistant kernel (R2C2, Trivet, DeCompCert).

## What does not transfer

- **The verified guarantees themselves.** No verified converter exists among the JavaScript converters surveyed in any document; their confidence comes from test262 and test suites.
- **JavaScript's semantics.** Dynamic typing, property lookup, prototypes, `Proxy`/`Reflect`, `eval`, `WeakRef` and finalisation, `SharedArrayBuffer`/Atomics and the event loop have no counterpart in the verified work found.
- **The engine's native code generation.** No formal specification, mechanised IR semantics, validator or translation validation was found for V8's Turboshaft or Maglev, SpiderMonkey's Ion/Warp, JavaScriptCore's DFG/B3/FTL, Hermes's bytecode or Static Hermes's native code. On V8's TurboFan and SpiderMonkey's baseline caches/analyses, the 2026 deep dive found component-level unverified validators only — TurboTV (ICSE 2024, validates bounded loop-free TurboFan IR-to-IR reductions), Optimuzz (PLDI 2025, fuzzing coupled to translation validation), Icarus (SOSP 2024, symbolic meta-execution of SpiderMonkey CacheIR inline-cache stubs) and VeRA (PLDI 2020, range analysis for Firefox's JIT). SafeJIT is a verified engine, but for a small research subset with a baseline JIT, not any production engine.
- **Wasm GC, threads and the relaxed memory model** are not mechanised in WasmCert-Rocq, so the Wasm GC target used by JS² and Jawsm has no mechanised semantics to state a theorem against. The 2026 deep dive confirms Wasm 3.0 GC is not mechanised and that Wasm threads have a paper model only (Weakening WebAssembly, OOPSLA 2019).
- **C++ and C#.** No verified compiler targets either language and no mechanised semantics of either was found: proof-assistant work covers C++ fragments (the object model; C/C++11 concurrency) and Java/JVM only, C# formalisations are paper-level, and Crane (2026) is an unverified extractor from Rocq to C++.

## Cost

No person-year figure for a verified converter was confirmed from a fetched source. What the sources do give:

| Evidence | Figure |
|---|---|
| CompCert (2009) | 42,000 lines of Coq and about three person-years for the whole compiler; the verified share is about 90% of the algorithms |
| CompCert (2018 paper) | "100,000 lines of Coq and 6 person-years of effort" |
| CertiRocq | Started 2014; first end-to-end correctness proof merged 2026-12-01 |
| KJS | "Only four months by a first year PhD student" |
| JSCert | "8 people, including domain experts of JavaScript and of Coq, for a year" (KJS authors' account) |
| Necula's GCC validator | "About the effort typically required to implement one compiler pass"; a fourfold compile-time slowdown; false alarms up to about 10% of functions for some optimisations |
| SafeJIT (2026) | ~502,000 lines of Lean for 6,808 lines of C (74:1; 63:1 excluding generated code); one researcher directing AI agents; about four weeks of calendar time |
| CertiGC (2026) | 30,211 lines of Rocq for 272 lines of stripped C; a four-line loop body needed 452 lines of proof script |
| OCaml GC (2025) | 26,445 lines across four modules for a stop-the-world collector |
| CompCert4Lean (2026) | 4,908 proof obligations, 149,038 lines of Rocq in scope, 173 Lean modules; about six weeks by one expert directing parallel LLM agents |
| R2C2 (2026) | 23.3 minutes and US$2.91 per C-to-Rust validation on average; 486 of 519 translations proved correct |

The source-to-source document's scale estimate `[inference]`: a validated checker for one lowering stage over a formally defined fragment is a paper-scale project (order of one to a few researchers for one to a few years); a verified end-to-end converter for a JavaScript subset comparable to CakeML's scope is a multi-person, multi-year programme. Nothing in the sources supports an estimate for full ECMAScript, C++ or C#. The 2026 deep dives add the first data point for a verified JavaScript runtime — SafeJIT's 502,000 lines of Lean for 6,808 lines of C in four weeks with AI agents — with two caveats: it proves memory safety only, and the deep dive notes its figures are not directly comparable to human-authored CompCert or CoreJIT figures.

## What would change the answer

- **A mechanised semantics of an ECMAScript subset** — the prerequisite every route lacks.
- **A verified or validated JavaScript parser**, and a verified pretty-printer with a round-trip theorem for a C++ or C# subset. Verified lexer and parser building blocks now exist (Coqlex, ZipLex, Earley, VUPER); the missing piece is their application to ECMAScript and to a C++ or C# printer.
- **A verified collector with JavaScript semantics** (`WeakRef`, `FinalizationRegistry`), and a verified model of the job queue and microtasks.
- **A verified C++ or C# semantics**, or a verified compiler for either.
- **The pattern DeCompCert demonstrates**: untrusted proposers plus verified validators, feasible for a source-to-source decompiler when a verified front and back end supply the semantics. R2C2 (2026) and Trivet (2026) extend the pattern to proof-assistant-checked verdicts on LLM proposals.
- **A verified JavaScript engine** — SafeJIT (2026) proves memory safety of a JavaScript-subset engine and its speculating JIT down to machine code; extending it to ECMAScript semantics, closures, exceptions, `eval` and an optimising tier would be a different order of work.
- **A shared mechanised IR for JavaScript and the target language** — R2C2's pattern needs both endpoints' compiled forms to meet in one mechanised semantics (LLVM IR for C and Rust); nothing equivalent exists for ECMAScript on one side and C++ or C# on the other.

## Update (2026-12-26): the garbage-collector item

The lifetime series looks again at the garbage collector among the nine items and at the runtime part of the trusted base.

- **What a verified collector proves** is that a collection preserves the root-reachable graph. CertiGC's authors state that their specification promises neither that the collector returns nor that all garbage is collected, and report that their 2019 machine-checked proof left bugs in the collector that a stronger specification exposed.
- **Exhaustion** is treated in one of two ways by verified compilers: CompCert assumes that allocation never fails, and CakeML lets the target stop with a resource-limit outcome after a prefix of the source's output.
- **Reference counting has the weaker record.** No mechanised proof of a cycle collector was found, and no complete one of a counting-insertion pass, while verified tracing collectors exist. A converter that chooses reference counting for its C++ runtime puts that runtime in the trusted base with less precedent than a tracing collector would have `[inference]`.
- **Unobservable lifetime keeps the choice open.** A subset without `WeakRef` and `FinalizationRegistry` cannot observe collection, which is the condition under which one collector can replace another without changing any program's results `[inference]`.

See [Lifetime strategy for a JavaScript compiler](lifetime-strategy-for-a-js-compiler.md) and [JavaScript lifetime management for compilers](../sources/javascript-lifetime-management.md).

## Related pages

- [Lifetime strategy for a JavaScript compiler](lifetime-strategy-for-a-js-compiler.md) — what verification can and cannot say about a converter's memory management.
- [Formal assurance levels](../concepts/formal-assurance-levels.md) · [Mechanised semantics](../concepts/mechanised-semantics.md) · [Verified program transformations](../concepts/verified-transformations.md) · [The trusted computing base of a verified compiler](../concepts/compiler-trust-base.md)
- Source pages: [CompCert](../sources/compcert.md) · [Translation validation and certifying compilation](../sources/translation-validation.md) · [Verified source-to-source transformation](../sources/source-to-source-verification.md) · [JavaScript formal semantics](../sources/javascript-formal-semantics.md) · [WebAssembly and machine code in formal verification](../sources/wasm-and-machine-code.md) · [Verified compilers beyond CompCert](../sources/verified-compilers.md)
- 2026 deep dives: [Verified compilation and mechanised semantics, 2025–2026](../sources/latest-verified-compilers-2026.md) · [LLM-assisted translation, validation and proof writing](../sources/llm-assisted-translation-and-verification.md) · [Mechanised semantics for C++, C#, Java and the JVM/CLR](../sources/cpp-csharp-java-formal-semantics.md) · [JavaScript engines and JIT compilers, 2024–2026](../sources/javascript-engines-and-jit-verification.md) · [Verified runtimes and garbage collection](../sources/verified-runtimes-and-gc.md) · [Verified source-to-source translation, 2024–2026](../sources/verified-source-to-source-latest.md) · [The CompCert family and derivatives](../sources/compcert-family-deep-dive.md) · [Translation validation, 2024–2026: a deep dive](../sources/translation-validation-deep.md) · [Rattle compiler, AnTT, and x86-model](../sources/rattle-compiler-verification.md)
- [JavaScript to C++ and C#: the conversion path](js-to-cpp-csharp-path.md) · [Choosing a JavaScript converter](choosing-a-js-converter.md) · [Converter landscape](converter-landscape.md)
- [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [AOT compilers](../concepts/aot-compilers.md) · [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md)
- [JavaScript to C and C++](../sources/js-to-c-cpp.md) · [JavaScript to C#](../sources/js-to-csharp.md) · [JavaScript to WebAssembly](../sources/js-to-wasm.md)

## Sources

- [raw/formal-verification/source-to-source-verification.md §1, §3.8, §4](../../raw/formal-verification/source-to-source-verification.md) — the six-route table, the nine-item table, the scale estimate and the decision-guide observation.
- [raw/formal-verification/compcert.md §3.5, §3.9, §4](../../raw/formal-verification/compcert.md) — the trust base, the limits, and the eight observations for converters.
- [raw/formal-verification/javascript-formal-semantics.md §4.5, §4.6](../../raw/formal-verification/javascript-formal-semantics.md) — the answer for converters, the cost of mechanisation, the lessons.
- [raw/formal-verification/wasm-and-machine-code.md §4.3–4.5](../../raw/formal-verification/wasm-and-machine-code.md) — the missing middle, what a verified chain would need, what could be reused.
- [raw/formal-verification/translation-validation.md §4.3](../../raw/formal-verification/translation-validation.md) — what validation would mean for a JavaScript-to-C++/C# converter, and the ladder.
- [raw/formal-verification/verified-compilers.md §4](../../raw/formal-verification/verified-compilers.md) — the survey's conclusions and proof-engineering economics.
- [raw/converters/js-to-c-cpp.md §4.3](../../raw/converters/js-to-c-cpp.md) — the nine items.
- [raw/converters/js-to-csharp.md](../../raw/converters/js-to-csharp.md) — the C# converters and their evidence.
- [raw/formal-verification/latest-verified-compilers-2026.md §1–2, §3.7, §3.11, §4](../../raw/formal-verification/latest-verified-compilers-2026.md) — the 2025–2026 landscape: CertiRocq, CakeML, the verified Dafny subset, SafeJIT, CertiGC, Vellvm 3.0, Wasm 3.0, and what exists for compilation to JavaScript, C++ or C#.
- [raw/formal-verification/llm-assisted-translation-and-verification.md §3.7–3.8, §4.3](../../raw/formal-verification/llm-assisted-translation-and-verification.md) — JavaScript and TypeScript LLM work, the three levels of trust, and what it would mean for a converter.
- [raw/formal-verification/cpp-csharp-java-formal-semantics.md §1, §4.1–4.3](../../raw/formal-verification/cpp-csharp-java-formal-semantics.md) — no mechanised C++ or C# semantics, the fragments that exist, and what it means for a JavaScript-to-C++/C# converter.
- [raw/formal-verification/javascript-engines-and-jit-verification.md §1, §2, §4.5](../../raw/formal-verification/javascript-engines-and-jit-verification.md) — SafeJIT, the engine-by-engine coverage, and the relevance to a converter.
- [raw/formal-verification/verified-runtimes-and-gc.md §1–2, §4.3](../../raw/formal-verification/verified-runtimes-and-gc.md) — CertiGC, allocators and runtimes, the async and event-loop gap, and the relevance to a converter.
- [raw/formal-verification/verified-source-to-source-latest.md §1, §2.1, §3.8](../../raw/formal-verification/verified-source-to-source-latest.md) — R2C2, the Dafny-subset compiler, verified parsers, and what 2024–2026 changes for a converter.
- [raw/formal-verification/compcert-family-deep-dive.md §4.3](../../raw/formal-verification/compcert-family-deep-dive.md) — what the CompCert family means for a JavaScript-to-C++/C# converter.
- [raw/formal-verification/translation-validation-deep.md §4.3](../../raw/formal-verification/translation-validation-deep.md) — what the 2026 validation work means for a JavaScript-to-C++/C# converter.
- [raw/formal-verification/rattle-key-learnings.md](../../raw/formal-verification/rattle-key-learnings.md) and [rattle-babel-js-common-research.md](../../raw/formal-verification/rattle-babel-js-common-research.md) — Rattle's structured MIR, 6-state `Status` + `NonVacuousProgress` refinement, and untrusted-advice validator architecture.
- [raw/lifetime-management/verified-memory-management.md §1, §2, §5](../../raw/lifetime-management/verified-memory-management.md) — what verified collectors prove, how compiler theorems treat exhaustion, and the proofs about reference counting; [raw/lifetime-management/javascript-lifetime-management.md](../../raw/lifetime-management/javascript-lifetime-management.md) — section "Verified collectors prove graph preservation; verified compilers keep memory out of the theorem" (the 2026-12-26 update).

## Unverified

- Nothing was built or run. Every conformance figure and cost figure is a project's or paper's own report.
- **The negative results are search results, not proofs of absence.** The source-to-source and JavaScript-semantics documents ran against a rate-limited or degraded search backend, as did several of the 2026 deep dives (recorded in their §6); the converter repositories were not inspected.
- **The conclusions marked `[inference]` are the raw documents' own reasoning**, not findings of any cited source.
- **Contradictions between documents.** The round-1 disagreement about CompCert's parser status is resolved by the 2026 deep dive (the parser is generated with `menhir --coq` and checked by the vendored MenhirLib validator; the pre-parser is unverified). The rest are recorded on the pages that relay them: CakeML's intermediate-language count (8 or 12), and CertiRocq's C back end (proof complete per one document, "Proof underway" per another).
- **Not confirmed**: any pre-existing third-party verified JavaScript-to-C++/C# converter, verified JavaScript parser, verified pretty-printer with a round-trip theorem, mechanised full C++ or C# semantics, or verified compiler targeting C++ or C# — the 2026 deep dives searched again and found none; any person-year figure for several of the works cited. (TurboTV's authors and boundedness were confirmed in [JavaScript engines and JIT compilers](../sources/javascript-engines-and-jit-verification.md): Kwon et al., ICSE 2024, bounded loop-free intra-procedural reductions.)
- **Deep-dive figures are the papers' own reports**: SafeJIT's size and cost figures and its no-`sorry`, no-axioms statement; CertiGC's axiom list and line counts; R2C2's 486 of 519 and per-validation cost; CompCert4Lean's audit figures. Zero-Trust Formal Methods is a November 2026 preprint, and several 2026 items were read from abstracts only in the raw deep dives (R2C2 and Zero-Trust Formal Methods among them).
- **The 2026-12-26 update** relays negative results (no mechanised proof of a cycle collector, no complete one of a counting-insertion pass) that rest on the searches run for the lifetime series, and its two `[inference]` items are that series' reasoning.
