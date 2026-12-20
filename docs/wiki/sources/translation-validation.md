---
title: Translation validation and certifying compilation
type: source
summary: 26 table entries — 7 techniques and 19 tools for checking each translation instead of proving the translator, from Pnueli–Siegel–Singerman and Necula to Alive2 and DeCompCert; no validator for a JavaScript-to-C++/C# converter was found.
tags: [cpp, aot, transpiler, converters, conformance]
sources: [raw/formal-verification/translation-validation.md]
updated: 2026-12-20
---

# Translation validation and certifying compilation

Covers the alternative to proving a translator correct once and for all: checking, on each run, that the output is a correct translation of the input. It covers the theory, the C-compiler lineage from Pnueli, Siegel and Singerman to Alive2, the validators in real toolchains, differential testing, decompilation, the trust placed in SMT solvers, the limits and the cost. The raw document has six sections.

The document uses three labels: **verified** (machine-checked proof in a proof assistant), **validated** (a checker runs on each result; the text says whether the checker is itself verified) and **tested** (fuzzing or differential testing only).

## The three families

CompCert's own papers treat three approaches side by side, and a fourth, older idea generalises the third.

| Technique | When correctness is established | What must be trusted | How it fails |
|---|---|---|---|
| Verified compilation | Once, for all inputs, machine-checked | Proof-assistant kernel, the formal semantics, extraction, the unverified parts | Only for the language subset modelled; proof effort |
| Translation validation, unverified checker | On each run, by a checker on the (source, target) pair | The checker, its models of both languages, the solver | Undecidable in general; false alarms; checker bugs go unnoticed |
| Translation validation, verified validator | On each run, by a checker whose soundness is proved | The proof-assistant kernel and the validator's proof; the translator is a black box | May reject a valid translation, cannot accept an invalid one |
| Certifying compilation / proof-carrying code | On each output, by a consumer checking a certificate | The certificate checker | Certificate size and cost; certifies a property of the target, not source–target equivalence |
| Certifying algorithms | On each output, by a checker | The checker, which is simpler than the algorithm | Needs a certificate scheme for the problem |
| Differential testing | On chosen test inputs only | Nothing formal | Finds bugs, proves nothing |
| Product programs | A proof about one combined program | The verifier and solver | Undecidable in general |

A verified validator gives the same guarantee as a verified compiler: if `Validate(S, C) = true` implies `S ≈ C` has been proved, then running the validator after an unverified translator yields a verified translator (Tristan and Leroy, POPL 2008, Theorem 1). The translator may be written in any language, need not terminate and may use heuristics.

## The contract being checked

The correctness relation is between observable behaviours: termination, divergence, "going wrong", and a trace of input–output events. Bisimulation is too strong, because a compiler may choose among several source behaviours and may remove "going wrong" ones. The contract is therefore a **backward simulation**: every behaviour of the target is a behaviour of the source. **Forward simulation** is the easier proof obligation and suffices when the target is deterministic, which is why CompCert proves forward simulation plus determinism of its assembly.

Alive2 checks the same shape of refinement for one LLVM function, with `poison` and `undef` ordered by definedness: the target may remove non-determinism, never add it. Validation works either by inferring a simulation relation between the two programs (Pnueli et al.; Necula) or by encoding the pair as an SMT query (Alive2).

## The lineage

| System | Domain | Checker verified? | Reported outcome |
|---|---|---|---|
| Pnueli–Siegel–Singerman (TACAS 1998) | Signal → C | Not stated | Introduced the term; simulation-based automatic checking |
| Necula's validator (PLDI 2000) | GCC 2.x, pass by pass | No | Isolated a known GCC 2.7.2.2 bug; 4× compile-time slowdown; false alarms up to about 10% of functions for some optimisations |
| TVOC and related (2002–2005) | Optimizing compilers (Tru64, per a later summary) | Not verified | Bibliographic records only |
| Tristan–Leroy validators (2008–2010) | CompCert: list and trace scheduling, software pipelining, lazy code motion | Yes (Coq) | Run inside CompCert as verified passes |
| CompCert register allocation | Interference-graph colouring, then spilling and reloading | Yes (Coq checker; the colouring heuristic is unverified) | Compilation aborts if the check fails |
| CompCert LR(1) parser validator (ESOP 2012) | Menhir-generated automaton against the C99 grammar | Yes (Coq) | A formally verified parser for C99 |
| Vellvm (POPL 2012) | LLVM IR | Coq semantics, not a per-run validator | Verified transformations and an extracted interpreter |
| LLVM-MD (PLDI 2011) | LLVM intra-procedural passes | No | Normalises both functions to value graphs and compares; falls back to the unoptimised function when validation fails |
| Alive2 (PLDI 2021) | LLVM IR, per function | No | See below |
| Agni (CAV 2023) | The Linux eBPF **verifier**'s range analysis | Not stated | Checked 16 kernel versions (4.14–5.19); found bugs in older ones |
| Jitterbug (OSDI 2020) | Linux BPF **JIT** compilers | A verification framework, not a per-run validator | Verified a new 32-bit RISC-V BPF JIT; 16 bugs in five deployed JITs |
| Csmith (PLDI 2011) | C compilers | Testing | More than 325 bugs in GCC, LLVM and commercial compilers over three years |
| Orion / EMI (PLDI 2014) | C compilers | Testing | 147 confirmed unique bugs in GCC and LLVM in eleven months |
| DeCompCert (2026 preprint) | CompCert-generated AArch64 → CompCert C | Yes (Rocq); the candidate proposers are untrusted | 2,606 of 3,164 contexts (82.4%) validated without retained signatures |
| Faultless (2026 preprint) | Neural decompiler output | Not stated as verified | Symbolic-execution equivalence against a deterministic decompiler |
| SMTCoq (CAV 2017) | SMT solver certificates inside Coq | Yes (Coq) | A verified checker for solver proofs |
| cake_lpr (2021; STTT 2023) | UNSAT proofs | Yes (CakeML) | A verified checker for propagation-redundancy proofs |
| Carcara (TACAS 2023) | Alethe SMT proofs | Not stated as verified | Metadata only |

## Alive2

Alive2 is a bounded, fully automatic, SMT-based translation validator for LLVM IR. It checks each pair of functions before and after an intra-procedural optimisation, with no changes to LLVM. It is **not a verified tool**: about 23,000 lines of C++ that trust Z3 and LLVM's IR parser.

- **Results (the paper's own figures).** On LLVM 11's test suite it found 121 refinement violations, reported as 47 new bugs (28 fixed at publication) and led to 8 patches to the LLVM Language Reference. Its `BugList.md`, verified on 2026-12-20, lists 101 LLVM bugs and 24 Z3 bugs.
- **Its own soundness.** Fifteen of the 121 failures were traced to bugs in Alive2 itself. Issue #1093, "Unsoundness bug with while loops?", was closed on 2024-10-03; whether the maintainers confirmed a soundness bug was not determined.
- **What it misses by construction.** Loops are unrolled to a bound; unsupported features are over-approximated or skipped (54 of 258 platform-independent intrinsics); `undef` is under-approximated; timeouts and out-of-memory count as "not validated". In the five-application experiment, SQLite3 had 12.2K differing function pairs, of which 2,314 were validated and 7,543 contained an unsupported feature.

## Testing against proof

Csmith found bugs in the unproved parts of CompCert. EMI, over eleven months, found "a few confirmed front-end issues" in CompCert and none in its verified components. The literature treats the two as complementary: Necula writes that validation "does not obviate the need for extensive compiler testing suites".

## SMT solvers and trust

Every SMT-based validator trusts its solver, and Alive2's own list of 24 Z3 bugs is evidence that this is a real assumption. Proof-producing alternatives exist (SMTCoq, cake_lpr, the Alethe format, Carcara), but none of the validators surveyed uses them. CompCert's validated components need no solver, because they compute boolean checks inside Coq.

## Limits and cost

- **Incompleteness is unavoidable.** Equivalence is undecidable; a validator must answer "false" or "unknown" when it cannot establish the relation. No source treats "unknown" as success.
- **No validator found handles concurrency**, or whole-program translation between two high-level languages.
- **Alive2 and LLVM-MD validate per function**; CompCert validates per pass over whole programs.
- **Cost evidence is thin.** Necula reports "about the effort typically required to implement one compiler pass" and a 4× slowdown for an unverified validator. CompCert's 2009 accounting is 42,000 lines of Coq and about three person-years for the whole compiler, with the register allocator, lazy code motion, instruction scheduling and the parser automaton implemented as validated rather than proved. No controlled head-to-head study of verifying a pass against verifying its validator was found.
- **No validator is a release gate in a mainstream open-source compiler.** Alive2 is developer tooling; GCC has none. This is the researcher's reading of the fetched sources.

## What it would mean for a JavaScript → C++/C# converter

This is §4.3 of the raw document and is the researcher's own reasoning, marked `[inference]` there. No source addresses JavaScript translators.

- **There is no existing validator to reuse.** The nearest reusable engineering is Alive2's refinement formulation, the verified-validator pattern and DeCompCert's "untrusted proposers, verified validators".
- **The contract must be chosen first.** C++ undefined behaviour does not exist in the source, so the converter would have to prove the generated C++ never reaches it or treat it as a failure to validate.
- **The observation level is coarser than memory state.** Output, host calls, exceptions, `-0` and `NaN` payloads, UTF-16 strings, object identity and property order, and garbage collection would be compared at the runtime's API, not as memory states.
- **The runtime is part of the trusted base.** A validated translation would cover the code generator only.
- **Dynamic features defeat bounded symbolic validation.** `eval`, `new Function`, `Proxy`, getters and setters, and prototype mutation either restrict the converter to a typed subset or leave the rest untested.
- **A realistic ladder.** Differential testing against a JavaScript engine first; then a validated checker for locally checkable conditions; then a verified validator per translation rule; then a verified compiler for a small core. DeCompCert is evidence that the third step is feasible for a source-to-source translator when an existing verified front and back end supplies the semantics.

## Related pages

- [CompCert](compcert.md) · [Verified source-to-source transformation](source-to-source-verification.md) · [Verified compilers beyond CompCert](verified-compilers.md)
- [JavaScript formal semantics](javascript-formal-semantics.md) · [WebAssembly and machine code in formal verification](wasm-and-machine-code.md)
- [Formal assurance levels](../concepts/formal-assurance-levels.md) · [The trusted computing base of a verified compiler](../concepts/compiler-trust-base.md) · [Verified program transformations](../concepts/verified-transformations.md)
- [JavaScript to C and C++](js-to-c-cpp.md) · [JavaScript to C#](js-to-csharp.md)
- [JavaScript to C++ and C#: the conversion path](../analyses/js-to-cpp-csharp-path.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)

## Sources

- [raw/formal-verification/translation-validation.md](../../raw/formal-verification/translation-validation.md) — §1 summary, §2 landscape tables, §3.1–3.10 per-topic detail, §4 gaps and observations, §6 unverified.

## Unverified

- Nothing was built or run. Every bug count, cost figure and evaluation result is a source's own report.
- **The brief's premise about Agni was wrong.** The CAV 2023 paper checks the eBPF verifier's range analysis, not a JIT. BPF JIT verification is Jitterbug.
- **Candidate names that could not be confirmed**: "Peggy" as a translation validator, "Ducker" (certifying decompilation), "Feng et al." (decompiler validation), Garrido and Meseguer (proof-carrying refactoring), translation validation inside the K framework.
- **Not confirmed in round 1**: validation in MLton; a validated ABI step in CompCert; production translation validation in GCC; validation of seL4's C-to-binary step; use of Alive2 outside LLVM (see [Translation validation, 2024–2026: a deep dive](translation-validation-deep.md) for arm-tv, R2C2, and CompCert's integrated Menhir `--coq` parser validator); whether the maintainers confirmed an Alive2 soundness bug in issue #1093.
- **Metadata only**: the equality-based LLVM validator (CAV 2011), the Zuck et al. papers, "Validated Binary Decompilation Without Tears" (2026), binary-lifter validation papers, "SMT-Based Translation Validation for Machine Learning Compiler" (CAV 2022), product-program papers, Gourdin (2023), and the LLVM back-end validation talks.
- **Alive (the predecessor tool) was not examined.** Only Alive2 is covered.
