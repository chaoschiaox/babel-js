# Verified JavaScript-to-C++/C# Converter: Executive Summary

**Date:** 2026-12-20  
**Status:** Research-based feasibility analysis and verification roadmap  
**Based on:** 14 formal-verification research documents (2014–2026)

## Mission

Build a **verified** compiler from a **typed JavaScript subset** to **C++** or **C#** via an intermediate representation, where "verified" means machine-checked correctness proofs in a proof assistant (Lean 4, Rocq/Coq, or Isabelle/HOL).

## Architecture

```
TypeScript/Typed JS → Core JS IR → LLVM IR → C++/C# back end
     [Parser]           [Verified]    [Validated]   [Validated]
                        [Passes]      
```

**Key insight from research:** No verified compiler exists from JavaScript to any target, and no mechanised semantics exists for C++ or C#. The credible path uses LLVM IR as the bridge because Vellvm 3.0 (2026-07-07) provides mechanised LLVM IR semantics.

## Why This Architecture Works

1. **LLVM IR is the only mechanised IR with both verification precedent and C++/C# code-generation precedent**
   - Vellvm 3.0: mechanised LLVM IR semantics in Rocq
   - R2C2 (2026): proves refinement at LLVM IR level (C→Rust, 486/519 translations)
   - Alive2: validates LLVM transformations (101 LLVM bugs found)
   - Clang/LLVM already generates C++ (and experimental C#)

2. **Layered verification reduces the unverified gap**
   - Front end: typed subset with explicit contracts (like TypeScript strict mode)
   - Core IR: small, formally defined intermediate language
   - Middle: verified passes over Core IR (closure conversion, ANF, CPS)
   - LLVM emission: translation validation per output
   - Back end: reuse LLVM's existing C++ code generator

3. **Precedent exists for every component except the parser and C++/C# printer**
   - Verified collectors: CertiGC (2026), CakeML GC, OCaml GC
   - Verified parsers: Coqlex, ZipLex, Earley, VUPER (none for JavaScript yet)
   - Per-translation validation: R2C2 (Rocq), Trivet (Lean)
   - Verified compiler passes: CompCert, CakeML, Vellvm

## Critical Path

| Component | Status | Effort Estimate | Precedent |
|-----------|--------|----------------|-----------|
| 1. Define typed JS subset semantics | **Blocking** | 1–2 person-years | KJS (4 months), JSCert (8 people × 1 year) |
| 2. Mechanise Core IR semantics | **Blocking** | 6–12 person-months | CompCert IRs (300–600 LOC each) |
| 3. Verified Core IR passes | Feasible | 1–2 person-years | CakeML, CompCert |
| 4. Translation validator (Core → LLVM) | Feasible | 6–12 person-months | Alive2, R2C2, Trivet patterns |
| 5. Verified GC for C++ interop | Hard | 1–2 person-years | CertiGC (30,211 Rocq lines) |
| 6. Verified parser | Hard | 1–2 person-years | None for JavaScript |
| 7. LLVM → C++/C# validator | Hard | 1+ person-years | No C++/C# semantics exists |

**Total program scale:** 3–7 person-years for core capability (typed subset, no async/eval/promises), assuming AI-assisted proof development.

## What Gets Verified vs. Trusted

### Verified (machine-checked proofs)
- Core IR semantics and type system
- Closure conversion, ANF transformation, optimization passes
- Garbage collector correctness (graph isomorphism)
- Core IR → LLVM IR translation (per-translation validation)

### Trusted (outside the proof)
- Parser (TypeScript → Core IR)
- LLVM IR → C++/C# code generation
- LLVM's optimizations (unless we validate each one)
- C++ compiler (Clang), C# compiler (Roslyn)
- Runtime: FFI boundary, exception interop, async machinery
- Proof assistant kernel (Lean 4 or Rocq)
- SMT solver (Z3) if used for validation

## Nine Hard Items and Solutions

| # | Problem | Solution Strategy | Precedent |
|---|---------|-------------------|-----------|
| 1 | Language contract | Typed subset: TypeScript strict mode + explicit restrictions (no eval, documented async semantics) | Static Hermes, scriptc |
| 2 | Value model (doubles, BigInt, strings) | Mechanise core values, prove lowering lemmas to LLVM IR | CompCert IEEE-754, CakeML word64 |
| 3 | Garbage collector | Adapt CertiGC or build new verified collector | CertiGC (2026), CakeML GC |
| 4 | Exceptions | Lower to explicit error returns or model as completion records | CakeML ML exceptions |
| 5 | Async/promises/event loop | **Refuse** in v1; document as future work | JROC excludes eval |
| 6 | eval/dynamic code | **Refuse** with static error; embed interpreter in v2 | Static Hermes embeds interpreter |
| 7 | Conformance evidence | test262 (tested) + per-output validation (validated) + verified passes | R2C2, Trivet |
| 8 | C++/C# interop | Model FFI as oracle; prove properties of calling convention | CakeML FFI oracle, SafeJIT syscalls |
| 9 | Debugging ergonomics | Unverified source maps; verified stack-trace property | Unaddressed by CompCert |

## Risk Assessment

### High Risk (Could Block Project)
- **No JavaScript semantics for chosen subset**: Must mechanise from scratch (1–2 PY)
- **No C++/C# semantics**: Cannot verify back end, must trust LLVM + host compiler
- **GC/C++ ownership mismatch**: CertiGC uses C conventions; C++ RAII is different

### Medium Risk (Workarounds Exist)
- **Parser verification**: Can use validated parser (Menhir pattern) or defer to future work
- **LLVM IR changes**: Vellvm 3.0 is current, but LLVM evolves; may need to freeze at one version
- **Proof assistant tooling**: Lean 4 is fast but ecosystem is smaller than Rocq

### Low Risk (Known Solutions)
- **Core IR design**: Many precedents (CakeML, CompCert, CertiRocq ANF)
- **Verified passes**: Well-understood patterns from CompCert/CakeML
- **AI-assisted proofs**: SafeJIT (4 weeks), CompCert4Lean (6 weeks) show feasibility

## Success Criteria

### Minimum Viable Verified Compiler (Phase 1: 3–5 PY)
- Typed JavaScript subset (numbers, strings, objects, arrays, functions; no classes/async/eval)
- Mechanised semantics in Lean 4 or Rocq
- Verified Core IR passes (closure conversion, ANF, dead-code elimination)
- Translation validation for Core → LLVM IR
- Verified GC or adaptation of CertiGC
- C++ output via LLVM (back end trusted)
- Passes test262 core tests for supported subset

### Full Capability (Phase 2: +2–4 PY)
- Classes, generators (async deferred)
- Verified parser
- Validated LLVM → C++ emission
- C# output option
- Exception interop
- Competitive performance vs. Static Hermes/JROC

## Why This Is Worth Doing

1. **Performance optimization with guaranteed correctness**: Can apply aggressive optimizations knowing the proof ensures semantics are preserved
2. **Safety-critical deployment**: Medical devices, automotive, avionics require formal verification
3. **Research contribution**: First verified compiler from any JavaScript subset to any target
4. **Reusable infrastructure**: Verified GC, Core IR, and validation patterns benefit the entire formal-methods community

## Next Steps

1. **Phase 0 (3 months)**: Detailed design of Core IR and typed subset contract
2. **Proof of concept (6 months)**: Mechanise minimal Core IR (numbers, closures), one verified pass, one test program
3. **Phase 1 (24–36 months)**: MVP per success criteria above
4. **Continuous**: Test262 integration, performance benchmarking, case studies

---

**See detailed plans:**
- `01-language-subset.md` — Typed JavaScript subset definition
- `02-core-ir-design.md` — Core IR semantics and type system  
- `03-verification-strategy.md` — Proof architecture and tactics
- `04-implementation-phases.md` — Timeline and milestones
- `05-cost-analysis.md` — Effort estimates and risk budget
- `demo/` — Small verification pipeline demonstration
