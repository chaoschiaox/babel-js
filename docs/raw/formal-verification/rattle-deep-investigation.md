# Rattle Compiler: Deep Investigation of Formal Verification

**Investigation Date:** 2026-12-20  
**Source:** Anthropic Rattle Repository + Online Research  
**Context:** Research for babel-js verified JavaScript compiler project

## Executive Summary

Rattle is Anthropic's formally verified, Rust-like systems programming language released in December 2026. It enables **end-to-end verification from source code down to x86 executable bytes**, with proofs checked by AnTT, a custom proof assistant implementing Cartesian cubical type theory.

**Key Achievement:** Rattle achieves the most comprehensive verification of any production-ready systems language:
- Verified compiler backend (preserves semantics from MIR → x86)
- Contracts in dependent type theory (AnTT)
- Formal x86 processor model (runs Linux, GCC, Doom)
- Self-hosting (compiler written in Rattle, proven correct)
- Competitive performance (matches LLVM O3)

## 1. Architecture Overview

### Three-Layer Stack

```
┌─────────────────────────────────────────────────┐
│  Rattle Language (.rt files)                    │
│  - Rust-like syntax with contracts              │
│  - requires/ensures annotations                 │
└─────────────────────────────────────────────────┘
                    ↓ (frontend - trusted)
┌─────────────────────────────────────────────────┐
│  MIR (Mid-level Intermediate Representation)    │
│  - Formal semantics defined                     │
│  - Proof obligations generated here             │
└─────────────────────────────────────────────────┘
                    ↓ (verified backend)
┌─────────────────────────────────────────────────┐
│  x86 Linux Executable                           │
│  - Every byte proven correct                    │
│  - Runs on formal x86 model                     │
└─────────────────────────────────────────────────┘
```

### Component Breakdown

| Component | Location | Description | Verification Status |
|-----------|----------|-------------|-------------------|
| **Rattle Compiler** | `rattle/` | Rust-like language compiler | Backend verified, frontend trusted |
| **AnTT** | `antt/` | Proof assistant (cubical type theory) | Kernel partially verified via Aeneas |
| **x86 Model** | `x86-model/` | Formal processor + Linux model | Tested (not proven) against real hardware |
| **Standard Library** | `rattle/library/` | core, alloc, std, etc. | Contracts written, proofs checked |
| **Examples** | `rattle/examples/` | Verified programs (compiler, zlib, ray tracer) | 100% verified |

## 2. AnTT: The Proof Assistant

### What is AnTT?

**AnTT** (pronounced "ant") is a proof assistant implementing **predicative Cartesian cubical type theory**.

**Key Features:**
- **Expressive types:** Indexed types, higher inductive types, univalence
- **Small kernel:** Minimal trusted core that rechecks elaborator output
- **Scale:** Checks 230,000+ Mathlib theorems in ~6 minutes (16 cores)
- **Embedding:** Rust library that hosts can extend with plugins
- **Cache:** Parallel type checking with declaration-level caching

### Technical Details

**Type System:**
```antt
-- Higher inductive type example (unordered bags)
data Bag : Type 0 where
  [] : Bag
  ◌∷◌ : ℕ → Bag → Bag
  swap : (x y : ℕ) (xs : Bag) → x ∷ y ∷ xs ≡ y ∷ x ∷ xs

-- Function with proof
sum : Bag → ℕ
sum [] = zero
sum (x ∷ xs) = x + sum xs
sum (swap x y xs i) = add_left_comm x y (sum xs) i
```

**Trusted Base:**
- Fast kernel (Rust implementation)
- Slow kernel (verified via Aeneas → Lean)
- Serializer and cache management
- Third-party crates: `libc`, `num-bigint`, `mimalloc`
- Rust toolchain

**Verification of AnTT Itself:**
> "For the slow kernel, we have proven that the axiom-free definitions that its rules accept, as translated to Lean, have a model, so that they include no proof of false."

**Scale Achievement:**
- 230,000 theorems from Lean's Mathlib translated and checked
- 1.4 GB proof of Generalized Riemann Hypothesis checked (Levent Alpöge's proof)

## 3. Formal Verification Approach

### Contract-Based Verification

Every Rattle function can have contracts:

```rattle
pub fn at(&self, index: usize) -> &T
    requires { index < length self.now }
    ensures { specs.IsAt self.now index result.now }
{
    unsafe { &*self.buffer.as_ptr().add(index) }
}
```

**How It Works:**

1. **Contracts written in AnTT** - Dependent types with full power of proof assistant
2. **Compiler generates proof obligations** - Lifted from MIR semantics
3. **Automatic discharge** - Borrow checker handles routine obligations
4. **Manual proofs** - Complex properties proved by hand in `proofs/*.antt`
5. **AnTT checks everything** - Kernel verifies all proof terms

### Verification Guarantees

**What a verified build guarantees:**

✅ **No undefined behavior** - For any input, any thread schedule  
✅ **Meets contracts** - `main`'s requires/ensures hold  
✅ **Termination** - If marked `#[total]` and no starvation  
✅ **Memory safety** - No use-after-free, double-free, buffer overflows  

**What is NOT guaranteed:**

❌ Time or memory usage  
❌ Side channel resistance  
❌ Protection against resource exhaustion (stack/heap overflow allowed)  

### Backend Verification

**The Core Theorem:**

The backend proves a **simulation relation** between MIR and x86 execution:

```
∀ MIR program P with semantics ⟦P⟧_MIR,
  compiled P = bytes B
  → ∀ execution E of B on x86-TSO,
      ∃ execution E' of P in MIR semantics
        such that E ≈ E' (observable behaviors match)
```

**Verification Strategy:**
- Follows **CompCert** (Leroy, CACM 2009) methodology
- Extends to **Concurrent CompCert** (Cuellar et al., 2020)
- Handles weak memory via **x86-TSO** model (Sewell et al., CACM 2010)
- Optimizations proved via **sequential reasoning** (Cho et al., PLDI 2022)

## 4. The x86 Formal Model

### Model Coverage

**Processor Model (`x86/`):**
- Complete instruction decoder/encoder
- x86-TSO memory model (store buffers per thread)
- Paging, interrupts, virtual machines
- Multiple chip family specializations
- Covers x86-64-v3 instruction set

**Linux User-Space Model (`x86-user/`):**
- System call semantics
- Process memory layout
- File descriptors and I/O
- Signals, threads, synchronization
- ELF loading and dynamic linking

### Validation (Not Verification)

**Critical Point:** The x86 model is **tested**, not proven to match real hardware.

**Testing Methodology:**
- Heavy fuzzing on real hardware
- Red-teaming by Claude AI
- Runs real software (Linux kernel, GCC, Python, Java, Doom)
- Differential testing against Intel/AMD processors

**What runs on the model:**

| Software | Runtime | Description |
|----------|---------|-------------|
| Linux kernel | 5 min | Boots to shell on 4 processors |
| GCC | 14 min | Compiles and runs programs |
| Python | 17 min | CPython + NumPy |
| Java | 11 min | OpenJDK with JITs |
| Doom | 15 min | 70 frames at 320x200 |
| Lean | 50 min | Checks proof about x86-model itself |
| Nested VM | 15 min | Linux in KVM inside Linux |

**689 Lean files** in the x86-model implementation.

## 5. Verified Example Programs

### 5.1 Expression Compiler (exprc)

**What it is:** Small expression language → x86 executable

**Specification:** Just an interpreter (500 LOC)

**Theorem (1 line):**
```rattle
pub fn compile(expr: Expr) -> Vec<u8>
    ensures { Prints result (twin.interpret expr) }
```

**Meaning:** When Linux loads and runs the emitted bytes, they print exactly what the interpreter returns.

**Proof Structure:**
- `evaluate(expr)` → Proves code computes value in `rax`
- `link(code)` → Proves executable prints `rax` value
- Composition gives end-to-end theorem

**Connects to x86 model:**
```antt
abbrev pub Prints : (executable text : List Nat) → Type 0
Prints executable text =
    (host : Host) (launch : Launch)
    → Ready host launch
    → Correct x86Isa host ... (file executable) launch
        λ _ trace status. Wrote text trace × (status ≡ exited 0)
```

### 5.2 Verified zlib

**Achievement:** Compression/decompression verified down to x86, competitive with unverified libraries.

**Performance:** ~1.5x faster than libdeflate (fastest unverified library) in preliminary benchmarks.

**Specification:** 500-line reference decoder following RFC 1950/1951.

**Three implementations, same theorem:**
1. Translation of lean-zip algorithm
2. Faster algorithm
3. Faster algorithm + inline AVX-512 assembly (also verified!)

**Main Contracts:**

```rattle
pub fn compress(data: &[u8], level: u8, out: &mut [u8]) -> usize
    requires { twin.stored_size (length data.now) ≤ length out.old }
    ensures decodes { twin.decode (take result out.new) ≡ Some data.now }

pub fn decompress(stream: &[u8], out: &mut [u8]) -> Result<usize, Error>
    ensures {
        elim result [
          | Ok n ↦ twin.decode stream.now ≡ Some (take n out.new)
          | Err Error.Invalid ↦ twin.decode stream.now ≡ None
          | Err Error.TooSmall ↦ ...
        ]
    }
```

**Round-trip theorem** (no manual proof needed):
```rattle
fn round_trip(data: &[u8], level: u8) -> Option<Vec<u8>>
    ensures { result ≡ Some data.now }
```

### 5.3 Verified Ray Tracer

**Achievement:** Proved from physics over real numbers → floating point → SIMD → threads → x86.

**Key Proof:**
- Specification proven to converge to rendering equation
- Implementation competitive with industry ray tracers (millions of shapes)

## 6. Comparison: CompCert vs Rattle

| Aspect | CompCert | Rattle |
|--------|----------|--------|
| **Language** | C (subset) | Rust-like (memory safe) |
| **Proof System** | Coq | AnTT (cubical type theory) |
| **Proof-to-code ratio** | 2:1 | Variable (backend ~1:1) |
| **Target** | PowerPC, ARM, x86 | x86-64 Linux only |
| **Memory model** | Sequential consistency | x86-TSO (weak memory) |
| **Concurrency** | Concurrent CompCert extension | Built-in (threads, atomics) |
| **Performance** | Competitive with gcc -O1 | Competitive with LLVM -O3 |
| **Unsafe code** | Not applicable | Verified (proves no UB) |
| **Self-hosting** | No | Yes (bootstraps from AnTT) |
| **Contract language** | Specifications in Coq | AnTT with dependent types |
| **Optimization level** | Conservative | Aggressive (O3 equivalent) |

## 7. Trust Base and Threat Model

### What Must Be Trusted

1. **AnTT kernel and elaborator** - New code, not fully reviewed
2. **Frontend (source → MIR)** - Correctness is best-effort, known bugs exist
3. **MIR semantics and logic definitions** - The formal model itself
4. **x86 + Linux model** - Tested, not proven to match real hardware
5. **Backend theorem statement** - The spec we prove
6. **Standard library contracts** - Define memory safety properties
7. **Driver and build system** - Bazel, caching, linking
8. **Bootstrap process** - AnTT → musl linkage
9. **Hardware assumptions** - No debugger, no `/proc` writes, etc.

### Known Holes

**High Priority:**
- **Stale AnTT caches** - Can accept false statements (delete caches after library changes)
- **Custom axioms** - Inferred parts can depend on build order
- **Misleading contracts** - Patterns can bind new variables silently
- **Frontend bugs** - Dozens found, some still open

**Security Assumptions:**
- No debugger attached during execution
- No other process modifies memory via `/proc`
- File descriptors 0, 1, 2 open at startup
- No hostile seccomp filters
- Kernel behaves as Linux 6.18 intends

### Foreign Code

**Critical:** Each foreign function's contract becomes an axiom. One false axiom voids all guarantees.

**Verification prints all axioms** → Review `NAME.verdict.axioms` carefully.

## 8. Performance Characteristics

### Compilation Speed

**Goal:** 10x faster debug builds than Rust

**Incremental:** < 100ms from edit to binary (claimed, not benchmarked publicly)

**Full rebuild:**
- Logic + stdlib: ~5 minutes (12 cores)
- Bootstrap: 4-6 hours (includes verification)

### Runtime Performance

**Claim:** Competitive with LLVM O3

**Backend:**
- Fully verified O3 backend
- Aggressive optimizations (all proved correct)
- Self-hosting compiler

**Benchmarks:**
- zlib: 1.5x faster than libdeflate (preliminary)
- Ray tracer: Competitive with industry tracers (preliminary)

## 9. Technical Innovation

### Novel Contributions

1. **End-to-end verification to x86 bytes** - Most comprehensive of any systems language
2. **Verified aggressive optimizations** - O3-level, all proved (not just conservative opts)
3. **Unsafe code verification** - `unsafe` blocks get same verification as safe code
4. **Self-hosting verified compiler** - Compiler written in Rattle, bootstrapped from AnTT
5. **Weak memory model** - x86-TSO with verified concurrency
6. **Inline assembly verification** - Even hand-written AVX-512 asm gets proved
7. **Scale** - 230k theorems, 1.4 GB proofs checked routinely

### Research Foundations

Rattle builds on (from README):

**Type Theory:**
- Cartesian cubical type theory (Angiuli et al., MSCS 2021)
- Higher inductive types (Cavallo et al., POPL 2019)

**Verification:**
- CompCert (Leroy, CACM 2009)
- Concurrent CompCert (Cuellar et al., 2020)
- RustBelt line (Jung et al., POPL 2018 → Gäher et al., OOPSLA 2026)

**Semantics:**
- MiniRust, Miri (Jung et al., POPL 2026)
- Interaction Trees (Xia et al., POPL 2020)
- Choice Trees (Chappe et al., POPL 2023)

**Memory Models:**
- x86-TSO (Sewell et al., CACM 2010)
- Weak memory reasoning (Cho et al., PLDI 2022)

## 10. Comparison with babel-js Project

### Lessons for JavaScript Verification

| Aspect | Rattle Approach | babel-js Application |
|--------|----------------|---------------------|
| **IR Design** | MIR with formal semantics | Core IR (already designed) |
| **Proof Assistant** | Custom (AnTT) | Use Lean 4 (more mature) |
| **Backend** | Verified x86 | Could target LLVM IR (Vellvm semantics) |
| **Contracts** | Dependent types in AnTT | Lean 4 for contracts |
| **Target** | x86 Linux | C++/C# via LLVM |
| **Scale** | 230k theorems | Start with ~100 LOC proofs |
| **Effort** | ~3+ years, Anthropic team | 36-month plan (2.5-3.5 FTE) |

### Key Takeaways

**What Works:**
1. ✅ **Small Core IR with formal semantics** - Rattle's MIR strategy proven effective
2. ✅ **Separation of trusted frontend** - Can verify backend while trusting parser
3. ✅ **Contract-based verification** - requires/ensures scales to large programs
4. ✅ **Aggressive optimization** - Verification doesn't preclude performance
5. ✅ **Proof modularity** - Each function proved independently

**What's Hard:**
1. ⚠️ **Custom proof assistant** - AnTT took massive effort, use existing (Lean/Coq)
2. ⚠️ **Parser verification** - Rattle frontend trusted, known bugs exist
3. ⚠️ **Cache soundness** - Stale caches caused false proofs
4. ⚠️ **Contract legibility** - AnTT syntax not friendly to non-experts
5. ⚠️ **Bootstrap complexity** - 4-6 hour rebuilds, complex toolchain

**Recommendations for babel-js:**

1. **Use Lean 4, not custom proof assistant** - Mature, documented, large library
2. **Focus backend verification first** - Like Rattle, trust frontend initially
3. **Target LLVM IR** - Use Vellvm semantics, easier than x86 direct
4. **Start with CompCert-style proofs** - Well-understood methodology
5. **Build incrementally** - Phase 0 → Phase 1 → ... (already planned)
6. **Avoid deep type theory** - Rattle's cubical types are overkill for JS semantics
7. **Invest in tooling** - Rattle's caching and incremental builds are critical

## 11. Research Questions Raised

From Rattle's "Open questions":

1. **Effects** - Unify panics, termination, syscalls with effect system?
2. **FFI composition** - How to compose verified Rattle + unverified C?
3. **Distributed systems** - Rattle verifies single process, what about networks?
4. **Incremental adoption** - How to integrate with existing Rust/JS/JVM ecosystems?
5. **Multiple targets** - How to prove once for x86 + ARM + RISC-V?

**Relevant to babel-js:**
- FFI to unverified C++ runtime (V8, SpiderMonkey)
- JavaScript semantics are much more complex than Rattle's
- Need translation validation for C++/C# backends (not full verification)

## 12. Files of Interest

### Key Documentation

```
rattle/
├── README.md                           # Main overview
├── RELATED_WORK.md                     # 150 LOC of citations
├── docs/
│   ├── GUIDE.md                        # Language tutorial
│   ├── THREAT_MODEL.md                 # Trust base, known holes
│   └── BY_HAND.md                      # Manual proof techniques
├── examples/
│   ├── exprc/README.md                 # Verified compiler
│   ├── zlib/README.md                  # Verified compression
│   └── ray_tracer/README.md            # Verified ray tracer
└── compiler/
    ├── backend/refinement/README.md    # Backend theorem
    └── proving/proof-terms/README.md   # Proof generation

antt/
├── README.md                           # Proof assistant overview
├── docs/
│   ├── primer.md                       # AnTT tutorial
│   └── overview.md                     # Detailed design
└── mathlib/README.md                   # 230k theorems

x86-model/
├── README.md                           # Processor model overview
├── x86/docs/CLAIM.md                   # What processor model claims
├── x86-user/docs/CLAIM.md              # What Linux model claims
└── x86-examples/README.md              # Software that runs on model
```

### Proof Statistics

- **689 Lean files** in x86-model
- **230,000 theorems** from Mathlib checked in AnTT
- **1.4 GB** proof of Generalized Riemann Hypothesis checked
- **~400 LOC** MIR semantics (similar to our Phase 0)
- **~500 LOC** zlib specification
- **Backend proofs** follow CompCert (thousands of LOC in Coq)

## 13. Conclusion

### Major Achievement

Rattle represents the **most ambitious formally verified systems language to date**:

- ✅ End-to-end verification (source → x86 bytes)
- ✅ Aggressive optimizations (LLVM O3 level)
- ✅ Self-hosting (compiler written in Rattle)
- ✅ Real performance (competitive with industry)
- ✅ Scales to large programs (Linux boots on model)

### Limitations

- ❌ x86-64 Linux only
- ❌ Frontend trusted (known bugs)
- ❌ 4-6 hour bootstrap
- ❌ Custom tooling (Bazel, AnTT)
- ❌ No stable release (research preview)

### Relevance to babel-js

**Direct Applications:**
1. Core IR design validated (small, formal semantics)
2. Backend verification is feasible (follow CompCert)
3. Contract-based approach scales
4. Can achieve performance without sacrificing verification

**Key Differences:**
1. JavaScript semantics >> Rust semantics in complexity
2. babel-js targets C++/C# (via LLVM), not x86 directly
3. Can use Lean 4 instead of building custom proof assistant
4. Translation validation more practical than full verification

**Recommendation:** Study Rattle's MIR design and backend verification strategy, but use established proof assistants (Lean 4) and target LLVM IR rather than attempting x86-level verification.

---

**References:**
- Rattle repository: ~/Documents/GitHub/rattle
- Anthropic announcement: December 2026
- Related to Babel repository: ~/Documents/GitHub/babel (separate project)
