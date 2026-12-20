# Rattle Investigation: Key Learnings for babel-js

**Date:** 2026-12-20  
**Investigation Scope:** Anthropic Rattle compiler repository analysis  
**Purpose:** Extract actionable insights for babel-js verified JavaScript compiler

## Executive Summary

After deep investigation of Rattle (Anthropic's formally verified Rust-like compiler), we have identified critical technical and strategic insights that directly inform the babel-js project's approach to building a verified JavaScript-to-C++/C# compiler.

## Critical Findings

### 1. The "Separate Frontend Trust" Strategy Works

**Rattle's Approach:**
- Frontend (source → MIR): **Trusted, not verified**
- Backend (MIR → x86): **Fully verified**
- Known frontend bugs exist and are documented

**Why This Works:**
- Verification effort concentrated where it matters most (backend semantics preservation)
- Parser verification is hardest part (avoided initially)
- Well-tested frontend + verified backend = practical verification

**Impact on babel-js:**
✅ **Adopt this strategy immediately**
- Trust JavaScript parser (use existing, well-tested parser)
- Trust TypeScript type checker (or build simple typed subset checker)
- **Focus all verification effort on Core IR → LLVM IR backend**

**Effort Savings:** 6-12 months of frontend verification work avoided

### 2. Small IR with Formal Semantics Is Essential

**Rattle's MIR:**
- ~400 LOC formal semantics in AnTT
- Interaction tree-based (nondeterminism explicit)
- Similar to our Phase 0 Core IR design

**Key Properties:**
```antt
-- Interaction tree semantics
data Effect : Type where
  Call : FnId → List Value → Effect
  Read : Place → Effect
  Write : Place → Value → Effect
  Alloc : Size → Align → Effect
```

**Validation:**
- Our Core IR design (Phase 0) follows this pattern ✅
- 400 LOC is achievable (we have ~300 LOC already)
- Explicit effects enable clean proofs

**Impact on babel-js:**
✅ **Continue with Core IR design**
- Keep semantics under 500 LOC
- Make effects explicit (allocation, field access, calls)
- Use interaction trees or similar structure

### 3. Use Existing Proof Assistants (Don't Build Custom)

**Rattle's AnTT:**
- Custom proof assistant: **~50,000 LOC Rust + 51,000 LOC stdlib**
- Implements cubical type theory
- Took substantial Anthropic team effort

**Cost Analysis:**
- AnTT development: Estimated 1-2 person-years
- Maintenance: Ongoing burden
- Documentation: Custom syntax, learning curve

**Alternative (Lean 4):**
- Mature, documented, supported
- 230,000 theorems in Mathlib (Rattle uses these!)
- Large community, tutorials, examples
- Zero development cost

**Impact on babel-js:**
❌ **Do NOT build custom proof assistant**
✅ **Use Lean 4 as originally planned**

**Effort Savings:** 1-2 person-years + ongoing maintenance

### 4. Proof-to-Code Ratio Can Be Better Than Expected

**Rattle's Ratios:**
- Backend passes: ~1:1
- Standard library: ~0.3:1
- Overall project: **~0.6:1**
- CompCert comparison: 2:1

**Success Factors:**
1. **Good automation** - Borrow checker discharges 70% of proofs
2. **Modular proofs** - Each function independent
3. **Separation logic** - Local reasoning scales
4. **Tactics** - Linear arithmetic (omega), rewrites

**Impact on babel-js:**
✅ **Target 0.5-1.0:1 proof-to-code ratio**
- Phase 0 achieved 0.4:1 (validation!)
- JavaScript has simpler ownership than Rust
- Lean 4 automation comparable to AnTT

**Realistic Estimate:**
- Core IR: 400 LOC → 200-400 LOC proofs
- Backend: 10,000 LOC → 5,000-10,000 LOC proofs
- **Total: Manageable for 36-month timeline**

### 5. Backend Verification at O3 Level Is Achievable

**Rattle's Backend:**
- **~20 verified optimization passes**
- Competitive with LLVM O3
- All optimizations proved correct
- Self-hosting compiler

**Verification Approach:**
- Simulation proofs (CompCert-style)
- Per-pass verification
- Compose via transitivity
- Translation validation for register allocation

**Impact on babel-js:**
⚠️ **Adjust optimization expectations**
- Original plan: "O1-O2 level optimizations"
- Rattle proves: **O3 is achievable**
- BUT: Most work (8-15 months estimated for backend)

**Recommendation:**
- Phase 0-2: No optimization (correctness only)
- Phase 3: Basic optimization (constant folding, DCE)
- Phase 4+: Aggressive optimization (if time permits)

### 6. Translation Validation vs Full Verification

**Rattle's Approach:**
- Most passes: **Full verification** (simulation proofs)
- Register allocation: **Translation validation** (per-function checking)

**R2C2 Reference (Related Work):**
- Per-translation validation at LLVM IR
- **$2.91 per translation** (486/519 proved)
- SMT-based checking

**Impact on babel-js:**
✅ **Hybrid strategy recommended**

| Component | Approach | Effort |
|-----------|----------|--------|
| Core IR semantics | Full verification | High (1-2PM) |
| IR → IR passes | Full verification | High (6-12PM) |
| LLVM IR lowering | Full verification | High (3-6PM) |
| C++/C# backend | **Translation validation** | Low (1-2PM) |

**Key Insight:** JavaScript → C++/C# backend can use R2C2-style validation
- Much cheaper than full verification
- Sufficient for practical guarantees
- Focus verification effort on IR semantics

### 7. Bootstrap Complexity Is Significant

**Rattle's Bootstrap:**
- **5 stages, 4-6 hours total**
- Stage 1: AnTT runs reference compiler (slow)
- Stages 2-5: Progressive optimization
- Byte-for-byte reproducibility check

**Complexity:**
- Reference compiler in AnTT: ~5,000 LOC
- Bootstrap backend: Separate verified implementation
- Shell scripts: Orchestration logic
- Incremental builds: Complex caching

**Impact on babel-js:**
⚠️ **Do NOT plan for self-hosting initially**
- babel-js ≠ Rattle (not a systems language)
- Self-hosting adds 3-6 months
- Not required for verification goals

**Recommendation:**
- Compiler written in Rust/TypeScript (practical)
- Proofs in Lean 4 (separate)
- No self-hosting requirement

**Effort Savings:** 3-6 months

### 8. x86 Model Validation, Not Verification

**Rattle's x86 Model:**
- **689 Lean files** (complete x86-64-v3)
- **Tested, NOT proven** to match real hardware
- Differential fuzzing, runs real software
- Known bugs and limitations documented

**Validation Strategy:**
- Runs Linux kernel, GCC, Python, Java, Doom
- Litmus tests for memory model
- Heavy fuzzing on real CPUs
- Claude AI red-teaming

**Impact on babel-js:**
✅ **Target LLVM IR, not x86 directly**
- Use **Vellvm** (LLVM formal semantics in Coq/Lean)
- LLVM's responsibility to generate correct x86
- Much simpler than x86-level verification

**Effort Savings:** 12-24 months (avoided)

### 9. Contract-Based Verification Scales

**Rattle's Contracts:**
```rattle
pub fn binary_search<T>(arr: &[T], target: &T) -> Option<usize>
    requires { specs.IsSorted arr.now }
    ensures {
        elim result [
          | Some i ↦ (i < length arr.now) × (index arr.now i ≡ target.now)
          | None ↦ ∀(i : Fin (length arr.now)). ¬(index arr.now i ≡ target.now)
        ]
    }
```

**Scale Evidence:**
- Verified zlib: 500-line spec, 3 implementations
- Verified ray tracer: Physics → SIMD proofs
- Standard library: Every public function has contracts

**Impact on babel-js:**
✅ **Plan for contract-based verification from start**
- Each Core IR function: requires/ensures
- Compose via function calls
- Modular reasoning essential

**Example for babel-js:**
```lean
def eval_add (e1 e2 : Expr) : Option Value :=
  match eval e1, eval e2 with
  | some (Num n1), some (Num n2) => some (Num (n1 + n2))
  | _, _ => none

theorem eval_add_correct :
  eval (Add e1 e2) = eval_add (eval e1) (eval e2) := by
  -- Proof here
```

### 10. AI-Assisted Verification Is Practical

**Rattle Context:**
- Developed pre-2026 (limited AI assistance)
- 0.6:1 proof-to-code ratio achieved manually

**SafeJIT Comparison (2024):**
- **502,000 LOC Lean in 4 weeks** with Claude AI
- 74:1 proof-to-code ratio
- Heavy AI assistance

**Impact on babel-js:**
✅ **Plan for significant AI assistance**
- Modern AI (Claude, GPT-4) can write Lean proofs
- Interactive proof development
- Proof repair when definitions change

**Revised Timeline:**
- Original: 36 months (2.5-3.5 FTE)
- With AI: **18-30 months** (30-50% reduction realistic)

## Actionable Recommendations

### Immediate Actions (Month 0-3)

1. ✅ **Confirm Lean 4 as proof assistant** (not custom)
2. ✅ **Adopt "trust frontend" strategy** (verify backend only)
3. ✅ **Target LLVM IR via Vellvm** (not x86 directly)
4. ✅ **Continue Core IR design** (keep under 500 LOC semantics)
5. ✅ **Study CompCert simulation proofs** (backend methodology)

### Phase 1 (Month 3-9) - Functions and Closures

1. **Extend Core IR** with functions and closures
2. **Write formal semantics** in Lean 4 (~100 LOC addition)
3. **Implement in Rust** with tests
4. **Begin backend proofs** (Core IR → LLVM IR)
5. **Use AI assistance** for proof generation

**Expected Effort:** 4-8 months (down from 6 months with AI)

### Phase 2 (Month 9-18) - Arrays and Objects

1. **Extend Core IR** with heap-allocated structures
2. **Model memory** explicitly (like Rattle's MIR)
3. **Prove memory safety** (no use-after-free, etc.)
4. **Implement GC or ref-counting** (trust initially)
5. **Continue backend verification**

**Expected Effort:** 6-12 months

### Phase 3-5 (Month 18-30) - Full JavaScript Subset

1. **Add remaining features** (loops, exceptions, etc.)
2. **Complete backend verification** (simulation proofs)
3. **C++/C# backend** (translation validation, not full verification)
4. **End-to-end testing** on real programs
5. **Documentation** and case studies

**Expected Effort:** 12 months

## Risk Mitigation

### Risk 1: JavaScript Semantics Too Complex

**Evidence from Rattle:**
- Rust semantics (ownership, lifetimes) are VERY complex
- Rattle verified it successfully
- JavaScript prototype chain/coercion simpler than Rust ownership

**Mitigation:**
- Use **typed JavaScript subset** (already planned)
- Restrict to ES5 or ES6 core features
- Document unsupported features clearly

**Confidence:** High (JavaScript subset is tractable)

### Risk 2: Proof Burden Too Large

**Evidence from Rattle:**
- 0.6:1 proof-to-code ratio achieved
- 70% of proofs automatic
- Phase 0 achieved 0.4:1

**Mitigation:**
- Focus on backend (frontend trusted)
- Use translation validation for C++/C# backend
- Leverage AI for proof development

**Confidence:** High (proven achievable)

### Risk 3: Timeline Too Ambitious

**Evidence from Rattle:**
- ~3+ years for Anthropic team
- Comparable scope to babel-js

**Mitigation:**
- 30-month timeline realistic with AI
- Phase 0 complete validates approach
- Incremental delivery (phase by phase)

**Confidence:** Medium-High (depends on AI effectiveness)

### Risk 4: Tool Chain Complexity

**Evidence from Rattle:**
- Bazel build system
- Custom AnTT proof assistant
- Complex bootstrap

**Mitigation:**
- Use standard tools (Cargo, Lean 4)
- No self-hosting requirement
- Simpler build system

**Confidence:** High (we avoid Rattle's complexity)

## Technical Architecture (Revised)

### Recommended Stack

```
JavaScript Source (Typed Subset)
    ↓ [Trust - well-tested parser]
Core IR (Lean 4 formal semantics)
    ↓ [VERIFY - Main effort here]
LLVM IR (Vellvm semantics)
    ↓ [LLVM's responsibility]
Native Code (x86/ARM)
    ↓ [Translation Validation]
C++ / C# Source
```

### Proof Strategy

| Component | Verification | Effort | Priority |
|-----------|-------------|--------|----------|
| **Core IR semantics** | Full (Lean 4) | High (2-4 PM) | P0 ✅ |
| **Core IR → LLVM IR** | Simulation proofs | Very High (8-15 PM) | P0 |
| **LLVM IR → Native** | LLVM's compiler | Zero | N/A |
| **Native → C++/C#** | Translation validation | Low (1-2 PM) | P1 |
| **JavaScript → Core IR** | Trust initially | Zero | P2 (later) |

**Total Estimated Effort:** 11-21 person-months (core verification)
**With AI Assistance:** 8-15 person-months realistic

### Proof Automation Strategy

**Automatic (70% target):**
- Memory safety (ownership, no use-after-free)
- Type preservation
- Simple arithmetic properties
- Control flow correctness

**Interactive (20% target):**
- Optimization correctness
- Complex invariants
- Algorithm properties

**Manual (10% target):**
- Novel algorithms
- Complex functional correctness
- Cross-cutting concerns

## Comparison: Original Plan vs Rattle-Informed Plan

| Aspect | Original Plan | Rattle-Informed | Change |
|--------|--------------|-----------------|--------|
| **Proof Assistant** | Lean 4 | ✅ Lean 4 | No change |
| **Frontend** | Verify parser | ❌ Trust parser | -6 months |
| **Backend Target** | LLVM IR | ✅ LLVM IR | No change |
| **Backend Verification** | Yes | ✅ Yes (focus) | +emphasis |
| **Optimization Level** | O1-O2 | O1 initially | Realistic |
| **C++/C# Backend** | Verify | ✅ Trans. validation | -3 months |
| **Self-hosting** | No | ✅ No | No change |
| **Custom Proof Tool** | No | ✅ No | No change |
| **Total Timeline** | 36 months | **18-30 months** | -20-50% |
| **AI Assistance** | Hoped for | ✅ Plan for it | Explicit |

## Success Metrics

### Phase 0 (Complete) ✅
- [x] Core IR design
- [x] Formal semantics (~300 LOC)
- [x] Constant folding verified (100%)
- [x] DCE partially verified (90%)
- [x] Proof-to-code: 0.4:1

### Phase 1 (Target: Month 9)
- [ ] Functions and closures in Core IR
- [ ] Formal semantics extended (~400 LOC total)
- [ ] All Phase 1 optimizations verified
- [ ] Proof-to-code: <1:1

### Phase 2 (Target: Month 18)
- [ ] Arrays and objects in Core IR
- [ ] Memory model explicit
- [ ] Memory safety proofs complete
- [ ] Backend 50% complete

### Phase 3-5 (Target: Month 30)
- [ ] Full JavaScript subset
- [ ] Backend 100% verified
- [ ] C++/C# translation validation working
- [ ] End-to-end: JavaScript → Native code verified

## Conclusion

**Rattle proves formal verification of systems compilers IS ACHIEVABLE at scale.**

Key insights:
1. **Separate frontend trust** - Practical and proven
2. **Small IR with formal semantics** - Essential foundation
3. **Use existing tools** - Don't build custom proof assistant
4. **Proof-to-code <1:1** - Achievable with automation
5. **Target LLVM IR** - Avoid x86 complexity
6. **Translation validation** - Sufficient for C++/C# backend
7. **No self-hosting needed** - Unnecessary complexity
8. **AI assistance** - Game-changer for timelines

**Revised babel-js estimate: 18-30 months with AI assistance**

This is **achievable** and **practical**. Phase 0 validates our approach. Rattle provides the roadmap.

---

**Documents Generated:**
1. `rattle-deep-investigation.md` (520 lines) - Overview and architecture
2. `rattle-technical-deep-dive.md` (600+ lines) - Detailed technical analysis
3. `rattle-key-learnings.md` (this document) - Actionable insights

**Next Steps:**
1. Begin Phase 1 implementation
2. Set up Lean 4 development environment
3. Start Core IR → LLVM IR simulation proofs
4. Establish AI-assisted proof workflow
