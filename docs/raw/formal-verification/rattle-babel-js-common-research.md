# Rattle-to-babel-js: Common Research and Direct Applications

**Analysis Date:** 2026-12-20  
**Scope:** Identify specific Rattle techniques applicable to babel-js JavaScript compiler

## Overview

Both projects share the same fundamental architecture:
- **Rattle:** Rust-like → MIR → x86 (via verified backend)
- **babel-js:** JavaScript → Core IR → LLVM IR → C++/C# (target: verified backend)

This document identifies **specific, actionable techniques** from Rattle that babel-js can directly adopt.

---

## Part 1: IR Design Commonalities

### 1.1 Small, Explicitly-Typed IR

**Rattle's MIR Design:**
- ~400 LOC formal semantics
- Explicitly typed at every step
- Places (memory locations) + Rvalues (expressions)
- Explicit drop flags and control flow

**babel-js Core IR (Current):**
```lean
-- From Complete.lean
inductive Expr where
  | NumLit : Float → Expr
  | BoolLit : Bool → Expr
  | Var : String → Expr
  | Add : Expr → Expr → Expr
  | Eq : Expr → Expr → Expr
  | Ite : Expr → Expr → Expr → Expr  -- if-then-else

inductive Stmt where
  | Assign : String → Expr → Stmt
  | Seq : Stmt → Stmt → Stmt
  | If : Expr → Stmt → Stmt → Stmt
  | Skip : Stmt
```

**Current Status:** ~300 LOC (Phase 0)  
**Target:** ~400-500 LOC (after Phase 1-2)

**Common Ground:** ✅ Both use small, explicit IR  
**Direct Application:** Keep Core IR under 500 LOC as features added

### 1.2 Interaction Tree Semantics

**Rattle's Approach:**
```antt
-- Explicit effects
data Effect : Type where
  Call : FnId → List Value → Effect
  Read : Place → Effect
  Write : Place → Value → Effect
  Alloc : Size → Align → Effect
  
-- Nondeterminism via choice
data Tree (A : Type) : Type where
  Ret : A → Tree A
  Choice : Tree A → Tree A → Tree A
  Step : Effect → (Result → Tree A) → Tree A
```

**babel-js Current:**
```lean
-- From Complete.lean
def eval (env : Env) : Expr → Option Value
  | Expr.NumLit n => some (Value.Num n)
  | Expr.BoolLit b => some (Value.Bool b)
  | Expr.Var x => env.find? x
  | Expr.Add e1 e2 => do
      let v1 ← eval env e1
      let v2 ← eval env e2
      Value.add v1 v2
```

**Gap:** babel-js uses direct operational semantics, not interaction trees

**Recommendation:**
- **Phase 0-1:** Keep current approach (simpler for small IR)
- **Phase 2+:** Consider interaction trees when adding:
  - Heap allocation (nondeterminism in addresses)
  - Concurrency (thread scheduling)
  - I/O effects

**Why Not Now:** Interaction trees add complexity; only needed for nondeterministic effects

---

## Part 2: Verification Strategy

### 2.1 Separation of Concerns: Frontend vs Backend

**Rattle's Strategy:**

| Component | Status | Effort |
|-----------|--------|--------|
| Parser (source → AST) | Trusted | 0 (use existing) |
| Type checker | Trusted | 0 (test heavily) |
| Lowering (AST → MIR) | Trusted | 0 (most critical bug surface) |
| Backend (MIR → x86) | **Verified** | High (8-15 PM) |

**babel-js Current Plan:**

| Component | Status | Plan |
|-----------|--------|------|
| Parser (JS → AST) | Trust | Use existing parser (Acorn/Babel) |
| Type checker | Trust/Simple | Typed JS subset checker |
| Lowering (AST → Core IR) | Trust initially | Test-driven |
| Backend (Core IR → LLVM IR) | **VERIFY THIS** | Main effort |
| LLVM IR → Native | LLVM's job | 0 |
| Native → C++/C# | Translation validation | Low (1-2 PM) |

**Common Ground:** ✅ Both trust frontend, verify backend

**Direct Application:**
```rust
// babel-js should structure as:

// Phase 0: Trusted pipeline (working now)
JavaScript → Core IR → Rust interpreter

// Phase 1-2: Add verification
Core IR (Lean semantics) → LLVM IR (Vellvm semantics)
  ↑ VERIFY THIS TRANSFORMATION

// Phase 3+: Optional
Core IR ← JavaScript (verify lowering later if needed)
```

### 2.2 Contract-Based Specification

**Rattle's Contracts:**
```rattle
pub fn push(&mut self, value: T)
    requires { length self.old < capacity self.old }
    ensures { 
        length self.new ≡ length self.old + 1
        × last self.new ≡ value
        × prefix self.new (length self.old) ≡ self.old
    }
```

**babel-js Current (Phase 0):**
```lean
-- From Complete.lean
theorem constFold_correct (e : Expr) : 
  eval env (constFold e) = eval env e := by
  induction e with
  | NumLit n => rfl
  | BoolLit b => rfl
  | Var x => rfl
  | Add e1 e2 ih1 ih2 => 
      simp [constFold, eval]
      cases eval env e1 <;> cases eval env e2 <;> simp [ih1, ih2]
```

**Direct Application for babel-js:**

```lean
-- Phase 1: Add function contracts
def evalCall (f : FnId) (args : List Value) : Option Value :=
  -- implementation

theorem evalCall_correct (f : FnId) (args : List Value) :
  evalCall f args = spec.semantics f args := by
  -- proof

-- Phase 2: Add heap contracts  
def heapAlloc (h : Heap) (size : Nat) : Heap × Ptr :=
  -- implementation
  
theorem heapAlloc_correct (h : Heap) (size : Nat) :
  let (h', p) := heapAlloc h size
  h'.valid p ∧ h'.size p = size ∧ fresh h p := by
  -- proof
```

**Key Insight:** Each Core IR operation gets a theorem

---

## Part 3: Proof Automation Techniques

### 3.1 Automatic Discharge via Type System

**Rattle's Borrow Checker:**
- Discharges **70% of proofs automatically**
- Ownership, lifetime, aliasing all automatic
- Only complex functional correctness needs manual proofs

**How It Works:**
1. Borrow checker generates ownership proofs
2. These become proof obligations
3. Compiler discharges routine ones via tactics
4. Only algorithmic properties need manual proofs

**babel-js Equivalent:**

JavaScript has simpler ownership than Rust, so we can automate even more:

```lean
-- Automatic: Type preservation
theorem eval_preserves_type (e : Expr) (τ : Type) :
  hasType e τ → ∃ v, eval e = some v ∧ hasType v τ := by
  intro h
  induction h <;> simp [eval] <;> constructor <;> assumption
  -- Lean can often auto-prove this

-- Automatic: Memory safety (no Rust-style borrow complexity)
theorem array_access_safe (arr : Array) (i : Nat) :
  i < arr.length → ∃ v, arr.get i = some v := by
  intro h
  exact arr.get_valid h
  -- Automatic from array invariants

-- Manual: Algorithm correctness
theorem binary_search_correct (arr : Array) (target : Value) :
  sorted arr → 
  match binarySearch arr target with
  | some i => arr.get i = some target
  | none => ∀ i, arr.get i ≠ some target := by
  -- Needs induction, manual proof
```

**Target Automation:**
- 80% automatic (better than Rattle's 70%)
- 15% interactive (Lean tactics)
- 5% manual (complex algorithms)

### 3.2 Proof Modularity

**Rattle's Approach:**

Each function proved independently:
```
function1-needs : { args, callees } → goal
function1-proof : function1-needs

function2-needs : { args, callees } → goal  
function2-proof : function2-needs
```

**babel-js Current (Phase 0):**

Already modular! ✅

```lean
-- From Complete.lean
theorem constFold_correct (e : Expr) : 
  eval env (constFold e) = eval env e := by
  -- Independent proof

theorem dce_preserves_semantics (s : Stmt) :
  exec env (dce s) = exec env s := by
  -- Independent proof
```

**Direct Application:** Continue this pattern

```lean
-- Phase 1: Each pass gets own theorem
theorem inline_correct (p : Program) :
  semantics (inline p) = semantics p := by
  -- proof

theorem optimize_correct (p : Program) :
  semantics (optimize p) = semantics p := by
  -- compose inline_correct + constFold_correct + ...
```

---

## Part 4: Backend Code Generation

### 4.1 Baseline Backend (Rattle's Quick Backend)

**Purpose:** Fast compilation, minimal optimization, fully verified

**Rattle's Baseline:**
- Linear scan register allocation
- No optimization passes
- Simple instruction selection
- Used for bootstrap stage 1

**babel-js Equivalent:**

```
Core IR → LLVM IR (baseline)
  - Direct translation
  - No optimization
  - Straightforward instruction mapping
  - Target: 100% verified

Example:
  Core IR: x = a + b
  LLVM IR: %x = add i64 %a, %b
  
Proof: Simulation relation
  ∀ Core IR execution → ∃ LLVM IR execution with same result
```

**Implementation Strategy:**

```rust
// sources/src/backend/baseline.rs
pub fn lower_expr(expr: &Expr) -> LLVMValue {
    match expr {
        Expr::NumLit(n) => llvm::const_float(*n),
        Expr::Var(x) => llvm::load(x),
        Expr::Add(e1, e2) => {
            let v1 = lower_expr(e1);
            let v2 = lower_expr(e2);
            llvm::add(v1, v2)
        }
        // ... direct mapping
    }
}
```

**Lean Proof:**

```lean
-- Prove: lower_expr semantics match
theorem lower_expr_correct (e : Expr) (env : Env) :
  llvm.eval (lower_expr e) llvm_env = 
  coreir.eval e core_env := by
  induction e <;> simp [lower_expr, llvm.eval, coreir.eval]
  -- Straightforward structural induction
```

### 4.2 Optimizing Backend (Rattle's O3)

**Rattle's Optimizing Backend:**
- 20+ verified passes
- Inlining, CSE, DCE, loop optimization
- Vectorization (SIMD)
- All passes have simulation proofs

**babel-js Phased Approach:**

**Phase 0-2:** No optimization (correctness first)  
**Phase 3:** Basic optimization
- Constant folding ✅ (already done)
- Dead code elimination ✅ (90% done)
- Copy propagation (similar to constant folding)

**Phase 4+:** Advanced optimization (if time permits)
- Inlining (needs alias analysis)
- Common subexpression elimination
- Loop invariant code motion

**Key Decision:** Don't attempt O3-level optimization initially
- Rattle spent 8-15 person-months on this
- Not required for JavaScript semantics
- Focus on correctness first

---

## Part 5: Memory Model

### 5.1 Rattle's Memory Model

**Core Concepts:**
```antt
-- Abstract memory
Memory : Type := Address → Option Value

-- Provenance (pointer tracking)
Pointer : Type := Address × Provenance

-- Operations
alloc : Memory → Size → (Memory × Pointer)
free : Memory → Pointer → Memory
load : Memory → Pointer → Option Value
store : Memory → Pointer → Value → Memory

-- Safety invariants
theorem no_use_after_free :
  freed m p → load m p = none

theorem no_double_free :
  freed m p → free m p = m  -- noop
```

**babel-js Current:** No explicit memory model (Phase 0)

**When Needed:** Phase 2 (arrays and objects)

**Recommended Approach:**

```lean
-- Phase 2: Simple heap model
structure Heap where
  blocks : Map Ptr Block
  next : Nat  -- next fresh pointer

def alloc (h : Heap) (size : Nat) : Heap × Ptr :=
  let p := Ptr.mk h.next
  let b := Block.mk size (Array.mkArray size default)
  ({ blocks := h.blocks.insert p b, next := h.next + 1 }, p)

theorem alloc_fresh (h : Heap) (size : Nat) :
  let (h', p) := alloc h size
  h.blocks.find? p = none := by
  simp [alloc]
  
-- Much simpler than Rattle's (no ownership tracking needed for GC'd language)
```

**Key Difference:** 
- Rattle: Manual memory (ownership, lifetimes, borrow checking)
- JavaScript: GC'd (much simpler memory model needed)

### 5.2 Weak Memory Models

**Rattle's x86-TSO:**
- Store buffers per thread
- SC atomics globally ordered
- Acquire-release synchronization

**babel-js:** **NOT NEEDED**
- JavaScript semantics are sequential
- C++ backend handles concurrency
- Out of scope for verification

**Recommendation:** Skip weak memory model entirely

---

## Part 6: Testing and Validation

### 6.1 Rattle's Testing Strategy

**Three Levels:**
1. **Unit tests** - Each pass independently
2. **Integration tests** - Full pipeline
3. **Validation** - Run real software (Linux, GCC, etc.)

**babel-js Current:**

```rust
// From sources/src/phase0/core_ir.rs
#[cfg(test)]
mod tests {
    #[test]
    fn test_const_fold() {
        // Unit test for constant folding
    }
    
    #[test]
    fn test_dce() {
        // Unit test for DCE
    }
}
```

**Recommended Expansion:**

```rust
// Phase 1: Add integration tests
#[test]
fn test_full_pipeline() {
    let js = "function f(x) { return x + 1; }";
    let ir = parse_and_lower(js);
    let llvm = backend::lower(ir);
    let result = llvm.run(&[42]);
    assert_eq!(result, 43);
}

// Phase 2: Property-based testing
#[test]
fn prop_optimization_preserves_semantics() {
    proptest!(|(expr: Expr)| {
        let original = eval(expr.clone());
        let optimized = eval(optimize(expr));
        assert_eq!(original, optimized);
    });
}

// Phase 3: Differential testing
#[test]
fn diff_test_against_node() {
    let program = "...";
    let our_result = run_in_babel_js(program);
    let node_result = run_in_node(program);
    assert_eq!(our_result, node_result);
}
```

### 6.2 Fuzzing and Red-Teaming

**Rattle's Approach:**
- Differential fuzzing (model vs real CPU)
- Claude AI red-teaming
- Found bugs in model and compiler

**babel-js Application:**

```rust
// Use cargo-fuzz for IR fuzzing
#[cfg(fuzzing)]
pub fn fuzz_target(data: &[u8]) {
    if let Ok(expr) = Expr::from_bytes(data) {
        // Test that optimization preserves semantics
        let original = eval(expr.clone());
        let optimized = eval(optimize(expr));
        assert_eq!(original, optimized);
        
        // Test that backend produces same result
        let llvm_result = backend::eval(expr);
        assert_eq!(original, llvm_result);
    }
}
```

---

## Part 7: Practical Implementation Steps

### 7.1 Immediate Next Steps (Month 0-3)

**From Rattle Analysis:**

1. **Set up Vellvm integration**
   ```bash
   # Install Coq (Vellvm is in Coq)
   # or use Lean port if available
   git clone https://github.com/vellvm/vellvm
   ```

2. **Define LLVM IR subset**
   - Which LLVM instructions needed?
   - Rattle uses: add, sub, mul, load, store, br, ret, call
   - Start with same subset

3. **Write lowering pass**
   ```rust
   // sources/src/backend/llvm_lower.rs
   pub fn lower_to_llvm(ir: &CoreIR) -> LLVM {
       // Direct translation, no optimization
   }
   ```

4. **Begin simulation proof**
   ```lean
   -- Prove one instruction at a time
   theorem lower_add_correct (e1 e2 : Expr) :
     llvm.eval (lower (Add e1 e2)) = coreir.eval (Add e1 e2) := by
     -- proof
   ```

### 7.2 Phase 1: Functions and Closures (Month 3-9)

**What Rattle Does:**
- Functions as first-class values
- Closure conversion pass (transforms closures → explicit environment passing)
- Verified closure conversion

**babel-js Approach:**

```lean
-- Extend Core IR
inductive Expr where
  | ...existing...
  | Lam : String → Expr → Expr  -- λx. e
  | App : Expr → Expr → Expr     -- function application
  
-- Closure conversion (transform before lowering)
def closureConvert (e : Expr) : Expr :=
  -- Convert free variables to explicit environment
  
theorem closureConvert_correct (e : Expr) :
  eval (closureConvert e) = eval e := by
  -- Prove transformation preserves semantics
```

**Key Insight from Rattle:** Prove each transformation separately, then compose

### 7.3 Phase 2: Arrays and Objects (Month 9-18)

**What Rattle Does:**
- Heap-allocated structures
- Explicit allocation in MIR
- Ownership tracking (complex!)

**babel-js Simpler:**

```lean
-- Add heap operations
structure HeapValue where
  tag : Tag  -- Array | Object
  fields : List Value
  
def eval (env : Env) (heap : Heap) : Expr → Option (Value × Heap)
  | Expr.NewArray size => 
      let (h', ptr) := heap.alloc size
      some (Value.Ptr ptr, h')
  | Expr.ArrayGet arr idx =>
      heap.load arr idx  -- with bounds checking
  | ...
  
-- Simpler than Rattle (no ownership to track)
```

---

## Part 8: Specific Code Patterns to Adopt

### 8.1 Proof Structure Pattern

**From Rattle:**

```antt
-- Pattern: One theorem per pass
theorem pass_correct (input : IR) :
  semantics (pass input) = semantics input := by
  -- proof

-- Pattern: Compose theorems
theorem pipeline_correct (input : IR) :
  semantics (pass3 (pass2 (pass1 input))) = semantics input := by
  rw [pass1_correct, pass2_correct, pass3_correct]
```

**Apply to babel-js:**

```lean
-- sources/proofs/Pipeline.lean
theorem constFold_correct : 
  ∀ e, eval (constFold e) = eval e := ...

theorem dce_correct :
  ∀ s, exec (dce s) = exec s := ...

theorem optimize_correct :
  ∀ p, semantics (optimize p) = semantics p := by
  intro p
  unfold optimize
  rw [constFold_correct, dce_correct]
  -- Automatic composition!
```

### 8.2 Test Structure Pattern

**From Rattle:**

```rust
// tests/examples/*/tests/src/main.rt
#[test]
fn test_specific_case() {
    let result = run_program(...);
    assert_eq!(result, expected);
}
```

**Apply to babel-js:**

```rust
// sources/src/phase1/tests.rs
#[test]
fn test_function_call() {
    let program = "
        function add(x, y) { return x + y; }
        add(2, 3)
    ";
    assert_eq!(run(program), Ok(Value::Num(5.0)));
}

#[test]
fn test_closure() {
    let program = "
        function makeAdder(x) {
            return function(y) { return x + y; };
        }
        let add5 = makeAdder(5);
        add5(3)
    ";
    assert_eq!(run(program), Ok(Value::Num(8.0)));
}
```

### 8.3 Documentation Pattern

**From Rattle:**

Every component has:
1. README.md explaining purpose
2. Examples in comments
3. References to papers/techniques
4. Known limitations section

**Apply to babel-js:**

```markdown
# sources/src/backend/README.md

## Purpose
Lower Core IR to LLVM IR with verified correctness.

## Approach
Follows CompCert-style simulation proofs:
- Forward simulation: Core IR step → LLVM IR steps
- Preservation: observational equivalence

## References
- Leroy, "Formal verification of a realistic compiler" (CACM 2009)
- Zhao et al., "Vellvm" (PLDI 2012)

## Limitations
- No optimization in baseline backend
- Assumes LLVM correctness
- C++/C# output uses translation validation
```

---

## Part 9: Effort Estimates (Informed by Rattle)

### 9.1 LOC Estimates

| Component | babel-js Target | Rattle Actual | Notes |
|-----------|----------------|---------------|-------|
| **Core IR semantics** | 400-500 LOC | ~400 LOC | ✅ On track |
| **Backend (Rust)** | 10,000 LOC | ~50,000 LOC | Simpler (no ownership) |
| **Proofs (Lean)** | 5,000-10,000 LOC | ~30,000 LOC | 0.5-1.0:1 ratio |
| **Tests** | 5,000 LOC | ~20,000 LOC | Comprehensive |
| **Total** | 20,000-25,000 LOC | ~100,000 LOC | Smaller scope |

### 9.2 Timeline Validation

**Rattle:** ~3 years (Anthropic team)  
**babel-js original:** 36 months  
**babel-js revised:** 18-30 months with AI

**Breakdown:**

| Phase | babel-js | Rattle Equivalent | Confidence |
|-------|----------|-------------------|------------|
| Phase 0 | ✅ Done | Stage 1 bootstrap | High |
| Phase 1 | 4-8 months | Functions in MIR | High (simpler than Rust) |
| Phase 2 | 6-12 months | Heap + arrays | Medium (GC simpler) |
| Backend | 8-15 months | Backend verification | Medium (LLVM easier than x86) |
| **Total** | **18-35 months** | **36+ months** | **Achievable** |

---

## Part 10: Critical Decision Points

### Decision 1: Lean vs Coq (for Vellvm)

**Options:**
1. Use Vellvm in Coq (original)
2. Use Lean port of Vellvm (if exists)
3. Define own LLVM IR subset in Lean

**Recommendation:** Option 3 (define own subset)
- Rattle defined own x86 subset (didn't use existing models)
- More control, simpler proofs
- Can reference Vellvm for semantics
- Estimated effort: 2-4 months

### Decision 2: Translation Validation vs Full Verification (C++/C# Backend)

**Options:**
1. Full verification: LLVM IR → C++ proofs
2. Translation validation: SMT checking per output
3. Trust C++ backend

**Recommendation:** Option 2 (translation validation)
- Rattle fully verifies to x86 (but that's their goal)
- R2C2 proves translation validation works ($2.91/translation)
- Much cheaper than full verification
- Sufficient guarantees for practical use

### Decision 3: Self-Hosting?

**Options:**
1. Self-host (compiler in verified language)
2. External implementation (Rust/TypeScript)

**Recommendation:** Option 2 (external)
- Rattle self-hosts (4-6 hour bootstrap)
- Not required for verification goals
- Adds 3-6 months complexity
- babel-js is not a systems language

---

## Summary: Actionable Items

### Adopt From Rattle ✅

1. **Trust frontend, verify backend** - Saves 6-12 months
2. **Small IR (< 500 LOC semantics)** - On track
3. **Modular proofs** - Already doing
4. **Contract-based verification** - Extend to all passes
5. **Baseline backend first** - No optimization initially
6. **Comprehensive testing** - Add fuzzing, diff testing
7. **Clear documentation** - Follow Rattle's pattern

### Avoid From Rattle ❌

1. **Custom proof assistant** - Use Lean 4
2. **x86-level verification** - Target LLVM IR
3. **Full C++/C# verification** - Use translation validation
4. **Self-hosting** - Unnecessary complexity
5. **Weak memory models** - Out of scope
6. **O3 optimization initially** - Correctness first

### Next Concrete Steps

**Week 1-2:**
- [ ] Study Vellvm LLVM IR semantics
- [ ] Define LLVM IR subset for babel-js
- [ ] Write first lowering rules (Core IR → LLVM IR)

**Month 1-3:**
- [ ] Implement baseline backend in Rust
- [ ] Begin simulation proofs in Lean
- [ ] Set up comprehensive test suite

**Month 3-9 (Phase 1):**
- [ ] Extend Core IR with functions/closures
- [ ] Prove closure conversion correct
- [ ] Complete basic backend verification

---

**Files Referenced:**
- Rattle: 50+ README files, semantics definitions, backend code
- babel-js: Phase 0 implementation, verification plan docs
- Cross-analysis: Architecture alignment confirmed

**Conclusion:** Rattle validates our approach and provides concrete implementation roadmap. The 18-30 month timeline is **realistic and achievable** with the strategies identified.
