# Verification Strategy and Proof Architecture

**Date:** 2026-12-20  
**Based on:** CompCert, CakeML, SafeJIT, and R2C2 verification patterns

## Overview

This document describes how to mechanically verify the compiler pipeline using proof assistant techniques. The strategy combines **verified transformations** (machine-checked proofs) with **translation validation** (per-output checking).

## Verification Architecture

```
┌─────────────────────────────────────────────────────────────┐
│ Typed JavaScript Subset                                      │
│ (TypeScript strict mode + restrictions)                      │
└────────────────┬────────────────────────────────────────────┘
                 │ [PARSER - TRUSTED]
                 │ No verified JavaScript parser exists yet
                 ▼
┌─────────────────────────────────────────────────────────────┐
│ Core IR (Mechanised Semantics in Lean 4)                    │
│ • Small-step operational semantics                           │
│ • Type system with soundness proof                           │
│ • ~400 LOC semantics + 2,000 LOC proofs                      │
└────────────────┬────────────────────────────────────────────┘
                 │
        ┌────────┴────────┐
        │ VERIFIED PASSES │ (Machine-checked correctness)
        └────────┬────────┘
                 │
                 ├─→ Closure Conversion (CakeML pattern)
                 │   Theorem: ⟦closure_convert p⟧ = ⟦p⟧
                 │
                 ├─→ ANF Transformation (makes all subexpressions atomic)
                 │   Theorem: ⟦anf_transform p⟧ = ⟦p⟧
                 │
                 ├─→ Dead Code Elimination
                 │   Theorem: ⟦dce p⟧ = ⟦p⟧
                 │
                 └─→ Constant Folding
                     Theorem: ⟦const_fold p⟧ = ⟦p⟧
                 │
                 ▼
┌─────────────────────────────────────────────────────────────┐
│ Optimized Core IR                                            │
└────────────────┬────────────────────────────────────────────┘
                 │
        ┌────────┴────────────┐
        │ LLVM IR TRANSLATION │ (Per-function validation)
        └────────┬────────────┘
                 │
                 │ For each function f:
                 │ 1. Translate Core IR → LLVM IR
                 │ 2. Check refinement (Alive2-style SMT)
                 │ 3. If valid, accept; else reject
                 │
                 ▼
┌─────────────────────────────────────────────────────────────┐
│ LLVM IR (Vellvm 3.0 semantics available)                    │
└────────────────┬────────────────────────────────────────────┘
                 │ [LLVM OPTIMIZER - TRUSTED]
                 │ Could validate each opt with Alive2
                 ▼
┌─────────────────────────────────────────────────────────────┐
│ LLVM Backend → C++ or C#                                     │
│ [TRUSTED: Clang, MSVC, Roslyn]                               │
└─────────────────────────────────────────────────────────────┘
```

## Three Verification Layers

### Layer 1: Verified Transformations

**Technique:** Prove once, use forever

```lean
-- General pattern for verified pass
def pass (p : Program) : Program := ...

theorem pass_correct (p : Program) :
  well_typed p →
  ⟦pass p⟧ = ⟦p⟧
```

**Research basis:** CompCert (42,000 LOC Coq, ~90% of algorithms verified), CakeML (HOL4).

### Layer 2: Translation Validation

**Technique:** Check each output (untrusted compiler + verified checker)

```lean
-- For each source program p and compiled output c:
def validates (p : CoreIR.Program) (c : LLVM.Program) : Bool :=
  -- SMT-based equivalence check
  check_refinement p c

theorem validator_sound (p c : Program) :
  validates p c = true →
  refines c p
```

**Research basis:** R2C2 (Rocq, 486/519 C→Rust translations, $2.91/validation), Alive2 (101 LLVM bugs found).

### Layer 3: Certifying Compilation

**Technique:** Compiler emits proof certificate with output

```lean
-- Compiler generates proof that output refines input
structure Certificate where
  source : Program
  target : Program
  proof  : refines target source

-- Independent checker verifies certificate
def check_certificate (cert : Certificate) : Bool :=
  verify_proof cert.proof
```

**Research basis:** CompCert validated register allocation, DeCompCert (2026).

## Proof Techniques

### 1. Operational Semantics Preservation

**Pattern:** Define semantics for source and target, prove equivalence

```lean
-- Source semantics
inductive eval_source : Program → State → State → Prop

-- Target semantics  
inductive eval_target : Program → State → State → Prop

-- Preservation theorem
theorem transformation_correct (p : Program) :
  ∀ s s', eval_source p s s' → 
         eval_target (transform p) (lower_state s) (lower_state s')
```

### 2. Simulation Relations

**Pattern:** Define relation between source and target states

```lean
-- Forward simulation: source step → target steps
def forward_simulates (R : State → State → Prop) 
                      (src tgt : Program) : Prop :=
  ∀ s1 s2 t1,
    R s1 t1 →
    step_source src s1 s2 →
    ∃ t2, step_target_plus tgt t1 t2 ∧ R s2 t2

-- Backward simulation (for optimizations)
def backward_simulates (R : State → State → Prop)
                       (src tgt : Program) : Prop :=
  ∀ s1 t1 t2,
    R s1 t1 →
    step_target tgt t1 t2 →
    ∃ s2, step_source_plus src s1 s2 ∧ R s2 t2
```

**Research basis:** CompCert simulation proofs, CompCertM (POPL 2020).

### 3. Type Preservation

**Pattern:** Show transformation preserves types

```lean
theorem type_preservation (p : Program) :
  Γ ⊢ p : τ →
  Γ' ⊢ transform p : τ'
  where Γ' and τ' are related to Γ and τ
```

### 4. SMT-Based Equivalence

**Pattern:** Encode semantics in SMT, check equivalence

```smt2
; For Core IR expression e1 and LLVM expression e2
(declare-const e1_result Value)
(declare-const e2_result Value)

(assert (= e1_result (eval_core e1)))
(assert (= e2_result (eval_llvm e2)))
(assert (not (equivalent e1_result e2_result)))

(check-sat)
; If UNSAT, expressions are equivalent
; If SAT, found counterexample
```

**Research basis:** Alive2 (LLVM), VeriISLE (Cranelift), arm-tv (AArch64).

## Specific Pass Proofs

### Closure Conversion

**Transformation:** Convert nested functions to closed functions + environment

```lean
-- Before: function with free variable
fun outer(x: num): () → num =
  fun inner(): num = x + 1

-- After: closed functions + explicit environment
fun inner_closed(env: {x: num}): num =
  env.x + 1
  
fun outer_closed(x: num): closure =
  alloc_closure(inner_closed, {x: x})
```

**Proof strategy:**

```lean
-- Define environment relation
def env_related (env_nested : Env) (env_flat : Env × Heap) : Prop :=
  ∀ x, lookup env_nested x = lookup_with_heap env_flat x

-- Simulation theorem
theorem closure_convert_correct (p : Program) :
  forward_simulates env_related p (closure_convert p)
```

**Research basis:** CakeML closure conversion (ICFP 2016, HOL4).

### ANF Transformation

**Transformation:** Name all intermediate computations

```lean
-- Before: nested expressions
let result = f(g(x) + h(y))

-- After: A-normal form
let t1 = g(x)
let t2 = h(y)
let t3 = t1 + t2
let result = f(t3)
```

**Proof strategy:**

```lean
-- ANF evaluation flattens evaluation tree
theorem anf_correct (e : Expr) (env : Env) :
  eval env e = eval env (anf_transform e)
  
-- Proof by structural induction on e
-- Key: ANF introduces let-bindings that evaluate to same values
```

**Research basis:** Standard compiler technique, formalized in CakeML and CompCert.

### Dead Code Elimination

**Transformation:** Remove unused bindings

```lean
-- Before
let x = expensive_computation()
let y = x + 1
return y

-- After (if x unused elsewhere)
let y = (expensive_computation()) + 1
return y
```

**Proof strategy:**

```lean
-- Liveness analysis
def live_vars (s : Stmt) : Set String :=
  match s with
  | return v => {v}
  | let x e; rest => 
      if x ∈ live_vars rest
      then {x} ∪ free_vars e ∪ live_vars rest
      else live_vars rest

-- Correctness: removing dead code preserves live variables
theorem dce_correct (s : Stmt) :
  ∀ v ∈ live_vars s, eval s v = eval (dce s) v
```

**Research basis:** CompCert dead code elimination.

### Constant Folding

**Transformation:** Evaluate constant expressions at compile time

```lean
-- Before
let x = 2.0 + 3.0
let y = x * 10.0

-- After  
let x = 5.0
let y = 50.0
```

**Proof strategy:**

```lean
-- Constant propagation analysis
def const_props (s : Stmt) : String → Option Value :=
  ...

-- Correctness
theorem const_fold_correct (s : Stmt) :
  well_formed s →
  ⟦const_fold s⟧ = ⟦s⟧
  
-- Proof: folded constants evaluate to same values
-- Uses IEEE-754 arithmetic properties
```

**Research basis:** CompCert constant propagation, CakeML.

## LLVM IR Translation Validation

### Refinement Relation

```lean
-- LLVM value refines Core IR value
inductive refines_value : LLVM.Value → CoreIR.Value → Prop where
  | num : ∀ n, refines_value (LLVM.double n) (CoreIR.num n)
  | bool: ∀ b, refines_value (LLVM.i1 b) (CoreIR.bool b)
  | ptr : ∀ a1 a2, 
      heap_related a1 a2 →
      refines_value (LLVM.ptr a1) (CoreIR.ptr a2)

-- Function refinement
def refines_function (f_llvm : LLVM.Fun) (f_core : CoreIR.Fun) : Prop :=
  ∀ inputs,
    match eval_core f_core inputs, eval_llvm f_llvm (lower inputs) with
    | some v_core, some v_llvm => refines_value v_llvm v_core
    | none, none => True
    | _, _ => False
```

### Validation Algorithm

```lean
def validate_translation (f_core : CoreIR.Fun) (f_llvm : LLVM.Fun) : Bool :=
  -- 1. Symbolic execution of both functions
  let core_sym := symbolic_eval_core f_core
  let llvm_sym := symbolic_eval_llvm f_llvm
  
  -- 2. Check refinement with SMT
  let query := mk_refinement_query core_sym llvm_sym
  
  -- 3. Call Z3
  match z3_check query with
  | unsat => true      -- Refinement holds
  | sat model => 
      report_counterexample model
      false
  | unknown => false   -- Conservative: reject

-- Soundness theorem
theorem validator_sound (f_core f_llvm : Function) :
  validate_translation f_core f_llvm = true →
  refines_function f_llvm f_core
```

**Research basis:** R2C2 (23.3 min/$2.91 per validation), Alive2, Trivet (Lean).

## Garbage Collector Verification

### Graph Isomorphism Property

```lean
-- GC preserves reachable objects up to address renaming
def gc_correct (heap : Heap) (roots : List Addr) 
               (heap' : Heap) (roots' : List Addr) : Prop :=
  ∃ f : Addr → Addr,
    bijective f ∧
    roots' = map f roots ∧
    (∀ a ∈ reachable heap roots,
       lookup heap' (f a) = rename_addrs f (lookup heap a))

-- Main GC theorem
theorem gc_collection_correct (heap roots : _) :
  match gc_collect heap roots with
  | some (heap', roots') => gc_correct heap roots heap' roots'
  | none => True  -- OOM is allowed
```

### Mutator Correctness

```lean
-- Client code using GC preserves invariants
theorem mutator_correct (p : Program) :
  uses_gc_api p →
  well_typed p →
  safe p  -- No null deref, no array out of bounds
```

**Research basis:** CertiGC (30,211 Rocq lines, `garbage_collect_isomorphism`).

## Proof Automation Strategies

### 1. Tactic Libraries

```lean
-- Common patterns in compiler proofs
syntax "compiler_tactic" : tactic

macro_rules
  | `(tactic| compiler_tactic) =>
    `(tactic| simp [eval, step, lookup]
              <;> cases <;> try rfl
              <;> try (apply forward_simulation))
```

### 2. Decision Procedures

```lean
-- Arithmetic simplification
example : ∀ x, x + 0 = x := by omega

-- Boolean reasoning
example : ∀ b, b && true = b := by decide
```

### 3. AI-Assisted Proof Search

**Pattern from SafeJIT and CompCert4Lean:**

```lean
-- Use LLM to suggest proof tactics
-- Human verifies the proof compiles and is correct
-- Lean 4 kernel checks soundness regardless of how proof was found

theorem hard_lemma (x y : Nat) : ... := by
  -- LLM suggests: induction x, then cases, then omega
  induction x with
  | zero => cases y <;> omega
  | succ n ih => cases y <;> omega
```

**Research basis:** SafeJIT (502k Lean lines in 4 weeks), CompCert4Lean (6 weeks).

## Proof Effort Estimates

### Core Semantics and Type System

| Component | Spec LOC | Proof LOC | Person-Months |
|-----------|----------|-----------|---------------|
| Core IR syntax | 150 | 0 | 0.5 |
| Small-step semantics | 400 | 2,000 | 3 |
| Type system | 200 | 1,500 | 2 |
| Type soundness | 0 | 3,000 | 4 |
| **Subtotal** | **750** | **6,500** | **9-10** |

### Verified Passes

| Pass | Spec LOC | Proof LOC | Person-Months |
|------|----------|-----------|---------------|
| Closure conversion | 200 | 2,000 | 3-4 |
| ANF transform | 150 | 1,500 | 2-3 |
| Dead code elim | 100 | 800 | 1-2 |
| Constant folding | 150 | 1,200 | 2 |
| Inlining | 200 | 2,500 | 3-4 |
| **Subtotal** | **800** | **8,000** | **11-15** |

### Translation Validation

| Component | Spec LOC | Proof LOC | Person-Months |
|-----------|----------|-----------|---------------|
| LLVM translation | 500 | 1,000 | 2-3 |
| Refinement relation | 300 | 2,000 | 3-4 |
| Validator soundness | 200 | 2,500 | 4-5 |
| SMT integration | 400 | 500 | 2 |
| **Subtotal** | **1,400** | **6,000** | **11-15** |

### Garbage Collector

| Component | Spec LOC | Proof LOC | Person-Months |
|-----------|----------|-----------|---------------|
| GC algorithm | 300 | 5,000 | 6-8 |
| Graph isomorphism | 200 | 8,000 | 8-10 |
| Mutator correctness | 100 | 3,000 | 4-6 |
| **Subtotal** | **600** | **16,000** | **18-24** |

### Total Effort

- **Without GC reuse:** 49-64 person-months (4-5 PY)
- **With CertiGC adaptation:** 31-40 person-months (2.5-3.5 PY)
- **With AI assistance:** 20-30 person-months (1.5-2.5 PY) based on SafeJIT speedup

## Risk Mitigation

### Proof Complexity Explosion

**Risk:** Proofs become too large to maintain

**Mitigation:**
1. Modular proof architecture (small lemmas, clear interfaces)
2. Proof automation (tactics, decision procedures)
3. AI-assisted proof search (LLM suggests, kernel verifies)
4. Regular refactoring of proof scripts

### Specification Errors

**Risk:** Prove wrong theorem (semantics mismatch reality)

**Mitigation:**
1. Extensive testing against reference implementation
2. Differential testing vs. Node.js/V8
3. Test262 conformance
4. Cross-validation: multiple people review semantics

### Proof Assistant Limitations

**Risk:** Proof assistant too slow or expressive

**Mitigation:**
1. Start with Lean 4 (fast, modern)
2. Keep fallback option for Rocq/Coq (more mature)
3. Profile proof checking early
4. Simplify semantics if needed

## Verification Milestones

### Milestone 1: Type Safety (Month 3)

```lean
✓ Core IR syntax defined
✓ Small-step operational semantics
✓ Type system
✓ Theorems: progress + preservation
```

### Milestone 2: First Verified Pass (Month 6)

```lean
✓ Dead code elimination implemented
✓ Correctness theorem proved
✓ Test suite passes
```

### Milestone 3: Closure Conversion (Month 12)

```lean
✓ Closure conversion algorithm
✓ Simulation relation
✓ Forward simulation proof
```

### Milestone 4: LLVM Validation (Month 18)

```lean
✓ LLVM translation implemented
✓ Refinement relation defined
✓ Validator soundness proved
✓ SMT integration working
```

### Milestone 5: End-to-End (Month 24-36)

```lean
✓ All passes verified
✓ GC verified or adapted from CertiGC
✓ Test262 subset passing
✓ Case studies completed
```

## Related Documents

- `01-language-subset.md` — What we're verifying (input language)
- `02-core-ir-design.md` — IR semantics and type system
- `04-implementation-phases.md` — Timeline and staffing
- `demo/` — Working proof-of-concept

## Sources

- `docs/wiki/concepts/verified-transformations.md` (CompCert passes)
- `docs/wiki/sources/compcert-family-deep-dive.md` (Simulation proofs)
- `docs/wiki/sources/latest-verified-compilers-2026.md` (SafeJIT, CertiGC)
- `docs/wiki/sources/verified-source-to-source-latest.md` (R2C2 validation)
- `docs/wiki/sources/translation-validation-deep.md` (Alive2, Trivet)
