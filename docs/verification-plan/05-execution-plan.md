# Step-by-Step Formal Verification Execution Plan

**Date:** 2026-12-20  
**Goal:** Execute formal verification of JavaScript-to-C++/C# compiler conversion
**Timeline:** 24-36 months (2-3 person-years) with AI assistance

## Phase 0: Foundation (Months 1-3)

### Milestone 0.1: Setup Development Environment (Weeks 1-2)

**Tasks:**
1. Install Lean 4 (latest stable)
2. Setup IDE (VS Code + Lean extension)
3. Install Mathlib (Lean's mathematics library)
4. Test installation with demo files from `verification-plan/demo/`

**Deliverables:**
- [ ] Lean 4 environment functional
- [ ] `ConstFold.lean` compiles and all proofs check
- [ ] `BugDemo.lean` compiles (with sorry's as expected)
- [ ] `TestSuite.lean` runs all examples

**Success criteria:** All three demo files compile in <10 seconds.

### Milestone 0.2: Minimal Core IR Prototype (Weeks 3-6)

**Goal:** Mechanize the simplest possible IR with one verified pass.

**Tasks:**

**Week 3: Define minimal expression language**
```lean
-- File: src/CoreIR/Syntax.lean
inductive Ty where
  | num : Ty
  | bool : Ty

inductive Expr where
  | numLit : Float → Expr
  | boolLit : Bool → Expr
  | var : String → Expr
  | add : Expr → Expr → Expr
  | eq : Expr → Expr → Expr
  | ite : Expr → Expr → Expr → Expr  -- if-then-else
```

**Week 4: Define operational semantics**
```lean
-- File: src/CoreIR/Semantics.lean
def Env := String → Option Value

inductive Value where
  | num : Float → Value
  | bool : Bool → Value

def eval (env : Env) : Expr → Option Value
  | .numLit n => some (.num n)
  | .boolLit b => some (.bool b)
  | .var x => env x
  | .add e1 e2 => do
      let .num n1 ← eval env e1 | none
      let .num n2 ← eval env e2 | none
      return .num (n1 + n2)
  | .eq e1 e2 => do
      let .num n1 ← eval env e1 | none
      let .num n2 ← eval env e2 | none
      return .bool (n1 == n2)
  | .ite cond thenE elseE => do
      let .bool b ← eval env cond | none
      if b then eval env thenE else eval env elseE
```

**Week 5: Implement dead code elimination**
```lean
-- File: src/CoreIR/Passes/DCE.lean
def isUsed (x : String) (e : Expr) : Bool :=
  match e with
  | .var y => x == y
  | .add e1 e2 => isUsed x e1 || isUsed x e2
  | .eq e1 e2 => isUsed x e1 || isUsed x e2
  | .ite c t e => isUsed x c || isUsed x t || isUsed x e
  | _ => false

-- Statement level (simplified)
inductive Stmt where
  | skip : Stmt
  | assign : String → Expr → Stmt
  | seq : Stmt → Stmt → Stmt
  | ret : Expr → Stmt

def dce : Stmt → Stmt
  | .skip => .skip
  | .assign x e => .assign x e
  | .seq (.assign x e) rest =>
      if isUsed x rest 
      then .seq (.assign x e) (dce rest)
      else dce rest
  | .seq s1 s2 => .seq (dce s1) (dce s2)
  | .ret e => .ret e
```

**Week 6: Prove DCE correctness**
```lean
-- File: src/CoreIR/Passes/DCE/Correctness.lean
-- Execution relation for statements
def exec (env : Env) : Stmt → Option Env
  | .skip => some env
  | .assign x e => do
      let v ← eval env e
      return (env.update x v)
  | .seq s1 s2 => do
      let env' ← exec env s1
      exec env' s2
  | .ret e => some env  -- Simplified

-- Correctness theorem
theorem dce_correct (env : Env) (s : Stmt) :
  exec env (dce s) = exec env s := by
  induction s with
  | skip => rfl
  | assign x e => rfl
  | seq s1 s2 ih1 ih2 =>
      cases s1
      · -- handle assign case
        simp [dce, exec]
        split
        · simp [ih2]
        · sorry  -- Prove: if x unused, can skip assignment
      · -- other cases
        simp [dce, exec, ih1, ih2]
  | ret e => rfl
```

**Deliverables:**
- [ ] `CoreIR/Syntax.lean` - 50 lines
- [ ] `CoreIR/Semantics.lean` - 100 lines  
- [ ] `CoreIR/Passes/DCE.lean` - 80 lines
- [ ] `CoreIR/Passes/DCE/Correctness.lean` - 200 lines (with sorry's)
- [ ] At least one `sorry` converted to real proof

**Success criteria:** File compiles, main theorem stated, partial proof checked.

### Milestone 0.3: Test End-to-End Example (Weeks 7-12)

**Goal:** One complete example from source to optimized IR.

**Tasks:**

**Week 7-8: Implement constant folding**
```lean
-- File: src/CoreIR/Passes/ConstFold.lean
def constFold : Expr → Expr
  | .add (.numLit n1) (.numLit n2) => .numLit (n1 + n2)
  | .add e1 e2 => .add (constFold e1) (constFold e2)
  | .eq (.numLit n1) (.numLit n2) => .boolLit (n1 == n2)
  | .eq e1 e2 => .eq (constFold e1) (constFold e2)
  | .ite (.boolLit true) thenE _ => constFold thenE
  | .ite (.boolLit false) _ elseE => constFold elseE
  | .ite c t e => .ite (constFold c) (constFold t) (constFold e)
  | e => e

-- Lift to statements
def constFoldStmt : Stmt → Stmt
  | .skip => .skip
  | .assign x e => .assign x (constFold e)
  | .seq s1 s2 => .seq (constFoldStmt s1) (constFoldStmt s2)
  | .ret e => .ret (constFold e)
```

**Week 9-10: Prove constant folding correct**
```lean
-- File: src/CoreIR/Passes/ConstFold/Correctness.lean
theorem constFold_expr_correct (env : Env) (e : Expr) :
  eval env (constFold e) = eval env e := by
  induction e with
  | numLit n => rfl
  | boolLit b => rfl
  | var x => rfl
  | add e1 e2 ih1 ih2 =>
      cases e1 <;> cases e2 <;> simp [constFold, eval, ih1, ih2]
  | eq e1 e2 ih1 ih2 =>
      cases e1 <;> cases e2 <;> simp [constFold, eval, ih1, ih2]
  | ite c t e ihc iht ihe =>
      cases c <;> simp [constFold, eval, ihc, iht, ihe]

theorem constFoldStmt_correct (env : Env) (s : Stmt) :
  exec env (constFoldStmt s) = exec env s := by
  induction s with
  | skip => rfl
  | assign x e => simp [constFoldStmt, exec, constFold_expr_correct]
  | seq s1 s2 ih1 ih2 => simp [constFoldStmt, exec, ih1, ih2]
  | ret e => simp [constFoldStmt, exec, constFold_expr_correct]
```

**Week 11: Example program**
```lean
-- File: examples/Factorial.lean
def factorial_source : Stmt :=
  .seq (.assign "n" (.numLit 5.0))
  (.seq (.assign "result" (.numLit 1.0))
  (.seq (.assign "i" (.numLit 1.0))
  -- While would go here, but we don't have it yet
  -- Simplified to show optimizations
  (.seq (.assign "temp" (.add (.numLit 2.0) (.numLit 3.0)))
  (.ret (.var "temp")))))

def factorial_optimized : Stmt :=
  constFoldStmt (dce factorial_source)

example : 
  exec Env.empty factorial_optimized = 
  exec Env.empty factorial_source :=
  by simp [factorial_optimized]
     rw [constFoldStmt_correct, dce_correct]
```

**Week 12: Documentation and review**
- Write README.md explaining the prototype
- Document proof strategy
- Review with team (if applicable)

**Deliverables:**
- [ ] Constant folding implementation (80 lines)
- [ ] Constant folding proof (150 lines, complete)
- [ ] DCE proof completed (remove all sorry's)
- [ ] Example program compiles and optimizes
- [ ] Proof that optimized = original behavior

**Success criteria:** 
- Zero `sorry` in prototype
- End-to-end example proves correct
- <500 lines total proof code

---

## Phase 1: Core IR Semantics (Months 4-9)

### Milestone 1.1: Full Expression Language (Months 4-5)

**Extend to full Core IR from `02-core-ir-design.md`:**

**Tasks:**
1. Add all types (arrays, records, functions, closures)
2. Add heap allocation primitives
3. Define heap semantics
4. Prove type safety (progress + preservation)

**Files to create:**
- `src/CoreIR/Types.lean` (150 lines)
- `src/CoreIR/Heap.lean` (200 lines)
- `src/CoreIR/TypeSystem.lean` (300 lines)
- `src/CoreIR/TypeSafety.lean` (2000 lines proof)

**Deliverables:**
- [ ] All Core IR syntax from spec
- [ ] Small-step operational semantics
- [ ] Type system formalized
- [ ] Progress theorem proved
- [ ] Preservation theorem proved

**Effort:** 2 person-months

### Milestone 1.2: Control Flow (Month 6)

**Add loops and control flow:**

```lean
inductive Stmt where
  | ...
  | while : Expr → Stmt → Stmt
  | break : Stmt
  | continue : Stmt
  | block : List Stmt → Stmt
```

**Challenges:**
- Loop invariants
- Break/continue semantics
- Non-termination handling

**Deliverables:**
- [ ] While loops with semantics
- [ ] Break/continue handling
- [ ] Type safety extended to loops

**Effort:** 1 person-month

### Milestone 1.3: Functions and Closures (Months 7-9)

**Most complex part:**

```lean
-- Function values on heap
inductive HeapValue where
  | array : List Value → HeapValue
  | record : List (String × Value) → HeapValue
  | closure : Label → List Value → HeapValue  -- Code + captured env

-- Call semantics
def step : State → Option State
  | ⟨heap, env, stack, .call f args⟩ =>
      let vf := eval env f
      let vargs := args.map (eval env)
      match heap.lookup vf with
      | some (.closure label captures) =>
          let fun_def := lookup_function label
          let new_env := bind_params fun_def.params vargs
                      ++ bind_captures fun_def.captures captures
          some ⟨heap, new_env, (Frame env :: stack), fun_def.body⟩
      | _ => none
  | ...
```

**Deliverables:**
- [ ] Function definitions and calls
- [ ] Closure conversion algorithm
- [ ] Proof: closure conversion preserves semantics
- [ ] Type safety with functions

**Effort:** 3 person-months

---

## Phase 2: Verified Passes (Months 10-18)

### Milestone 2.1: ANF Transformation (Months 10-11)

**Transform nested expressions to A-Normal Form:**

```lean
-- Before: f(g(x) + h(y))
-- After:  let t1 = g(x)
--         let t2 = h(y)
--         let t3 = t1 + t2
--         f(t3)

def anf : Expr → (List (String × Expr)) × Expr
  | .numLit n => ([], .numLit n)
  | .var x => ([], .var x)
  | .add e1 e2 =>
      let (binds1, v1) := anf e1
      let (binds2, v2) := anf e2
      match v1, v2 with
      | .var _, .var _ => (binds1 ++ binds2, .add v1 v2)
      | _, _ =>
          let t := fresh_var ()
          (binds1 ++ binds2 ++ [(t, .add v1 v2)], .var t)
  | ...

theorem anf_correct (env : Env) (e : Expr) :
  let (binds, e') := anf e
  eval (env_extend env binds) e' = eval env e := by
  induction e <;> simp [anf] <;> sorry  -- 1500 lines proof
```

**Deliverables:**
- [ ] ANF transformation (200 lines)
- [ ] Correctness proof (1500 lines)

**Effort:** 2 person-months

### Milestone 2.2: Closure Conversion (Months 12-14)

**Complex transformation with environment management:**

```lean
-- Proof strategy: simulation relation
def sim_relation (s_before : State) (s_after : State) : Prop :=
  ∃ (env_mapping : Env → Env → Prop),
    env_mapping s_before.env s_after.env ∧
    s_before.heap ≈ s_after.heap  -- Heap correspondence

theorem closure_convert_simulation :
  ∀ s1 s2,
    sim_relation s1 s2 →
    step_source s1 s1' →
    ∃ s2', step_target_plus s2 s2' ∧ sim_relation s1' s2' := by
  sorry  -- 2500 lines
```

**Deliverables:**
- [ ] Closure conversion algorithm (300 lines)
- [ ] Simulation relation (200 lines)
- [ ] Forward simulation proof (2500 lines)

**Effort:** 3 person-months

### Milestone 2.3: Optimization Passes (Months 15-18)

**Prove all optimization passes correct:**

1. **Inlining** (Month 15)
   - Small function inlining
   - Proof: 2000 lines

2. **Copy propagation** (Month 16)
   - Replace `y = x; use(y)` with `use(x)`
   - Proof: 1500 lines

3. **Dead code elimination** (already done, polish)

4. **Constant propagation** (Month 17)
   - Track constant values across basic blocks
   - Proof: 2000 lines

5. **Common subexpression elimination** (Month 18)
   - Proof: 2500 lines

**Deliverables:**
- [ ] 5 verified optimization passes
- [ ] Composition theorem (passes compose)
- [ ] Benchmarks showing optimizations work

**Effort:** 4 person-months

---

## Phase 3: Translation Validation (Months 19-24)

### Milestone 3.1: LLVM IR Semantics (Months 19-20)

**Option 1: Use Vellvm 3.0 (Recommended)**
- Download Vellvm from GitHub
- Learn its IR representation
- Interface Core IR → Vellvm IR

**Option 2: Minimal LLVM IR subset**
- Define only needed instructions
- Small-step semantics
- 1000 lines spec + 3000 lines proofs

**Deliverables:**
- [ ] LLVM IR representation in Lean
- [ ] Operational semantics
- [ ] Interface from Core IR types

**Effort:** 2 person-months

### Milestone 3.2: Translation Algorithm (Month 21)

**Core IR → LLVM IR translation:**

```lean
def translate_expr : CoreIR.Expr → LLVM.Value
  | .numLit n => LLVM.double n
  | .boolLit b => LLVM.i1 (if b then 1 else 0)
  | .add e1 e2 =>
      let v1 := translate_expr e1
      let v2 := translate_expr e2
      LLVM.fadd v1 v2
  | .var x => LLVM.load (LLVM.var x)
  | ...

def translate_function : CoreIR.FunDef → LLVM.Function := ...
def translate_program : CoreIR.Program → LLVM.Module := ...
```

**Deliverables:**
- [ ] Translation functions (500 lines)
- [ ] Well-formedness preservation

**Effort:** 1 person-month

### Milestone 3.3: Refinement Validation (Months 22-24)

**Per-function refinement checking (R2C2 style):**

```lean
-- Refinement relation
inductive refines_value : LLVM.Value → CoreIR.Value → Prop where
  | num : ∀ n, refines_value (LLVM.double n) (CoreIR.num n)
  | bool : ∀ b, refines_value (LLVM.i1 b) (CoreIR.bool b)
  | ptr : ∀ a1 a2,
      heap_related a1 a2 →
      refines_value (LLVM.ptr a1) (CoreIR.ptr a2)

-- Main theorem
theorem translation_refines : ∀ (p_core : CoreIR.Program),
  let p_llvm := translate_program p_core
  ∀ input,
    match eval_core p_core input, eval_llvm p_llvm input with
    | some v_core, some v_llvm => refines_value v_llvm v_core
    | none, none => True
    | _, _ => False := by
  sorry  -- 3000 lines
```

**SMT integration for validation:**

```lean
-- Generate SMT query for each function
def mk_smt_query (f_core : CoreIR.Fun) (f_llvm : LLVM.Fun) : SMT.Query :=
  SMT.forall_inputs fun inputs =>
    SMT.implies
      (eval_core_symbolic f_core inputs)
      (refines_symbolic (eval_llvm_symbolic f_llvm inputs))

-- Check with Z3
def validate_function (f_core f_llvm : Function) : IO Bool := do
  let query := mk_smt_query f_core f_llvm
  let result ← Z3.check query
  match result with
  | .unsat => return true   -- Refinement holds
  | .sat model =>
      IO.println s!"Counterexample: {model}"
      return false
  | .unknown => return false
```

**Deliverables:**
- [ ] Refinement relation (200 lines)
- [ ] Symbolic execution for Core IR (800 lines)
- [ ] Symbolic execution for LLVM (1000 lines)
- [ ] SMT query generation (500 lines)
- [ ] Validation soundness proof (3000 lines)
- [ ] Z3 integration working

**Effort:** 3 person-months

---

## Phase 4: Garbage Collector (Months 25-30)

### Milestone 4.1: GC Algorithm (Months 25-26)

**Option 1: Adapt CertiGC (Recommended)**
- Study CertiGC paper and proofs
- Port relevant parts to Lean
- Adapt for JavaScript value layout

**Option 2: Verify new GC from scratch**
- Implement copying collector
- Prove graph isomorphism

```lean
-- GC correctness theorem (CertiGC-style)
theorem gc_collect_correct (heap : Heap) (roots : List Addr) :
  match gc_collect heap roots with
  | some (heap', roots') =>
      ∃ f : Addr → Addr,
        bijective f ∧
        roots' = roots.map f ∧
        (∀ a ∈ reachable heap roots,
          heap'.lookup (f a) = rename_addrs f (heap.lookup a))
  | none => True  -- OOM allowed
  := by sorry  -- 8000-10000 lines
```

**Deliverables:**
- [ ] GC algorithm (300 lines)
- [ ] Graph isomorphism theorem (8000 lines proof)

**Effort:** 2 person-months

### Milestone 4.2: Mutator Correctness (Months 27-28)

**Prove client programs using GC are safe:**

```lean
theorem mutator_safe (p : CoreIR.Program) :
  well_typed p →
  uses_gc_api p →
  ∀ initial_state,
    ¬crashes (run p initial_state) := by
  sorry  -- 3000 lines
```

**Deliverables:**
- [ ] API specification (200 lines)
- [ ] Mutator safety proof (3000 lines)

**Effort:** 2 person-months

### Milestone 4.3: Integration (Months 29-30)

**Integrate GC with rest of compiler:**

- Core IR semantics extended with GC
- Prove all passes preserve GC safety
- End-to-end example with GC

**Effort:** 2 person-months

---

## Phase 5: Integration and Testing (Months 31-36)

### Milestone 5.1: End-to-End Pipeline (Months 31-32)

**Compose all theorems:**

```lean
-- Main compiler correctness theorem
theorem compiler_correct (js_prog : TypedJS.Program) :
  well_typed js_prog →
  let core := js_to_core js_prog
  let opt := optimize core  -- All passes composed
  let llvm := core_to_llvm opt
  let cpp := llvm_to_cpp llvm
  ∀ input,
    behaves js_prog input ≈ behaves cpp input := by
  -- Compose individual theorems
  have h1 := js_to_core_correct
  have h2 := optimize_correct  -- Composition of pass theorems
  have h3 := core_to_llvm_refines
  have h4 := llvm_to_cpp_trusted  -- Trust base
  sorry  -- 2000 lines composition
```

**Deliverables:**
- [ ] Pipeline composition (1000 lines)
- [ ] Main correctness theorem (2000 lines proof)
- [ ] Trust base documented

**Effort:** 2 person-months

### Milestone 5.2: Test262 Integration (Month 33)

**Run Test262 subset:**

```bash
# Filter to supported subset
test262-runner --features="let,const,functions,arrays,objects" \
               --exclude="async,classes,eval,proxy" \
               ./compiled_programs/

# Expected: 2000-3000 tests pass
```

**Find bugs and fix:**
- Bugs in translation
- Bugs in optimizations
- Edge cases missed

**Deliverables:**
- [ ] Test262 harness integrated
- [ ] 2000+ tests passing
- [ ] Bug fixes with proof updates

**Effort:** 1 person-month

### Milestone 5.3: Performance Benchmarks (Month 34)

**Measure against baselines:**

| Benchmark | Static Hermes | JROC | Our Compiler |
|-----------|---------------|------|--------------|
| Richards | 100% | 85% | ? |
| DeltaBlue | 100% | 90% | ? |
| Crypto | 100% | 75% | ? |

**Optimize if needed:**
- May need additional optimization passes
- Balance verification effort vs performance

**Deliverables:**
- [ ] Benchmark suite
- [ ] Performance competitive with JROC

**Effort:** 1 person-month

### Milestone 5.4: Case Studies (Months 35-36)

**Real-world programs:**

1. **Small library** (Month 35)
   - JSON parser (~500 LOC)
   - Compile + verify correctness
   - Performance evaluation

2. **Medium application** (Month 36)
   - Calculator or simple game (~2000 LOC)
   - Demonstrate practicality
   - User feedback

**Deliverables:**
- [ ] 2 case studies compiled
- [ ] Correctness verified
- [ ] Performance measured
- [ ] User documentation

**Effort:** 2 person-months

---

## Ongoing: AI-Assisted Proof Development

**Throughout all phases, use AI to accelerate:**

### Setup AI Proof Assistant (Month 1)

```lean
-- Configure AI assistance
-- Use GPT-4 or similar for proof suggestions

-- Pattern: AI suggests, kernel checks
theorem difficult_lemma : ∀ x y, complex_property x y := by
  -- Ask AI: "Prove this lemma about..."
  -- AI suggests tactics
  induction x
  case zero => simp [complex_property]
  case succ n ih =>
    -- AI suggests: "use ih, then omega"
    exact ih.trans (by omega)
```

**Workflow:**
1. State theorem clearly
2. Ask AI for proof strategy
3. AI suggests tactics/lemmas
4. Human verifies suggestions
5. Lean kernel checks correctness

**Expected speedup:** 3-10x based on SafeJIT (74:1 proof-to-code ratio in 4 weeks)

### AI Proof Patterns

**Pattern 1: Induction scaffolding**
```
Prompt: "Prove by induction on expression structure that 
         eval (transform e) = eval e"
AI: "Use structural induction. For each constructor..."
```

**Pattern 2: Case analysis**
```
Prompt: "What cases must I handle for this match statement?"
AI: "Consider when e1 and e2 are both constants, 
     one is constant, neither is constant..."
```

**Pattern 3: Lemma discovery**
```
Prompt: "What lemmas would help prove this simulation?"
AI: "You need: environment preservation, heap monotonicity, 
     value correspondence..."
```

---

## Summary: Timeline and Milestones

| Phase | Months | Deliverable | Proof LOC | Code LOC |
|-------|--------|-------------|-----------|----------|
| 0. Foundation | 1-3 | Minimal prototype | 500 | 300 |
| 1. Core IR | 4-9 | Full semantics + type safety | 6,500 | 1,500 |
| 2. Passes | 10-18 | 5 verified passes | 10,000 | 1,200 |
| 3. Validation | 19-24 | LLVM translation + checker | 6,000 | 2,500 |
| 4. GC | 25-30 | Verified GC (or adapt CertiGC) | 11,000 | 500 |
| 5. Integration | 31-36 | End-to-end + case studies | 3,000 | 1,000 |
| **Total** | **36** | **Verified compiler** | **~37,000** | **~7,000** |

**Proof-to-code ratio:** ~5:1 (better than typical due to AI assistance)

**Team:** 2-3 people (1 lead + 1-2 assistants)

**Key success metrics:**
- Zero `sorry` in final proofs
- Test262 subset 100% passing (2000+ tests)
- Performance within 2x of Static Hermes
- At least 2 real-world case studies

---

## Risk Mitigation

### Risk 1: Proof complexity explosion

**Mitigation:**
- Keep Core IR simple (resist feature creep)
- Heavy use of AI for proof automation
- Modular proof architecture
- Regular reviews and refactoring

### Risk 2: AI-generated proofs have bugs

**Mitigation:**
- Lean kernel always checks (AI suggestions untrusted)
- Human reviews all AI-generated tactics
- Extensive testing of theorems
- Never bypass kernel checking

### Risk 3: Performance too slow

**Mitigation:**
- Phase 1-4: Focus on correctness
- Phase 5: Add optimizations if needed
- Existing verified compilers are practical (CompCert)
- Can always add more verified passes

### Risk 4: Team availability

**Mitigation:**
- Clear milestones allow handoffs
- Extensive documentation
- Modular architecture
- Can pause/resume between phases

---

## Getting Started Checklist

**Week 1:**
- [ ] Install Lean 4
- [ ] Clone verification-plan repository
- [ ] Compile all demo files
- [ ] Read Phase 0 thoroughly
- [ ] Setup project structure

**Week 2:**
- [ ] Create `src/CoreIR/Syntax.lean`
- [ ] Define minimal expression language
- [ ] Write 5 example expressions
- [ ] Prove they parse correctly

**Week 3:**
- [ ] Define `eval` function
- [ ] Test on examples
- [ ] Prove `eval` is deterministic
- [ ] Start DCE implementation

**Month 2-3:**
- [ ] Complete DCE
- [ ] Prove DCE correct (with some sorry's)
- [ ] Add constant folding
- [ ] Prove constant folding correct (fully)

**Success indicator:** By end of Month 3, you have a working prototype with at least one complete proof (zero sorry's) and can demonstrate optimization preserving semantics.

---

## Resources and References

**Lean 4 Documentation:**
- Theorem Proving in Lean 4: https://leanprover.github.io/theorem_proving_in_lean4/
- Lean Manual: https://leanprover.github.io/lean4/doc/
- Mathlib4 docs: https://leanprover-community.github.io/mathlib4_docs/

**Research Papers (in `/docs/wiki/`):**
- CompCert: `sources/compcert-family-deep-dive.md`
- SafeJIT: `sources/latest-verified-compilers-2026.md`
- R2C2: `sources/verified-source-to-source-latest.md`
- CertiGC: `sources/verified-runtimes-and-gc.md`

**Previous Verification Plans:**
- `verification-plan/00-executive-summary.md`
- `verification-plan/02-core-ir-design.md`
- `verification-plan/03-verification-strategy.md`

**Community:**
- Lean Zulip chat: https://leanprover.zulipchat.com/
- Ask questions in #new members
- Share progress in #compilers

---

**Next Step:** Begin Phase 0, Milestone 0.1 (Install Lean 4 and test demos).
