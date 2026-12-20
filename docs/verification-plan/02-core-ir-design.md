# Core IR Design and Semantics

**Date:** 2026-12-20  
**Status:** Specification based on CompCert, CakeML, and CertiRocq precedents

## Purpose

The Core IR is a **small, formally defined intermediate language** that sits between the typed JavaScript subset and LLVM IR. It serves as the target for verified compiler passes.

**Research finding:** "CompCert's intermediate languages: 300-600 lines each, Clight 1,100 (2009 figures)."

## Design Goals

1. **Simple formal semantics** - Small-step operational semantics in ~400-600 lines
2. **Explicit control flow** - No implicit conversions or coercions
3. **Closure-converted** - All functions are closed (no free variables except globals)
4. **A-normal form** - All subexpressions are atomic (variables or constants)
5. **Explicitly typed** - Every expression has a type annotation

## Syntax (Lean 4 Style)

```lean
-- Types
inductive Ty where
  | num    : Ty                      -- IEEE-754 double
  | bool   : Ty                      -- Boolean
  | str    : Ty                      -- String (heap pointer)
  | unit   : Ty                      -- Unit (for statements)
  | arr    : Ty → Ty                 -- Array<T>
  | record : List (String × Ty) → Ty -- {f1: T1, f2: T2, ...}
  | fn     : List Ty → Ty → Ty       -- (T1, T2, ...) → Tret
  | ptr    : Ty → Ty                 -- Heap pointer to T

-- Atomic expressions (no computation)
inductive Atom where
  | var    : String → Atom            -- Variable reference
  | numLit : Float → Atom             -- Number literal
  | boolLit: Bool → Atom              -- true, false
  | strLit : String → Atom            -- String literal
  | unit   : Atom                     -- ()

-- Expressions (A-normal form)
inductive Expr where
  -- Primitives
  | atom   : Atom → Expr
  | binop  : BinOp → Atom → Atom → Expr
  | unop   : UnOp → Atom → Expr
  
  -- Heap allocation
  | alloc_arr : Atom → Atom → Expr    -- alloc_arr(length, init_value)
  | alloc_rec : List (String × Atom) → Expr  -- {f1: v1, f2: v2}
  | alloc_clo : Label → List Atom → Expr     -- Closure allocation
  
  -- Heap access
  | arr_get   : Atom → Atom → Expr    -- arr[idx]
  | arr_set   : Atom → Atom → Atom → Expr  -- arr[idx] := val
  | arr_len   : Atom → Expr           -- arr.length
  | rec_get   : Atom → String → Expr  -- record.field
  | rec_set   : Atom → String → Atom → Expr
  
  -- Control
  | call      : Atom → List Atom → Expr      -- Function call
  | if_then_else : Atom → Block → Block → Expr

-- Binary operators
inductive BinOp where
  | add | sub | mul | div | mod         -- Arithmetic
  | eq | ne | lt | le | gt | ge         -- Comparison
  | and | or                            -- Logical
  | bit_and | bit_or | bit_xor          -- Bitwise
  | shl | shr | ushr                    -- Shifts

-- Unary operators  
inductive UnOp where
  | neg | not | bit_not

-- Statements
inductive Stmt where
  | let_bind : String → Ty → Expr → Stmt  -- let x: T = e
  | seq      : List Stmt → Stmt            -- s1; s2; ...
  | return   : Atom → Stmt                 -- return v
  | while    : Atom → Block → Stmt         -- while (cond) { body }
  | break    : Stmt
  | continue : Stmt

-- Function definitions (closure-converted)
structure FunDef where
  name    : Label
  params  : List (String × Ty)
  ret_ty  : Ty
  captures: List (String × Ty)  -- Captured environment
  body    : Block

-- Program
structure Program where
  functions : List FunDef
  entry     : Label  -- main function
```

## Example: JavaScript to Core IR

### Input (Typed JavaScript)

```typescript
function makeCounter(init: number): () => number {
  let count: number = init;
  return (): number => {
    count = count + 1;
    return count;
  };
}

let counter: () => number = makeCounter(0);
let x: number = counter();
```

### Output (Core IR, pseudo-syntax)

```
// Closure-converted functions

fun counter_inner [env: ptr record] (): num {
  let count_ref: ptr record = rec_get(env, "count_cell");
  let old: num = rec_get(count_ref, "value");
  let new: num = add(old, 1.0);
  rec_set(count_ref, "value", new);
  return new;
}

fun makeCounter [](init: num): ptr closure {
  // Allocate mutable cell for count
  let count_cell: ptr record = alloc_rec({value: init});
  
  // Build environment record
  let env: ptr record = alloc_rec({count_cell: count_cell});
  
  // Allocate closure
  let clo: ptr closure = alloc_clo(counter_inner, [env]);
  return clo;
}

fun main [](): num {
  let counter: ptr closure = call(makeCounter, [0.0]);
  let x: num = call(counter, []);
  return x;
}

entry: main
```

**Key transformations:**
1. **Closure conversion:** `counter_inner` receives environment as explicit parameter
2. **Mutable variables → heap cells:** `count` becomes a heap-allocated record
3. **ANF:** All function calls are `let`-bound before use
4. **Explicit types:** Every variable and function has a type annotation

## Formal Semantics (Sketch)

### Runtime State

```lean
structure State where
  heap  : Heap            -- Object heap (managed by GC)
  env   : Environment     -- Variable bindings
  stack : List Frame      -- Call stack
  stmt  : Stmt            -- Current statement

-- Heap: address → object
def Heap := Nat → Option Object

-- Objects on heap
inductive Object where
  | array   : List Value → Object
  | record  : List (String × Value) → Object
  | closure : Label → List Value → Object  -- Code pointer + captured env

-- Runtime values
inductive Value where
  | num  : Float → Value
  | bool : Bool → Value
  | str  : String → Value
  | ptr  : Nat → Value      -- Heap address
  | unit : Value
```

### Small-Step Semantics (Selected Rules)

```lean
-- Evaluation relation: State → State → Prop
-- Written: s ⟶ s'

-- Arithmetic
axiom step_binop_add : ∀ heap env stack x y n1 n2,
  lookup env x = some (Value.num n1) →
  lookup env y = some (Value.num n2) →
  State heap env stack (let z: num = add(x, y); rest)
  ⟶
  State heap (extend env z (Value.num (n1 + n2))) stack rest

-- Array allocation
axiom step_alloc_arr : ∀ heap env stack len init_val addr,
  lookup env len = some (Value.num n) →
  lookup env init_val = some v →
  addr = fresh_address(heap) →
  State heap env stack (let a: arr T = alloc_arr(len, init_val); rest)
  ⟶
  State (extend heap addr (Object.array (replicate n v)))
        (extend env a (Value.ptr addr))
        stack
        rest

-- Function call
axiom step_call : ∀ heap env stack f args clo_addr label captures arg_vals,
  lookup env f = some (Value.ptr clo_addr) →
  lookup_heap heap clo_addr = some (Object.closure label captures) →
  map (lookup env) args = some arg_vals →
  lookup_function label = some fun_def →
  State heap env stack (let x: T = call(f, args); rest)
  ⟶
  State heap
        (bind_params fun_def.params arg_vals ++ bind_captures fun_def.captures captures)
        ((Frame env x rest) :: stack)
        fun_def.body

-- Return
axiom step_return : ∀ heap env stack v val caller_env ret_var cont,
  lookup env v = some val →
  stack = (Frame caller_env ret_var cont) :: rest_stack →
  State heap env stack (return v)
  ⟶
  State heap (extend caller_env ret_var val) rest_stack cont
```

## Type System

### Typing Rules

```lean
-- Typing judgment: Γ ⊢ expr : T
-- Γ is the type environment (variable → type)

-- Atom
axiom type_var : ∀ Γ x T,
  Γ(x) = some T →
  Γ ⊢ (atom (var x)) : T

-- Binary operation
axiom type_binop_arith : ∀ Γ x y,
  Γ ⊢ atom x : num →
  Γ ⊢ atom y : num →
  Γ ⊢ binop add x y : num

-- Array indexing
axiom type_arr_get : ∀ Γ arr idx T,
  Γ ⊢ atom arr : arr T →
  Γ ⊢ atom idx : num →
  Γ ⊢ arr_get arr idx : T

-- Function call
axiom type_call : ∀ Γ f args T1 ... Tn Tret,
  Γ ⊢ atom f : fn [T1, ..., Tn] Tret →
  Γ ⊢ atom arg1 : T1 →
  ...
  Γ ⊢ atom argn : Tn →
  Γ ⊢ call f [arg1, ..., argn] : Tret
```

### Type Safety Theorem

```lean
-- Progress
theorem progress : ∀ s : State,
  well_typed s →
  (is_final s ∨ ∃ s', s ⟶ s')

-- Preservation  
theorem preservation : ∀ s s',
  well_typed s →
  s ⟶ s' →
  well_typed s'

-- Corollary: type safety
theorem type_safety :
  well_typed s0 →
  s0 ⟶* sf →
  (is_value sf ∨ ∃ s', sf ⟶ s')
```

**Research basis:** CakeML type soundness, CompCert type preservation.

## Verified Passes on Core IR

### 1. Dead Code Elimination

```lean
-- Remove unused let bindings
def dead_code_elim (stmt: Stmt) : Stmt :=
  match stmt with
  | let x T e; rest =>
    if x ∈ free_vars(rest)
    then let x T e; dead_code_elim(rest)
    else dead_code_elim(rest)
  | _ => stmt

-- Correctness theorem
theorem dead_code_correct : ∀ stmt stmt',
  stmt' = dead_code_elim stmt →
  ⟦stmt⟧ = ⟦stmt'⟧
```

### 2. Constant Folding

```lean
-- Evaluate arithmetic on constants
def const_fold (expr: Expr) : Expr :=
  match expr with
  | binop add (numLit n1) (numLit n2) => atom (numLit (n1 + n2))
  | _ => expr

theorem const_fold_correct : ∀ Γ e e' T,
  Γ ⊢ e : T →
  e' = const_fold e →
  ⟦e⟧ = ⟦e'⟧
```

### 3. Inlining (Small Functions)

```lean
-- Inline function body at call site
def inline (f: FunDef) (call_site: Expr) : Expr :=
  match call_site with
  | call (var f.name) args =>
    if should_inline f
    then substitute f.params args f.body
    else call_site
  | _ => call_site

theorem inline_correct : ∀ f call e',
  e' = inline f call →
  well_formed f →
  ⟦call⟧ = ⟦e'⟧
```

**Research basis:** CakeML inlining (ESOP 2024), CompCert inlining.

## Translation to LLVM IR

### Strategy: Per-Function Translation with Validation

```
Core IR function → LLVM IR function
                 → Validation check (Alive2-style)
                 → If valid, accept; else reject compilation
```

### Mapping

| Core IR | LLVM IR | Notes |
|---------|---------|-------|
| `num` | `double` | IEEE-754 binary64 |
| `bool` | `i1` | LLVM boolean |
| `ptr record` | `{...}*` | Struct pointer |
| `ptr arr` | `{i32, T*}*` | Length + data pointer |
| `ptr closure` | `{void*, void*}*` | Function pointer + environment |
| `binop add` | `fadd` | Floating-point add |
| `binop eq` | `fcmp oeq` | Ordered comparison |
| `call` | `call` | Direct or indirect call |
| `alloc_rec` | `malloc` + `store` | Heap allocation |

### Translation Validation Check

```lean
-- For each Core IR function f and its translation f_llvm:
-- Check refinement: f_llvm refines f

theorem translation_correct : ∀ f_core f_llvm,
  translates f_core f_llvm →
  validates f_core f_llvm = true →
  refines f_llvm f_core

-- Refinement means: for all inputs, 
-- if Core IR produces output v, LLVM IR produces related v'
def refines (f_llvm: LLVM.Fun) (f_core: CoreIR.Fun) : Prop :=
  ∀ inputs : List Value,
    ∃ relate : Value → LLVM.Value → Prop,
      (∀ v, eval_core f_core inputs = some v →
       ∃ v', eval_llvm f_llvm (map lower inputs) = some v' ∧
             relate v v')
```

**Research basis:** R2C2 refinement at LLVM IR level (486/519 proved), Alive2 equivalence checking.

## Memory Management

### Garbage Collector Interface

```lean
-- GC allocates objects, returns heap address
axiom gc_alloc : Heap → Object → Option (Heap × Nat)

-- GC preserves reachable objects (graph isomorphism)
theorem gc_correctness : ∀ heap roots heap',
  gc_collect heap roots = some heap' →
  graph_isomorphism heap roots heap' roots

-- Graph isomorphism: reachable objects preserved
def graph_isomorphism (h1: Heap) (r1: List Nat) 
                      (h2: Heap) (r2: List Nat) : Prop :=
  ∃ f : Nat → Nat,  -- Address mapping
    bijective f ∧
    (∀ addr ∈ reachable h1 r1,
       lookup h2 (f addr) = rename_addrs f (lookup h1 addr))
```

**Research basis:** CertiGC garbage_collect_isomorphism (30,211 Rocq lines).

## Proof Effort Estimate

| Component | Lines of Spec | Lines of Proof | Precedent |
|-----------|---------------|----------------|-----------|
| Core IR syntax | 150 | 0 | CompCert (300-600) |
| Operational semantics | 400 | 2,000 | CompCert Clight (1,100) |
| Type system | 200 | 1,500 | CakeML type soundness |
| Dead code elim | 50 | 500 | CompCert |
| Constant folding | 100 | 1,000 | CompCert |
| Inlining | 150 | 1,500 | CakeML PureCake |
| LLVM translation | 500 | 3,000 | Vellvm precedent |
| **Total** | **1,550** | **9,500** | **~6-12 person-months** |

## Tools and Proof Assistant

**Recommendation: Lean 4**

Reasons:
- Fast compilation (SafeJIT: 502k lines, ~4 weeks with AI agents)
- Modern type theory with definitional equality
- Metaprogramming for proof automation
- Growing ecosystem

**Alternative: Rocq/Coq**
- Larger ecosystem (CompCert, CertiGC, Vellvm)
- More mature tactics (VST for C verification)
- Slower proof checking

## Related Documents

- `01-language-subset.md` — Source language (what maps to Core IR)
- `03-verification-strategy.md` — How to prove the passes
- `demo/core-ir.lean` — Executable Lean 4 prototype

## Sources

- `docs/wiki/concepts/mechanised-semantics.md` (CompCert IRs, CakeML)
- `docs/wiki/sources/compcert-family-deep-dive.md` (CompCert passes)
- `docs/wiki/sources/latest-verified-compilers-2026.md` (SafeJIT, CertiGC)
- `docs/wiki/sources/verified-source-to-source-latest.md` (R2C2, Trivet)
