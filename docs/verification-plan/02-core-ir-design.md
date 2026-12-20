# Structured `JS-MIR` Design, Operational Semantics, and Multi-Target Lowering

**Date:** 2026-12-20  
**Based on:** Anthropic Rattle MIR (`rattle/logic/semantics/language/src/Syntax.antt`), CakeML closure conversion, and `babel` canonical IR design

---

## 1. Architectural Role of `JS-MIR`

`JS-MIR` is the **single canonical, explicitly typed, structured intermediate representation** of `babel-js`. Taking direct inspiration from Rattle's MIR (`Syntax.antt`), `JS-MIR` deliberately **preserves structured control flow** (`If`, `While`, `Break`, `Continue`, `Seq`, `Return`) rather than shattering functions into unstructured `goto`/basic-block graphs:

1. **Direct multi-target source emission:** Structured `If`/`While`/`Break`/`Continue` lowers 1-to-1 into clean, idiomatic **C++20** (`emit_cpp`) and **C# 13** (`emit_csharp`) without needing a decompiler/relooper pass (and without relying on the non-existent "LLVM C++/C# backend").
2. **Inductive verification:** Both Lean 4 structural induction (`Complete.lean`, `DCE-Complete.lean`, `JsMirRefinement.lean`) and Z3 Floyd-Hoare verification conditions (`Z3_T01`–`Z3_T12`) operate directly over the structured syntax tree.
3. **Explicit closures & monotonic heap:** Nested functions and mutable captured bindings are lowered via **closure conversion** into closed top-level `MirFunction`s plus explicit heap-allocated environment records stored in a Rattle-style **monotonic `BlockId` heap** (allocation IDs never reused).

---

## 2. `JS-MIR` Abstract Syntax (Matches `sources/src/ir/mod.rs`)

```rust
pub enum MirType {
    Num,                         // IEEE-754 binary64 (f64)
    I32,                         // Signed 32-bit two's-complement integer
    Bool,                        // Boolean
    Str,                         // Immutable string
    Unit,                        // Void / statement completion
    Array(Box<MirType>),         // Heap BlockId -> homogeneous vector
    Record(Vec<(String, MirType)>), // Heap BlockId -> typed field record
    Closure { params: Vec<MirType>, ret: Box<MirType> },
}

pub enum BinOp {
    // IEEE-754 f64 arithmetic & comparison
    Add, Sub, Mul, Div, Rem,
    Eq, Ne, Lt, Le, Gt, Ge,
    // Boolean short-circuit / logical
    And, Or,
    // ECMAScript ToInt32 / ToUint32 bitwise
    BitAnd, BitOr, BitXor, Shl, ShrSigned, ShrUnsigned,
    // String concatenation
    StrConcat,
}

pub enum MirExpr {
    NumLit(f64),
    I32Lit(i32),
    BoolLit(bool),
    StrLit(String),
    UnitLit,
    Var(String),
    Unary { op: UnOp, expr: Box<MirExpr> },
    Binary { op: BinOp, lhs: Box<MirExpr>, rhs: Box<MirExpr> },
    Ternary { cond: Box<MirExpr>, then_e: Box<MirExpr>, else_e: Box<MirExpr> },
    Call { callee: String, args: Vec<MirExpr> },
    MakeClosure { func_name: String, env_fields: Vec<(String, MirExpr)> },
    CallClosure { closure: Box<MirExpr>, args: Vec<MirExpr> },
    AllocArray { elem_ty: MirType, elems: Vec<MirExpr> },
    ArrayGet { array: Box<MirExpr>, index: Box<MirExpr> },
    ArrayLen { array: Box<MirExpr> },
    AllocRecord { record_name: String, fields: Vec<(String, MirExpr)> },
    RecordGet { record: Box<MirExpr>, field: String },
}

pub enum MirStmt {
    Skip,
    Let { name: String, ty: MirType, init: MirExpr },
    Assign { name: String, value: MirExpr },
    ArraySet { array: MirExpr, index: MirExpr, value: MirExpr },
    ArrayPush { array: MirExpr, value: MirExpr },
    RecordSet { record: MirExpr, field: String, value: MirExpr },
    Print { expr: MirExpr },     // Host observable trace (`console.log`)
    Seq(Box<MirStmt>, Box<MirStmt>),
    If { cond: MirExpr, then_s: Box<MirStmt>, else_s: Box<MirStmt> },
    While { cond: MirExpr, step: Option<Box<MirStmt>>, body: Box<MirStmt> },
    Break,
    Continue,
    Return(MirExpr),
}
```

*Note on `While { cond, step, body }`:* Carrying an optional `step` clause directly on `While` allows `for (init; cond; step) { body }` to desugar into `Seq(init, While { cond, step: Some(step), body })` so that `Continue` inside `body` **always** executes `step` before re-evaluating `cond` — preserving exact ECMA-262 `for`-loop `continue` semantics across the interpreter, C++20, and C# 13!

---

## 3. Operational Semantics & Rattle 6-State `ExecStatus`

Every `JS-MIR` execution (under seeded `SplitMix64` nondeterminism for allocation order and `maybe_nan` NaN bit canonicalization, plus deterministic step/call-depth fuel) terminates in an `ExecSnapshot`:

```rust
pub enum ExecStatus {
    Running,
    Deadlocked,
    Panicked(String),   // Deterministic runtime trap (e.g., array OOB, null/freed BlockId)
    Overflowed(String), // Step or recursion-depth budget exhausted
    Exited(i32),        // Clean completion (exit code 0)
    Crashed(String),    // Specification fault / UB (unreachable for well-typed JS-MIR!)
}
```

### Heap & Garbage Collector Model
- **Monotonic `BlockId` Arena (`Heap`):** Every `AllocArray`, `AllocRecord`, or `MakeClosure` increments `next_block_id : u64` monotonically (`Heap.alloc` never reuses an ID).
- **Mark-Compact / Reachability GC (`collect_garbage`):** Traces reachable `BlockId`s from active stack frames and verifies **reachable-subgraph isomorphism** (`verify_gc_isomorphism`) before and after collection — guaranteeing live objects retain identical contents while unreachable blocks are reclaimed.

---

## 4. Verified Optimization Passes on `JS-MIR`

1. **Bottom-Up Constant Folding (`const_fold`):**
   - Folds closed arithmetic, comparison, logical, string, and `ToInt32` bitwise expressions using exact ECMAScript IEEE-754 rules (`NaN === NaN` is `false`; `-0.0 === +0.0` is `true`; `-0.0` sign preserved).
2. **Backward-Liveness Effect-Safe Dead Code Elimination (`dce`):**
   - Computes exact backward live-variable sets `(stmt', live_before) = dce_stmt(stmt, live_after)` from right to left across `Seq(s1, s2)` (fixing the naive left-nested `Seq` bug) and across `While` fixpoints (`live_loop = lfp(...)`).
   - Eliminates `Let`/`Assign` **only** when `!live_after.contains(name) && is_pure_and_trap_free(&rhs)` (never dropping `Call`, `CallClosure`, `ArrayGet` [which can trap on OOB!], or heap mutations).
3. **IEEE-754-Safe Algebraic Simplification (`algebraic_simplify`):**
   - Applies **only** identities proved `UNSAT` in Z3 `QF_FPBV`/`QF_BV`! For example, `b && true -> b`, `b || false -> b`, `(a | 0) | 0 -> a | 0`, and `x + (-0.0) -> x` are sound, whereas `x + 0.0 -> x` (fails at `x = -0.0`!) and `x * 0.0 -> 0.0` (fails at `x = NaN` and `x = -1.0`!) are **forbidden** and tested in our adversarial mutant suite (`M02`, `M03`)!
4. **Fuel-Bounded Pure/Non-Recursive Function Inlining (`inline_small`):**
   - Alpha-renames callee locals uniquely and substitutes single-return non-recursive helper bodies at call sites.

---

## 5. Multi-Target Lowering Mapping (`C++20` & `C# 13`)

| `JS-MIR` Construct | Emitted C++20 (`emit_cpp`) | Emitted C# 13 / .NET 9 (`emit_csharp`) |
|---|---|---|
| `MirType::Num` | `double` (`<cmath>` `std::fmod`, `js_fmt_num`) | `double` (`%` matches IEEE-754 `fmod`, `JsRt.FmtNum`) |
| `BinOp::BitAnd` / `BitOr` / `BitXor` | `js_bit_and(a, b)` via `js_to_int32(double)` (ECMA-262 §7.1.6 modulo $2^{32}$ conversion) | `JsRt.BitAnd(a, b)` via `JsRt.ToInt32(double)` |
| `BinOp::Shl` / `ShrSigned` / `ShrUnsigned` | `(double)((int32_t)((uint32_t)js_to_int32(a) << (js_to_uint32(b) & 31u)))` / `(double)((uint32_t)js_to_uint32(a) >> (js_to_uint32(b) & 31u))` | `(double)(JsRt.ToInt32(a) << (int)(JsRt.ToUint32(b) & 31u))` / `(double)(JsRt.ToUint32(a) >> (int)(JsRt.ToUint32(b) & 31u))` |
| `AllocArray` / `ArrayGet` / `ArraySet` | `std::shared_ptr<std::vector<T>>` + bounds-checked `js_arr_get` (`std::exit(101)` on OOB/neg/non-int index) | `List<T>` + bounds-checked `JsRt.ArrGet` (`Environment.Exit(101)` on OOB/neg/non-int index) |
| `AllocRecord` | Generated `struct Rec_Name { ... };` wrapped in `std::shared_ptr<Rec_Name>` | Generated `sealed class Rec_Name { ... }` on CLR GC heap |
| `MakeClosure` / `CallClosure` | `std::function<Ret(Args...)>` capturing `std::shared_ptr` mutable cells | `Func<Args..., Ret>` / `Action<...>` capturing mutable cell objects |
| `While { cond, step, body }` | `for (; cond; step) { body }` (preserves `continue` -> `step`!) | `for (; cond; step) { body }` (preserves `continue` -> `step`!) |

---

## Related Documents

- [`01-language-subset.md`](01-language-subset.md) — Accepted Typed JavaScript surface syntax
- [`03-verification-strategy.md`](03-verification-strategy.md) — Lean 4 + Z3 + 4-way refinement verification
- [`phase0-implementation/DCE-Complete.lean`](phase0-implementation/DCE-Complete.lean) & [`phase5-verification/JsMirRefinement.lean`](phase5-verification/JsMirRefinement.lean) — Mechanized proofs
