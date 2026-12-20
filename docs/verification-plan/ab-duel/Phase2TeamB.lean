/-
  Fable Phase 2 Team B: False-Negative Red-Team Kernel Refutations (Zero Proof Holes)
  ===================================================================================
  Core Lean 4 (`Init` + `Std.Tactic.BVDecide`) mechanical refutation suite targeting
  Phase 2 of `babel-js` (`heap.rs`, `interp.rs`, `lower.rs`, `cpp_emitter.rs`,
  `csharp_emitter.rs`, `z3_smt.rs`, and Team A's idealized `Nat` heap assumptions):

    1. `u64` Saturation Overflow in `Heap::alloc_with_stride` (`sources/src/ir/heap.rs:94-99`):
       - Refutes Team A's unbounded `Nat` monotonicity/freshness/post-GC non-collision claims
         on actual 64-bit `u64::saturating_add`: at `u64::MAX`, `next_id` stalls, consecutive
         allocations alias (`id1 = id2`), live blocks are overwritten, and GC-reclaimed
         `u64::MAX` is reissued on the next allocation.
    2. Z3 Translation Validator Field & Capture Label Erasure (`sources/src/verify/z3_smt.rs:717-742, 767-793`):
       - `SymEncoder::encode_expr` discards field names in `AllocRecord` (`for (_, fe) in fields`)
         and capture names/`env_record` in `MakeClosure` (`for (_, ce) in captures`), producing
         identical SMT terms (`UNSAT` false negative) when field/capture labels are swapped or
         duplicated while `JS-MIR` runtime changes return values or crashes.
    3. Out-of-Schema `RecordLit` Effect & Trap Reordering (`sources/src/ir/lower.rs:614-651`)
       + C++20 `for`-Step `RecordSet` Evaluation Reversal (`sources/src/backend/cpp_emitter.rs:367`):
       - `lower.rs` reorders `RecordLit` value expressions into schema order without let-binding
         side effects in source order, diverging from ECMA-262 (`Node.js` returns `1020` vs
         `JS-MIR`/`C++20`/`C# 13` `2010`, and erasing pre-trap `stdout` against `rattle_refines`).
       - `cpp_emitter.rs:367` emits `(rec)->f = val` in `for`-step, which in C++20 `[expr.ass]`
         evaluates `val` before `rec` (opposite of `interp.rs:383`).
    4. Anonymous & Structural Record Nominal Collisions (`sources/src/ir/lower.rs:93-120`):
       - `AnonRec_<fields>` keys only by field names in appearance order, colliding `{v: number}`
         with `{v: string}` on `"AnonRec_v"` and splitting compatible `{x: number, y: number}`
         vs `{y: number, x: number}` into incompatible nominal C++20/C# 13 structs.
    5. `verify_gc_isomorphism` Out-of-Arena Blind Spot (`sources/src/ir/heap.rs:171-278`)
       & `Z3_T06` `ToInt32` Wraparound Gap (`sources/src/verify/z3_smt.rs:206-218`):
       - `verify_gc_isomorphism` omits `a_id < after.next_id`, accepting a relocated post-GC
         block at `after.next_id` that is immediately clobbered by the next `after.alloc`.
       - `Z3_T06` checks only 32-bit `BitVec 32` bounds, missing `2^32 -> 0` `ToInt32` wraparound.
-/

import Std.Tactic.BVDecide

namespace FableP2TeamB

/-! ## Section 1: `u64::saturating_add` Overflow in `Heap::alloc_with_stride` (`heap.rs:94-99`) -/

abbrev BlockId64 := BitVec 64

inductive Val64 where
  | num (n : Nat)
  | ptr (id : BlockId64)
  deriving DecidableEq, Repr

def jsStrictEq64 : Val64 → Val64 → Bool
  | .num a, .num b => a == b
  | .ptr a, .ptr b => a == b
  | _, _ => false

def u64Max : BlockId64 := 0xFFFFFFFFFFFFFFFF#64

/-- Exact `u64::saturating_add` semantics from Rust `sources/src/ir/heap.rs:96`. -/
def saturatingAdd64 (a b : BlockId64) : BlockId64 :=
  if BitVec.ult (a + b) a then u64Max else a + b

def maxStride1 (s : BlockId64) : BlockId64 :=
  if s == 0#64 then 1#64 else s

structure Heap64 where
  nextId : BlockId64
  entries : List (BlockId64 × Nat)
  deriving DecidableEq, Repr

def lookup64 (id : BlockId64) : List (BlockId64 × Nat) → Option Nat
  | [] => none
  | (k, v) :: rest => if k == id then some v else lookup64 id rest

def upsert64 (id : BlockId64) (v : Nat) : List (BlockId64 × Nat) → List (BlockId64 × Nat)
  | [] => [(id, v)]
  | (k, old) :: rest => if k == id then (id, v) :: rest else (k, old) :: upsert64 id v rest

def Heap64.get (h : Heap64) (id : BlockId64) : Option Nat :=
  lookup64 id h.entries

/-- Faithful model of `Heap::alloc_with_stride` (`heap.rs:94-99`): `BTreeMap::insert` overwrites
    existing keys when `next_id` saturates at `u64::MAX`. -/
def Heap64.allocWithStride (h : Heap64) (payload : Nat) (stride : BlockId64) : Heap64 × BlockId64 :=
  let id := h.nextId
  let next := saturatingAdd64 h.nextId (maxStride1 stride)
  ({ nextId := next, entries := upsert64 id payload h.entries }, id)

def Heap64.collectGarbage (h : Heap64) (roots : List BlockId64) : Heap64 :=
  { nextId := h.nextId, entries := h.entries.filter (fun p => roots.contains p.1) }

/-- Universal 64-bit `bv_decide` stall theorem: for EVERY stride `s : BitVec 64` (including all
    `SplitMix64` strides `1..=8`), `saturatingAdd64 u64Max (maxStride1 s) = u64Max`, refuting
    strict `BlockId` monotonicity (`next_id < next_id'`) on 64-bit machine words! -/
theorem u64_saturating_add_stalls_for_all_strides (s : BlockId64) :
    saturatingAdd64 u64Max (maxStride1 s) = u64Max ∧
    BitVec.ult u64Max (saturatingAdd64 u64Max (maxStride1 s)) = false := by
  by_cases hs : s == 0#64
  · simp only [saturatingAdd64, maxStride1, u64Max, hs, ↓reduceIte]
    decide
  · simp only [saturatingAdd64, maxStride1, u64Max, hs, Bool.false_eq_true, ↓reduceIte]
    have hNe : s ≠ 0#64 := by
      intro hEq
      subst hEq
      exact hs rfl
    bv_decide

/-- **Refutation 1a (`heap.rs:96`):** Starting from `Heap::new(1)` with `stride = u64::MAX`
    (or `Heap::new(u64::MAX)`), `saturating_add` stalls `next_id` at `u64::MAX`: two distinct
    subsequent allocations return identical `BlockId`s (`jsStrictEq64 = true ≠ false`) and the
    second silently clobbers the live payload of the first (`some 200 ≠ some 100`). -/
theorem u64_saturating_stride_breaks_monotonicity_and_clobbers_live :
    ∃ (h0 : Heap64) (s0 : BlockId64) (v1 v2 : Nat),
      h0 = { nextId := 1#64, entries := [] } ∧
      v1 ≠ v2 ∧
      let (h1, _) := h0.allocWithStride 0 s0
      let (h2, id1) := h1.allocWithStride v1 1#64
      let (h3, id2) := h2.allocWithStride v2 1#64
      BitVec.ult h2.nextId h3.nextId = false ∧
      id1 = id2 ∧
      jsStrictEq64 (.ptr id1) (.ptr id2) ≠ false ∧
      h2.get id1 = some v1 ∧
      h3.get id1 = some v2 ∧
      h3.get id1 ≠ h2.get id1 := by
  refine ⟨{ nextId := 1#64, entries := [] }, u64Max, 100, 200, rfl, by decide, ?_⟩
  decide

/-- **Refutation 1b (`heap.rs:96, 156`):** At `u64::MAX`, `collect_garbage(&[])` sweeps a dead
    block `id1 = u64::MAX`, and the very next `alloc` **reissues** the freed `BlockId` `id1`,
    turning a dangling pointer into silent type/value aliasing (`hPost.get id1 ≠ none`). -/
theorem u64_saturating_heap_reissues_reclaimed_block_after_gc :
    ∃ (hInit : Heap64) (vOld vNew : Nat),
      vOld ≠ vNew ∧
      let (hBeforeGc, deadId) := hInit.allocWithStride vOld 1#64
      let hAfterGc := hBeforeGc.collectGarbage []
      let (hPostAlloc, freshId) := hAfterGc.allocWithStride vNew 1#64
      hAfterGc.get deadId = none ∧
      freshId = deadId ∧
      hPostAlloc.get deadId = some vNew ∧
      hPostAlloc.get deadId ≠ hAfterGc.get deadId := by
  refine ⟨{ nextId := u64Max, entries := [] }, 11, 99, by decide, ?_⟩
  decide

/-! ## Section 2: Z3 Translation Validator Field & Capture Label Erasure (`z3_smt.rs:717-793`) -/

inductive MirRes where
  | ok (v : Int)
  | crashMissingField
  deriving DecidableEq, Repr

def assocInsert (k : String) (v : Int) : List (String × Int) → List (String × Int)
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: assocInsert k v rest

def buildRecordMap : List (String × Int) → List (String × Int)
  | [] => []
  | (k, v) :: rest => assocInsert k v (buildRecordMap rest)

def buildRecordMapLeft (fields : List (String × Int)) : List (String × Int) :=
  fields.foldl (fun acc kv => assocInsert kv.1 kv.2 acc) []

def lookupFieldInt (target : String) : List (String × Int) → MirRes
  | [] => .crashMissingField
  | (k, v) :: rest => if k == target then .ok v else lookupFieldInt target rest

/-- Actual `JS-MIR` `AllocRecord` + `RecordGet` semantics (`interp.rs:687-720`):
    inserts `(fname, val)` by field name, then reads `targetField` by name. -/
def mirEvalAllocRecordGet (fields : List (String × Int)) (targetField : String) : MirRes :=
  lookupFieldInt targetField (buildRecordMapLeft fields)

/-- Actual `SymEncoder::encode_expr` for `AllocRecord` + `RecordGet` (`z3_smt.rs:702-742`):
    `for (_, fe) in fields` discards field names, passing `(world, field_vals)` to `uf_mkrec_<rec>`
    and advancing `world` via `uf_alloc_step`. -/
def z3EncodeAllocRecordGet
    (ufAllocStep : Nat → Nat)
    (ufMkrec : Nat → List Int → Nat)
    (ufRecget : Nat → Nat → Int)
    (w0 : Nat)
    (fields : List (String × Int)) : Nat × Int :=
  let wNext := ufAllocStep w0
  let recVal := ufMkrec w0 (fields.map Prod.snd)
  (wNext, ufRecget wNext recVal)

/-- Universal blind-spot lemma: ANY two field lists with the same positional RHS values
    produce bit-for-bit identical Z3 encodings regardless of their field names! -/
theorem z3EncodeAllocRecordGet_ignores_field_names
    (ufAllocStep : Nat → Nat) (ufMkrec : Nat → List Int → Nat) (ufRecget : Nat → Nat → Int)
    (w0 : Nat) (f1 f2 : List (String × Int))
    (hSameVals : f1.map Prod.snd = f2.map Prod.snd) :
    z3EncodeAllocRecordGet ufAllocStep ufMkrec ufRecget w0 f1 =
    z3EncodeAllocRecordGet ufAllocStep ufMkrec ufRecget w0 f2 := by
  simp [z3EncodeAllocRecordGet, hSameVals]

/-- **Refutation 2a (`z3_smt.rs:722` Field-Swap False Negative):**
    `orig` allocates `{ x: 10, y: 20 }` and reads `.x` (`10`); `cand` swaps labels to
    `{ y: 10, x: 20 }` and reads `.x` (`20`). For EVERY Z3 model `(ufAllocStep, ufMkrec, ufRecget)`,
    Z3 sees identical `(world, ret)` (`UNSAT`), yet `JS-MIR` evaluates to `.ok 10 ≠ .ok 20`! -/
theorem z3_alloc_record_field_swap_false_negative :
    ∃ (origFields candFields : List (String × Int)),
      (∀ ufStep ufMk ufGet w0,
        z3EncodeAllocRecordGet ufStep ufMk ufGet w0 origFields =
        z3EncodeAllocRecordGet ufStep ufMk ufGet w0 candFields) ∧
      mirEvalAllocRecordGet origFields "x" = .ok 10 ∧
      mirEvalAllocRecordGet candFields "x" = .ok 20 ∧
      mirEvalAllocRecordGet origFields "x" ≠ mirEvalAllocRecordGet candFields "x" := by
  refine ⟨[("x", 10), ("y", 20)], [("y", 10), ("x", 20)], ?_, by decide, by decide, by decide⟩
  intro ufStep ufMk ufGet w0
  exact z3EncodeAllocRecordGet_ignores_field_names ufStep ufMk ufGet w0 _ _ rfl

/-- **Refutation 2b (`z3_smt.rs:722` Duplicate-Label Crash False Negative):**
    `cand` corrupts `{ x: 10, y: 20 }` into `{ y: 10, y: 20 }`: Z3 still returns `UNSAT`
    across ALL uninterpreted models, while `JS-MIR` crashes with `Missing field 'x'`! -/
theorem z3_alloc_record_duplicate_key_crash_false_negative :
    ∃ (origFields candFields : List (String × Int)),
      (∀ ufStep ufMk ufGet w0,
        z3EncodeAllocRecordGet ufStep ufMk ufGet w0 origFields =
        z3EncodeAllocRecordGet ufStep ufMk ufGet w0 candFields) ∧
      mirEvalAllocRecordGet origFields "x" = .ok 10 ∧
      mirEvalAllocRecordGet candFields "x" = .crashMissingField ∧
      mirEvalAllocRecordGet origFields "x" ≠ mirEvalAllocRecordGet candFields "x" := by
  refine ⟨[("x", 10), ("y", 20)], [("y", 10), ("y", 20)], ?_, by decide, by decide, by decide⟩
  intro ufStep ufMk ufGet w0
  exact z3EncodeAllocRecordGet_ignores_field_names ufStep ufMk ufGet w0 _ _ rfl

/-- Actual `MakeClosure` capture-env evaluation (`interp.rs:583-615` + `lower.rs:769-778`):
    closure body unpacks `cap_a - cap_b` by capture field name. -/
def mirEvalClosureSub (captures : List (String × Int)) : MirRes :=
  let env := buildRecordMapLeft captures
  match lookupFieldInt "cap_a" env, lookupFieldInt "cap_b" env with
  | .ok a, .ok b => .ok (a - b)
  | _, _ => .crashMissingField

def z3EncodeMakeClosure
    (ufAllocStep : Nat → Nat) (ufMkclo : Nat → List Int → Nat)
    (w0 : Nat) (captures : List (String × Int)) : Nat × Nat :=
  (ufAllocStep w0, ufMkclo w0 (captures.map Prod.snd))

/-- **Refutation 2c (`z3_smt.rs:773` `MakeClosure` Capture-Swap False Negative):**
    Swapping `[("cap_a", 10), ("cap_b", 20)]` to `[("cap_b", 10), ("cap_a", 20)]` is accepted
    (`UNSAT`) by Z3 for ALL models while `JS-MIR` flips `-10` to `+10`! -/
theorem z3_make_closure_capture_swap_false_negative :
    ∃ (origCaps candCaps : List (String × Int)),
      (∀ ufStep ufMk w0,
        z3EncodeMakeClosure ufStep ufMk w0 origCaps =
        z3EncodeMakeClosure ufStep ufMk w0 candCaps) ∧
      mirEvalClosureSub origCaps = .ok (-10) ∧
      mirEvalClosureSub candCaps = .ok 10 ∧
      mirEvalClosureSub origCaps ≠ mirEvalClosureSub candCaps := by
  refine ⟨[("cap_a", 10), ("cap_b", 20)], [("cap_b", 10), ("cap_a", 20)], ?_, by decide, by decide, by decide⟩
  intro ufStep ufMk w0
  rfl

/-! ## Section 3: Out-of-Schema `RecordLit` Side-Effect & Trap Reordering (`lower.rs:614-651`)
    and C++20 `for`-Step `RecordSet` Reversal (`cpp_emitter.rs:367`) -/

inductive InitExpr where
  | logAndYield (msg : String) (val : Int)
  | trapOob
  deriving DecidableEq, Repr

inductive ExecOutcome where
  | exited (fields : List (String × Int))
  | panicked
  deriving DecidableEq, Repr

structure TraceSnap where
  stdout : List String
  outcome : ExecOutcome
  deriving DecidableEq, Repr

/-- `rattle_refines` (`interp.rs:104-120`) on `Panicked` vs `Exited` traces. -/
def rattleRefines (spec tgt : TraceSnap) : Bool :=
  match spec.outcome, tgt.outcome with
  | .panicked, .panicked => spec.stdout == tgt.stdout
  | s, t => s == t && spec.stdout == tgt.stdout

def evalInit (stdout : List String) : InitExpr → List String × Option Int
  | .logAndYield msg v => (stdout ++ [msg], some v)
  | .trapOob => (stdout, none)

def evalFieldList (stdout : List String) : List (String × InitExpr) → TraceSnap
  | [] => { stdout := stdout, outcome := .exited [] }
  | (k, e) :: rest =>
    match evalInit stdout e with
    | (st1, none) => { stdout := st1, outcome := .panicked }
    | (st1, some v) =>
      match evalFieldList st1 rest with
      | { stdout := st2, outcome := .panicked } => { stdout := st2, outcome := .panicked }
      | { stdout := st2, outcome := .exited tail } =>
        { stdout := st2, outcome := .exited ((k, v) :: tail) }

/-- ECMA-262 §13.2.5.5 (`Node.js`): evaluates `RecordLit` properties in source syntax order. -/
def evalRecordLitJs (srcFields : List (String × InitExpr)) : TraceSnap :=
  evalFieldList [] srcFields

def findFieldExpr (k : String) : List (String × InitExpr) → Option InitExpr
  | [] => none
  | (k', e) :: rest => if k' == k then some e else findFieldExpr k rest

/-- `lower.rs:631-646`: reorders raw `MirExpr`s to match `schema` order BEFORE evaluation! -/
def reorderBySchema (schema : List String) (srcFields : List (String × InitExpr)) :
    List (String × InitExpr) :=
  schema.filterMap (fun sf => (findFieldExpr sf srcFields).map (fun e => (sf, e)))

def evalRecordLitMir (schema : List String) (srcFields : List (String × InitExpr)) : TraceSnap :=
  evalFieldList [] (reorderBySchema schema srcFields)

/-- **Refutation 3a (`lower.rs:631-646` Side-Effect Reordering):**
    For `type Pt = { x: number, y: number }` and `{ y: log("10", 10), x: log("20", 20) }`,
    Node.js emits `["10", "20"]` whereas `JS-MIR`/`C++20`/`C# 13` emit `["20", "10"]`! -/
theorem record_lit_out_of_schema_reorders_effects :
    ∃ (schema : List String) (srcFields : List (String × InitExpr)),
      (evalRecordLitJs srcFields).stdout = ["10", "20"] ∧
      (evalRecordLitMir schema srcFields).stdout = ["20", "10"] ∧
      evalRecordLitJs srcFields ≠ evalRecordLitMir schema srcFields ∧
      rattleRefines (evalRecordLitJs srcFields) (evalRecordLitMir schema srcFields) = false := by
  refine ⟨["x", "y"], [("y", .logAndYield "10" 10), ("x", .logAndYield "20" 20)],
    by decide, by decide, by decide, by decide⟩

/-- **Refutation 3b (`lower.rs:631-646` Pre-Trap Stdout Erasure):**
    For `{ y: log("BEFORE_TRAP", 1), x: empty[0] }`, Node.js prints `["BEFORE_TRAP"]` then traps,
    while `JS-MIR`/`C++20`/`C# 13` trap immediately with `[]`, violating `rattle_refines`! -/
theorem record_lit_out_of_schema_erases_pre_trap_stdout :
    ∃ (schema : List String) (srcFields : List (String × InitExpr)),
      evalRecordLitJs srcFields = { stdout := ["BEFORE_TRAP"], outcome := .panicked } ∧
      evalRecordLitMir schema srcFields = { stdout := [], outcome := .panicked } ∧
      rattleRefines (evalRecordLitJs srcFields) (evalRecordLitMir schema srcFields) = false := by
  exact ⟨["x", "y"], [("y", .logAndYield "BEFORE_TRAP" 1), ("x", .trapOob)],
    by decide, by decide, by decide⟩

/-- **Refutation 3c (`cpp_emitter.rs:367` `for`-Step `RecordSet` LHS/RHS Reversal):**
    `interp.rs:383` evaluates `record` (LHS) before `value` (RHS), while `cpp_emitter.rs:367`
    emits `(record)->f_x = value` inside `for`-step, which in C++20 `[expr.ass]` evaluates
    `value` (RHS) before `record` (LHS)! -/
def mirForStepRecordSetTrace (lhsEff rhsEff : String) : List String := [lhsEff, rhsEff]
def cppForStepRecordSetTrace (lhsEff rhsEff : String) : List String := [rhsEff, lhsEff]

theorem cpp_for_step_record_set_reverses_eval_order :
    ∃ lhsEff rhsEff : String,
      mirForStepRecordSetTrace lhsEff rhsEff ≠ cppForStepRecordSetTrace lhsEff rhsEff := by
  exact ⟨"eval_record_lhs", "eval_value_rhs", by decide⟩

/-! ## Section 4: Anonymous & Structural Record Nominal Collisions (`lower.rs:93-120`) -/

inductive MirTy where
  | num
  | str
  | bool
  deriving DecidableEq, Repr

/-- Exact `lower.rs:103-104` anonymous record naming: hashes ONLY field names in list order! -/
def lowerAnonRecName (fields : List (String × MirTy)) : String :=
  "AnonRec_" ++ String.intercalate "_" (fields.map Prod.fst)

def structCompat (f1 f2 : List (String × MirTy)) : Bool :=
  f1.length == f2.length &&
  f1.all (fun (k1, t1) =>
    match f2.find? (fun (k2, _) => k1 == k2) with
    | some (_, t2) => t1 == t2
    | none => false)

/-- **Refutation 4a (`lower.rs:103-107` Field-Type Collision on `AnonRec_<name>`):**
    `{ v: number }` and `{ v: string }` have distinct field types (`MirTy.num ≠ MirTy.str`),
    yet `lowerAnonRecName` maps BOTH to `"AnonRec_v"`, corrupting C++20, C# 13, and Z3 sorts! -/
theorem anon_rec_field_type_collision :
    ∃ (r1 r2 : List (String × MirTy)),
      r1 ≠ r2 ∧
      structCompat r1 r2 = false ∧
      lowerAnonRecName r1 = "AnonRec_v" ∧
      lowerAnonRecName r1 = lowerAnonRecName r2 := by
  exact ⟨[("v", .num)], [("v", .str)], by decide, by decide, rfl, rfl⟩

/-- **Refutation 4b (`lower.rs:103-104` + `typecheck.rs:16-24` Reordered Anonymous Record Split):**
    `{ x: number, y: number }` and `{ y: number, x: number }` pass `types_compatible`, yet
    `lowerAnonRecName` emits incompatible C++20/C# 13 nominal types `"AnonRec_x_y" ≠ "AnonRec_y_x"`! -/
theorem anon_rec_reordered_fields_nominal_mismatch :
    ∃ (tDecl tLit : List (String × MirTy)),
      structCompat tDecl tLit = true ∧
      lowerAnonRecName tDecl ≠ lowerAnonRecName tLit := by
  exact ⟨[("x", .num), ("y", .num)], [("y", .num), ("x", .num)], by decide, by decide⟩

/-! ## Section 5: `verify_gc_isomorphism` Out-of-Arena Blind Spot (`heap.rs:171-278`)
    & `Z3_T06` `ToInt32` 32-Bit Truncation Gap (`z3_smt.rs:206-218`) -/

structure ArenaHeap where
  nextId : Nat
  entries : List (Nat × Nat)
  deriving DecidableEq, Repr

def lookupNat (id : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (k, v) :: rest => if k == id then some v else lookupNat id rest

def upsertNat (id v : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(id, v)]
  | (k, old) :: rest => if k == id then (id, v) :: rest else (k, old) :: upsertNat id v rest

def ArenaHeap.get (h : ArenaHeap) (id : Nat) : Option Nat := lookupNat id h.entries

def ArenaHeap.alloc (h : ArenaHeap) (payload : Nat) : ArenaHeap × Nat :=
  ({ nextId := h.nextId + 1, entries := upsertNat h.nextId payload h.entries }, h.nextId)

/-- Faithful single-root scalar-block model of `verify_gc_isomorphism` (`heap.rs:171-278`):
    checks `after.nextId >= before.nextId`, root existence, payload match, and `live_count == 1`,
    while OMITTING `aRoot < after.nextId`! -/
def verifyGcIsoSingleRoot (before after : ArenaHeap) (bRoot aRoot : Nat) : Bool :=
  decide (before.nextId ≤ after.nextId) &&
  match before.get bRoot, after.get aRoot with
  | some vb, some va => (vb == va) && (after.entries.length == 1)
  | _, _ => false

/-- **Refutation 5a (`heap.rs:171-278` Out-of-Arena Post-GC `BlockId` Clobber):**
    A relocating GC moving `bRoot = 5` to `aRoot = 10` (`= after.nextId`) passes
    `verifyGcIsoSingleRoot = true`, and the very next `after.alloc` overwrites `aRoot`! -/
theorem verify_gc_iso_accepts_out_of_arena_relocation_clobbered_by_alloc :
    ∃ (before after : ArenaHeap) (bRoot aRoot freshPayload : Nat),
      verifyGcIsoSingleRoot before after bRoot aRoot = true ∧
      after.get aRoot = some 42 ∧
      (after.alloc freshPayload).1.get aRoot = some freshPayload ∧
      (after.alloc freshPayload).1.get aRoot ≠ after.get aRoot := by
  refine ⟨{ nextId := 10, entries := [(5, 42)] },
          { nextId := 10, entries := [(10, 42)] },
          5, 10, 999, by decide, by decide, by decide, by decide⟩

/-- `Z3_T06` 32-bit guard (`z3_smt.rs:209-216`). -/
@[simp]
def z3T06Guard32 (idx len : BitVec 32) : Bool :=
  BitVec.sle 0#32 len && BitVec.sle 0#32 idx && BitVec.slt idx len

/-- Universal 64-bit `bv_decide` wraparound law: for EVERY non-zero upper 32-bit word `hi ≠ 0#32`
    and positive in-range `len32 > 0`, `idx64 = (zeroExtend 64 hi) <<< 32` is strictly out-of-bounds
    (`ult idx64 (zeroExtend 64 len32) = false`), yet `ToInt32` truncation (`idx64.truncate 32 = 0#32`)
    passes `z3T06Guard32`! -/
theorem z3_t06_bv32_guard_universal_wraparound (hi len32 : BitVec 32)
    (hHi : hi ≠ 0#32)
    (hPosLen : BitVec.slt 0#32 len32 = true) :
    let idx64 : BitVec 64 := (BitVec.zeroExtend 64 hi) <<< 32
    let len64 : BitVec 64 := BitVec.zeroExtend 64 len32
    BitVec.ult idx64 len64 = false ∧
    (BitVec.sle 0#32 len32 && BitVec.sle 0#32 (idx64.truncate 32) && BitVec.slt (idx64.truncate 32) len32) = true := by
  bv_decide

/-- **Refutation 5b (`z3_smt.rs:206-218` `Z3_T06` `ToInt32` Wraparound Gap):**
    64-bit integer `idx64 = 2^32 = 4294967296` is out-of-bounds for `len64 = 2` (`ult = false`),
    yet `ToInt32` truncation (`idx64.truncate 32 = 0#32`) satisfies `z3T06Guard32 = true`! -/
theorem z3_t06_bv32_guard_misses_toInt32_wraparound :
    ∃ (idx64 len64 : BitVec 64),
      idx64 = 0x0000000100000000#64 ∧
      len64 = 0x0000000000000002#64 ∧
      BitVec.ult idx64 len64 = false ∧
      z3T06Guard32 (idx64.truncate 32) (len64.truncate 32) = true ∧
      z3T06Guard32 (idx64.truncate 32) (len64.truncate 32) ≠ BitVec.ult idx64 len64 := by
  exact ⟨0x0000000100000000#64, 0x0000000000000002#64, rfl, rfl, by decide, by decide, by decide⟩

end FableP2TeamB

#print axioms FableP2TeamB.u64_saturating_add_stalls_for_all_strides
#print axioms FableP2TeamB.u64_saturating_stride_breaks_monotonicity_and_clobbers_live
#print axioms FableP2TeamB.u64_saturating_heap_reissues_reclaimed_block_after_gc
#print axioms FableP2TeamB.z3EncodeAllocRecordGet_ignores_field_names
#print axioms FableP2TeamB.z3_alloc_record_field_swap_false_negative
#print axioms FableP2TeamB.z3_alloc_record_duplicate_key_crash_false_negative
#print axioms FableP2TeamB.z3_make_closure_capture_swap_false_negative
#print axioms FableP2TeamB.record_lit_out_of_schema_reorders_effects
#print axioms FableP2TeamB.record_lit_out_of_schema_erases_pre_trap_stdout
#print axioms FableP2TeamB.cpp_for_step_record_set_reverses_eval_order
#print axioms FableP2TeamB.anon_rec_field_type_collision
#print axioms FableP2TeamB.anon_rec_reordered_fields_nominal_mismatch
#print axioms FableP2TeamB.verify_gc_iso_accepts_out_of_arena_relocation_clobbered_by_alloc
#print axioms FableP2TeamB.z3_t06_bv32_guard_universal_wraparound
#print axioms FableP2TeamB.z3_t06_bv32_guard_misses_toInt32_wraparound
