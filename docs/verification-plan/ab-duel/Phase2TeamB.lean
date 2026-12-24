/-
  Fable Phase 2 Team B: False-Negative Red-Team Kernel Refutations (Zero Proof Holes)
  ===================================================================================
  Core Lean 4 (`Init` + `Std.Tactic.BVDecide`) mechanical refutation suite targeting
  Phase 2 of `babel-js` (`JsMirRefinement.lean` §2, `Phase2TeamA.lean`, `heap.rs`,
  `interp.rs`, `lower.rs`, `cpp_emitter.rs`, `csharp_emitter.rs`, and `z3_smt.rs`):

    1. 64-Bit `BlockId` Exhaustion & Missing `JsMirRefinement` Freshness Invariant
       (`heap.rs:94-106`, `Phase2TeamA.lean:164-180`, `JsMirRefinement.lean:134-149`):
       - Regression refutation of `u64::saturating_add` at `u64::MAX` (stalling `next_id`,
         clobbering live blocks, and reissuing GC-reclaimed `u64::MAX`).
       - Live refutation of unbounded `Nat` totality in `Phase2TeamA.lean:164-180` and
         `JsMirRefinement.lean:138-142` against `heap.rs:94-106` `u64::checked_add` (`none` /
         `Overflowed` / host `expect` panic at `u64::MAX` for all strides `s`).
       - Live refutation of `JsMirRefinement.lean:134-149`: without `AllBelow`, `Heap.alloc`
         overwrites a pre-existing cell at `h.nextId` while `heap_alloc_preserves_existing` holds.
    2. Z3 Translation Validator Label Erasure & Live `smt_ident_seg` `$`/`_` Collision
       (`z3_smt.rs:433-439, 738-778, 814-837, 976-984`, `lexer.rs:203-207`):
       - Regression refutation of positional field/capture label erasure (`AllocRecord` / `MakeClosure`).
       - Live false-negative refutation of `smt_ident_seg` (`z3_smt.rs:433-439`), which maps every
         non-alphanumeric byte to `'_'` so legal JS identifiers `"$x"` and `"_x"` (`lexer.rs:203-207`)
         collide (`"2__x"`), causing `validate_function_opt_z3` to return `UNSAT` when `RecordGet`,
         `AllocRecord`, `RecordSet`, or `MakeClosure` swaps or duplicates `$x` vs `_x`.
    3. Live Out-of-Schema / Anonymous `RecordLit` Effect & Trap Reordering (`lower.rs:126, 629-665`)
       & C++20 Evaluation Order (`cpp_emitter.rs:320, 553`):
       - Live divergence: `lower.rs:126, 647-664` sorts/reorders `RecordLit` value expressions into
         schema order before evaluation, reversing side effects (`["10","20"]` vs `["20","10"]`) and
         erasing pre-trap `stdout` against ECMA-262 (`Node.js`) and `rattle_refines`.
       - Regression refutation of `for`-step `RecordSet` LHS/RHS reversal (with live `cpp_emitter.rs:320, 553`
         `js_arr_set` / `js_arr_get` C++20 `[expr.call]` indeterminately-sequenced arguments).
    4. Nominal Record Collisions & Live `SymSort::Val` Erasure (`lower.rs:126-131`, `z3_smt.rs:394-400, 780-803, 898-905`):
       - Regression refutations of unmangled/unsorted anonymous record naming.
       - Live false-negative refutation of `SymSort::from_mir` (`z3_smt.rs:394-400`), which collapses
         `Str`, `Unit`, `Array(_)`, `Record(_)`, and `Closure` into one sort `Val`, letting `Let` +
         empty `AllocArray` type corruption pass whole-function Z3 TV (`UNSAT`) while breaking C++20/C# 13.
    5. GC Isomorphism Arena & `Z3_T06` `ToInt32` Truncation Gaps (`heap.rs:178-297`, `z3_smt.rs:215-226`):
       - Regression refutation of out-of-arena post-GC `BlockId` relocation + live `Z3_T06` 32-bit
         `ToInt32` wraparound (`idx64 = 2^32` truncating to `0#32`).
    6. Direct Refutations of `Phase2TeamA.lean` (`ReachableSubgraphIso` & `verifyGcGuards`)
       and `interp.rs:281` Raw `<heap#id>` Leak:
       - `Phase2TeamA.lean:530-540, 607-608` omits `AllBelow after.nextId after.entries`, accepting a
         post-GC root at `after.nextId` that violates `WellFormed` and is clobbered by `after.alloc`.
       - `Phase2TeamA.lean:530-540` models `rootsBefore`/`rootsAfter` via unordered membership `b ∈ roots`,
         accepting swapped stack-frame root vectors (`[1, 2]` -> `[2, 1]`) with `addrMap = id`.
       - `interp.rs:156, 281` formats `RuntimeVal::Ptr(id)` as `"<heap#<id>>"`, leaking `SplitMix64`-jittered
         `BlockId`s into `MirProgram` `Print`/`Return` snapshots (`rattle_refines = false`).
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

/-- Current `Heap::try_alloc_with_stride` (`sources/src/ir/heap.rs:94-100`): uses
    `u64::checked_add(stride.max(1))`, returning `none` when `next_id + step` wraps `2^64`. -/
def checkedAdd64 (a b : BlockId64) : Option BlockId64 :=
  if BitVec.ult (a + b) a then none else some (a + b)

def Heap64.tryAllocWithStride (h : Heap64) (payload : Nat) (stride : BlockId64) :
    Option (Heap64 × BlockId64) :=
  match checkedAdd64 h.nextId (maxStride1 stride) with
  | none => none
  | some next =>
    some ({ nextId := next, entries := upsert64 h.nextId payload h.entries }, h.nextId)

/-- **Refutation 1c (`heap.rs:94-106` vs `Phase2TeamA.lean:164-180` & `JsMirRefinement.lean:138-142`):**
    For EVERY 64-bit stride `s : BitVec 64`, `tryAllocWithStride` at `u64::MAX` returns `none`
    (`Overflowed` in `interp.rs:242` / `expect` panic in `heap.rs:105`), refuting unconditional
    allocation totality claimed by unbounded `Nat` heap models! -/
theorem checked_add_u64_exhausts_refuting_unbounded_totality (s : BlockId64) :
    ({ nextId := u64Max, entries := [] } : Heap64).tryAllocWithStride 42 s = none := by
  simp only [Heap64.tryAllocWithStride, checkedAdd64]
  by_cases hs : s == 0#64
  · simp only [maxStride1, u64Max, hs, ↓reduceIte]
    decide
  · simp only [maxStride1, u64Max, hs, Bool.false_eq_true, ↓reduceIte]
    unfold BlockId64 at s hs
    have hNe : s ≠ 0#64 := by
      intro hEq
      subst hEq
      exact hs rfl
    have hUlt : BitVec.ult (0xFFFFFFFFFFFFFFFF#64 + s) 0xFFFFFFFFFFFFFFFF#64 = true := by
      bv_decide
    simp [hUlt]

/-- Exact replica of `JsMirRefinement.Heap` (`JsMirRefinement.lean:134-142`). -/
structure RefinementHeap where
  nextId : Nat
  cells : Nat → Option (List Int)

def RefinementHeap.alloc (h : RefinementHeap) (elems : List Int) : RefinementHeap × Nat :=
  let bid := h.nextId
  ({ nextId := bid + 1
   , cells := fun k => if k == bid then some elems else h.cells k }, bid)

/-- **Refutation 1d (`JsMirRefinement.lean:134-149` Missing `AllBelow` Freshness Gap):**
    Without an explicit `∀ k ≥ h.nextId, h.cells k = none` precondition, `heap_alloc_preserves_existing`
    (`∀ k < h.nextId, ...`) holds even when `h.cells h.nextId` is already occupied, allowing
    `Heap.alloc` to overwrite a live block at `bid = h.nextId`! -/
theorem jsMirRefinement_heap_alloc_overwrites_without_wf :
    ∃ (h : RefinementHeap) (newElems : List Int),
      (∀ k < h.nextId, (h.alloc newElems).1.cells k = h.cells k) ∧
      h.cells (h.alloc newElems).2 = some [100] ∧
      (h.alloc newElems).1.cells (h.alloc newElems).2 = some [200] ∧
      (h.alloc newElems).1.cells (h.alloc newElems).2 ≠ h.cells (h.alloc newElems).2 := by
  let h0 : RefinementHeap :=
    { nextId := 1, cells := fun k => if k == 1 then some [100] else none }
  refine ⟨h0, [200], ?_, rfl, rfl, by decide⟩
  intro k hk
  have hNe : k ≠ 1 := Nat.ne_of_lt hk
  simp [RefinementHeap.alloc, h0, hNe]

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

def isAsciiAlnum (c : Char) : Bool :=
  let n := c.toNat
  (97 ≤ n && n ≤ 122) || (65 ≤ n && n ≤ 90) || (48 ≤ n && n ≤ 57)

/-- Exact model of live `smt_ident_seg` in `sources/src/verify/z3_smt.rs:433-439`:
    maps every non-alphanumeric ASCII char (both `'$'` and `'_'`, valid JS identifier chars in
    `sources/src/frontend/lexer.rs:203-207`) to `'_'`. -/
def smtIdentSeg (s : String) : String :=
  let clean := String.mk (s.data.map (fun c => if isAsciiAlnum c then c else '_'))
  Nat.repr s.data.length ++ "_" ++ clean

def z3CurrentRecGetUfName (recName fieldName : String) : String :=
  "uf_recget_" ++ smtIdentSeg recName ++ "_" ++ smtIdentSeg fieldName ++ "_F64"

def z3CurrentMkRecUfName (recName : String) (fieldNames : List String) : String :=
  let flabels := fieldNames.map (fun fn => smtIdentSeg fn ++ "_F64")
  "uf_mkrec_" ++ smtIdentSeg recName ++ "__" ++ String.intercalate "_" flabels

def z3CurrentEncodeRecordGet
    (ufInterp : String → Nat → Nat → Int) (w0 recVal : Nat)
    (recName fieldName : String) : Int :=
  ufInterp (z3CurrentRecGetUfName recName fieldName) w0 recVal

def z3CurrentEncodeAllocRecord
    (ufAllocStep : Nat → Nat) (ufMkInterp : String → Nat → List Int → Nat)
    (w0 : Nat) (recName : String) (fields : List (String × Int)) : Nat × Nat :=
  (ufAllocStep w0,
   ufMkInterp (z3CurrentMkRecUfName recName (fields.map Prod.fst)) w0 (fields.map Prod.snd))

/-- **Refutation 2d (Live `z3_smt.rs:433-439, 738-778` `$`/`_` Sanitizer Collision False Negative):**
    Legal JS identifiers `"$x"` and `"_x"` (`lexer.rs:203-207`) both sanitize to `"2__x"` under
    `smt_ident_seg`, so `validate_function_opt_z3` emits bit-identical `uf_recget_*` and `uf_mkrec_*`
    terms (`UNSAT` across ALL Z3 models) when `RecordGet` swaps `r.$x` -> `r._x` or `AllocRecord`
    swaps `[("$x", 10), ("_x", 20)]` -> `[("_x", 10), ("$x", 20)]`, while `JS-MIR` flips `10` to `20`! -/
theorem z3_smt_ident_seg_dollar_underscore_collision_false_negative :
    ∃ (f1 f2 : String) (origFields candFields : List (String × Int)),
      f1 ≠ f2 ∧
      smtIdentSeg f1 = "2__x" ∧
      smtIdentSeg f1 = smtIdentSeg f2 ∧
      (∀ ufGet w0 recVal,
        z3CurrentEncodeRecordGet ufGet w0 recVal "Dual" f1 =
        z3CurrentEncodeRecordGet ufGet w0 recVal "Dual" f2) ∧
      (∀ ufStep ufMk w0,
        z3CurrentEncodeAllocRecord ufStep ufMk w0 "Dual" origFields =
        z3CurrentEncodeAllocRecord ufStep ufMk w0 "Dual" candFields) ∧
      mirEvalAllocRecordGet origFields f1 = .ok 10 ∧
      mirEvalAllocRecordGet origFields f2 = .ok 20 ∧
      mirEvalAllocRecordGet candFields f1 = .ok 20 ∧
      mirEvalAllocRecordGet origFields f1 ≠ mirEvalAllocRecordGet candFields f1 := by
  refine ⟨"$x", "_x", [("$x", 10), ("_x", 20)], [("_x", 10), ("$x", 20)],
    by decide, by decide, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · intro ufGet w0 recVal
    have hUf : z3CurrentRecGetUfName "Dual" "$x" = z3CurrentRecGetUfName "Dual" "_x" := by decide
    simp [z3CurrentEncodeRecordGet, hUf]
  · intro ufStep ufMk w0
    have hMk : z3CurrentMkRecUfName "Dual" ["$x", "_x"] =
               z3CurrentMkRecUfName "Dual" ["_x", "$x"] := by decide
    simp [z3CurrentEncodeAllocRecord, hMk]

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

inductive FullMirTy where
  | num
  | bool
  | str
  | unit
  | array (elem : FullMirTy)
  | record (name : String)
  deriving DecidableEq, Repr

inductive Z3SymSort where
  | f64
  | boolSort
  | val
  deriving DecidableEq, Repr

/-- Exact live `SymSort::from_mir` (`sources/src/verify/z3_smt.rs:394-400`): collapses `Str`,
    `Unit`, `Array(_)`, `Record(_)`, and `Closure` into one untyped SMT sort `Val`. -/
def z3SymSortFromMir : FullMirTy → Z3SymSort
  | .num => .f64
  | .bool => .boolSort
  | _ => .val

def z3SymSortName : Z3SymSort → String
  | .f64 => "F64"
  | .boolSort => "Bool"
  | .val => "Val"

/-- Exact whole-function `MirStmt::Let` + empty `MirExpr::AllocArray` encoding (`z3_smt.rs:780-803, 898-905`):
    checks only `SymSort::from_mir(letTy) == SymSort::Val` and names the UF `uf_mkarr_<es>_0`. -/
def z3EncodeEmptyArrayLet (letTy elemTy : FullMirTy) : Option (String × Z3SymSort) :=
  if z3SymSortFromMir letTy == .val then
    some ("uf_mkarr_" ++ z3SymSortName (z3SymSortFromMir elemTy) ++ "_0", .val)
  else
    none

def mirWellTypedEmptyArrayLet (declaredRecords : List String) (letTy elemTy : FullMirTy) : Bool :=
  (letTy == .array elemTy) &&
  match elemTy with
  | .record r => declaredRecords.contains r
  | _ => true

/-- **Refutation 4c (Live `z3_smt.rs:394-400, 794-795, 898-905` `SymSort::Val` Erasure False Negative):**
    Corrupting `let xs: Array<string> = []` into `let xs: string = ([] : Array<Rec_Bogus>)`
    produces the exact same `("uf_mkarr_Val_0", Val)` SMT encoding (`UNSAT` in whole-function Z3 TV),
    while breaking MIR/C++20/C# 13 static well-typedness! -/
theorem z3_symsort_val_erasure_accepts_ill_typed_mir_candidate :
    ∃ (origLet origElem candLet candElem : FullMirTy),
      mirWellTypedEmptyArrayLet [] origLet origElem = true ∧
      mirWellTypedEmptyArrayLet [] candLet candElem = false ∧
      z3EncodeEmptyArrayLet origLet origElem = some ("uf_mkarr_Val_0", .val) ∧
      z3EncodeEmptyArrayLet origLet origElem = z3EncodeEmptyArrayLet candLet candElem := by
  exact ⟨.array .str, .str, .str, .record "UndeclaredBogus",
    by decide, by decide, rfl, rfl⟩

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

/-! ## Section 6: Direct Kernel Refutations of `Phase2TeamA.lean` (`ReachableSubgraphIso`
    & `verifyGcGuards`) and `interp.rs:281` Raw `<heap#id>` `SplitMix64` Leak -/

inductive TeamAObj where
  | array (elems : List Nat)
  | ptrNode (child : Nat)
  deriving DecidableEq, Repr

def TeamAObj.children : TeamAObj → List Nat
  | .array _ => []
  | .ptrNode c => [c]

def TeamAObj.mapPtr (f : Nat → Nat) : TeamAObj → TeamAObj
  | .array xs => .array xs
  | .ptrNode c => .ptrNode (f c)

structure TeamAHeap where
  nextId : Nat
  entries : List (Nat × TeamAObj)
  deriving DecidableEq, Repr

def teamALookup (id : Nat) : List (Nat × TeamAObj) → Option TeamAObj
  | [] => none
  | (k, o) :: rest => if k == id then some o else teamALookup id rest

def TeamAHeap.get (h : TeamAHeap) (id : Nat) : Option TeamAObj :=
  teamALookup id h.entries

def TeamAHeap.liveCount (h : TeamAHeap) : Nat := h.entries.length

def TeamANoDup : List (Nat × TeamAObj) → Prop
  | [] => True
  | (k, _) :: rest => teamALookup k rest = none ∧ TeamANoDup rest

def TeamAAllBelow (bound : Nat) : List (Nat × TeamAObj) → Prop
  | [] => True
  | (k, _) :: rest => k < bound ∧ TeamAAllBelow bound rest

def TeamAHeap.WellFormed (h : TeamAHeap) : Prop :=
  TeamANoDup h.entries ∧ TeamAAllBelow h.nextId h.entries

def TeamAHeap.alloc (h : TeamAHeap) (o : TeamAObj) : TeamAHeap × Nat :=
  ({ nextId := h.nextId + 1, entries := (h.nextId, o) :: h.entries }, h.nextId)

inductive TeamAReach (h : TeamAHeap) (roots : List Nat) : Nat → Prop where
  | root (b : Nat) (o : TeamAObj) :
      b ∈ roots → h.get b = some o → TeamAReach h roots b
  | step (b c : Nat) (ob oc : TeamAObj) :
      TeamAReach h roots b → h.get b = some ob → c ∈ ob.children → h.get c = some oc →
      TeamAReach h roots c

/-- Exact mirror of `ReachableSubgraphIso` from `Phase2TeamA.lean:530-540`:
    checks `nextId_monotone`, `fwd_reach`, `rev_surj`, `inj_on_reach`, `obj_preserved`,
    and `no_unreachable_garbage`, while OMITTING both `after.WellFormed` (`a < after.nextId`)
    and positional root-vector order (`rootsAfter = rootsBefore.map addrMap`)! -/
structure TeamAReachableSubgraphIso (before after : TeamAHeap)
    (rootsBefore rootsAfter : List Nat) (reachableCountBefore : Nat)
    (addrMap : Nat → Nat) : Prop where
  nextId_monotone : before.nextId ≤ after.nextId
  fwd_reach : ∀ b, TeamAReach before rootsBefore b → TeamAReach after rootsAfter (addrMap b)
  rev_surj : ∀ a, TeamAReach after rootsAfter a → ∃ b, TeamAReach before rootsBefore b ∧ addrMap b = a
  inj_on_reach : ∀ b1 b2, TeamAReach before rootsBefore b1 → TeamAReach before rootsBefore b2 →
      addrMap b1 = addrMap b2 → b1 = b2
  obj_preserved : ∀ b, TeamAReach before rootsBefore b →
      after.get (addrMap b) = (before.get b).map (TeamAObj.mapPtr addrMap)
  no_unreachable_garbage : after.liveCount = reachableCountBefore

/-- Exact mirror of `verifyGcGuards` from `Phase2TeamA.lean:607-608`. -/
def teamAVerifyGcGuards (before after : TeamAHeap) (revLen : Nat) : Bool :=
  decide (before.nextId ≤ after.nextId) && decide (after.liveCount = revLen)

theorem singleLeaf_reach_eq {h : TeamAHeap} {r : Nat} {xs : List Nat}
    (hGet : h.get r = some (.array xs)) {k : Nat} (hr : TeamAReach h [r] k) : k = r := by
  induction hr with
  | root b _ hMem _ =>
    simp at hMem
    exact hMem
  | step b c ob _ _ hbGet hcChild _ ih =>
    subst ih
    rw [hGet] at hbGet
    injection hbGet with hOb
    subst hOb
    nomatch hcChild

/-- **Refutation 6a (`Phase2TeamA.lean:530-540, 607-608` Missing `AllBelow` Post-GC Arena Bound):**
    Even though `heap.rs:232-237` checks `a_id < after.next_id`, Team A's `ReachableSubgraphIso`
    and `verifyGcGuards` BOTH omit `after.WellFormed` (`a < after.nextId`): a relocating GC moving
    root `5` to `10 = after.nextId` satisfies ALL 6 fields of `ReachableSubgraphIso` and
    `verifyGcGuards = true`, yet violates `after.WellFormed` and has its live root `10` overwritten
    by the very next `after.alloc`! -/
theorem teamA_reachableSubgraphIso_accepts_out_of_arena_and_clobbers_root :
    ∃ (before after : TeamAHeap) (addrMap : Nat → Nat),
      before.WellFormed ∧
      TeamAReachableSubgraphIso before after [5] [10] 1 addrMap ∧
      teamAVerifyGcGuards before after 1 = true ∧
      ¬ after.WellFormed ∧
      after.get 10 = some (.array [42]) ∧
      (after.alloc (.array [999])).1.get 10 = some (.array [999]) ∧
      (after.alloc (.array [999])).1.get 10 ≠ after.get 10 := by
  let before : TeamAHeap := { nextId := 10, entries := [(5, .array [42])] }
  let after : TeamAHeap := { nextId := 10, entries := [(10, .array [42])] }
  let addrMap : Nat → Nat := fun b => if b == 5 then 10 else b
  refine ⟨before, after, addrMap, ?_, ?_, rfl, ?_, rfl, rfl, by decide⟩
  · exact ⟨⟨rfl, trivial⟩, ⟨by decide, trivial⟩⟩
  · refine ⟨Nat.le_refl 10, ?_, ?_, ?_, ?_, rfl⟩
    · intro b hb
      have hb5 := singleLeaf_reach_eq (rfl : before.get 5 = some (.array [42])) hb
      subst hb5
      exact TeamAReach.root 10 (.array [42]) (List.Mem.head _) rfl
    · intro a ha
      have ha10 := singleLeaf_reach_eq (rfl : after.get 10 = some (.array [42])) ha
      subst ha10
      exact ⟨5, TeamAReach.root 5 (.array [42]) (List.Mem.head _) rfl, rfl⟩
    · intro b1 b2 hb1 hb2 _
      rw [singleLeaf_reach_eq (rfl : before.get 5 = some (.array [42])) hb1,
          singleLeaf_reach_eq (rfl : before.get 5 = some (.array [42])) hb2]
    · intro b hb
      rw [singleLeaf_reach_eq (rfl : before.get 5 = some (.array [42])) hb]
      rfl
  · intro hWf
    exact Nat.lt_irrefl 10 hWf.2.1

theorem teamAReach_perm (h : TeamAHeap) {r1 r2 : List Nat}
    (hPerm : ∀ x, x ∈ r1 ↔ x ∈ r2) {k : Nat} (hr : TeamAReach h r1 k) :
    TeamAReach h r2 k := by
  induction hr with
  | root b o hMem hbGet => exact TeamAReach.root b o ((hPerm b).mp hMem) hbGet
  | step b c ob oc _ hbGet hcChild hcGet ih =>
    exact TeamAReach.step b c ob oc ih hbGet hcChild hcGet

/-- **Refutation 6b (`Phase2TeamA.lean:530-540` Unordered Root-Set False Negative):**
    `ReachableSubgraphIso` models `rootsBefore` and `rootsAfter` only via set membership `b ∈ roots`,
    omitting `rootsAfter = rootsBefore.map addrMap`. A buggy GC that swaps stack-frame root slots
    `[1, 2]` -> `[2, 1]` on a `WellFormed` heap satisfies `ReachableSubgraphIso`, `after.WellFormed`,
    and `verifyGcGuards = true` under `addrMap = id`, while corrupting local slot `0` from `[10]` to `[20]`! -/
theorem teamA_reachableSubgraphIso_accepts_swapped_stack_roots :
    ∃ (h : TeamAHeap) (rootsBefore rootsAfter : List Nat) (slot0Before slot0After : Nat),
      h.WellFormed ∧
      rootsBefore = [slot0Before, slot0After] ∧
      rootsAfter = [slot0After, slot0Before] ∧
      TeamAReachableSubgraphIso h h rootsBefore rootsAfter 2 id ∧
      teamAVerifyGcGuards h h 2 = true ∧
      h.get slot0Before = some (.array [10]) ∧
      h.get slot0After = some (.array [20]) ∧
      h.get slot0Before ≠ h.get slot0After := by
  let h : TeamAHeap := { nextId := 3, entries := [(1, .array [10]), (2, .array [20])] }
  have hPerm12 : ∀ x : Nat, x ∈ ([1, 2] : List Nat) ↔ x ∈ ([2, 1] : List Nat) := by
    intro x
    simp [Or.comm]
  refine ⟨h, [1, 2], [2, 1], 1, 2, ?_, rfl, rfl, ?_, rfl, rfl, rfl, by decide⟩
  · exact ⟨⟨rfl, ⟨rfl, trivial⟩⟩, ⟨by decide, ⟨by decide, trivial⟩⟩⟩
  · refine ⟨Nat.le_refl 3, ?_, ?_, ?_, ?_, rfl⟩
    · intro b hb
      exact teamAReach_perm h hPerm12 hb
    · intro a ha
      exact ⟨a, teamAReach_perm h (fun x => (hPerm12 x).symm) ha, rfl⟩
    · intro _ _ _ _ hEq
      exact hEq
    · intro b _
      rw [id]
      cases h.get b with
      | none => rfl
      | some o => cases o <;> rfl

/-- Exact `Vm::format_val` pointer formatting (`sources/src/ir/interp.rs:156, 281`):
    `RuntimeVal::Ptr(id) => format!("<heap#{id}>")`. -/
def formatMirPtr (initId : Nat) : TraceSnap :=
  { stdout := ["<heap#" ++ Nat.repr initId ++ ">"], outcome := .exited [] }

/-- **Refutation 6c (`interp.rs:156, 281` Raw `<heap#id>` Leak Under `SplitMix64` Jitter):**
    On general `MirProgram`s that `Print` or `Return` a heap pointer (`RuntimeVal::Ptr`),
    two distinct `SplitMix64` initial `BlockId` bases (`17` vs `43`) emit different raw addresses
    (`"<heap#17>"` vs `"<heap#43>"`), failing `rattle_refines`! -/
theorem mir_print_ptr_breaks_splitmix64_seed_invariance :
    ∃ (initId1 initId2 : Nat),
      1 ≤ initId1 ∧ initId1 ≤ 64 ∧
      1 ≤ initId2 ∧ initId2 ≤ 64 ∧
      formatMirPtr initId1 ≠ formatMirPtr initId2 ∧
      rattleRefines (formatMirPtr initId1) (formatMirPtr initId2) = false := by
  exact ⟨17, 43, by omega, by omega, by omega, by omega, by decide, by decide⟩

end FableP2TeamB

#print axioms FableP2TeamB.u64_saturating_add_stalls_for_all_strides
#print axioms FableP2TeamB.u64_saturating_stride_breaks_monotonicity_and_clobbers_live
#print axioms FableP2TeamB.u64_saturating_heap_reissues_reclaimed_block_after_gc
#print axioms FableP2TeamB.checked_add_u64_exhausts_refuting_unbounded_totality
#print axioms FableP2TeamB.jsMirRefinement_heap_alloc_overwrites_without_wf
#print axioms FableP2TeamB.z3EncodeAllocRecordGet_ignores_field_names
#print axioms FableP2TeamB.z3_alloc_record_field_swap_false_negative
#print axioms FableP2TeamB.z3_alloc_record_duplicate_key_crash_false_negative
#print axioms FableP2TeamB.z3_make_closure_capture_swap_false_negative
#print axioms FableP2TeamB.z3_smt_ident_seg_dollar_underscore_collision_false_negative
#print axioms FableP2TeamB.record_lit_out_of_schema_reorders_effects
#print axioms FableP2TeamB.record_lit_out_of_schema_erases_pre_trap_stdout
#print axioms FableP2TeamB.cpp_for_step_record_set_reverses_eval_order
#print axioms FableP2TeamB.anon_rec_field_type_collision
#print axioms FableP2TeamB.anon_rec_reordered_fields_nominal_mismatch
#print axioms FableP2TeamB.z3_symsort_val_erasure_accepts_ill_typed_mir_candidate
#print axioms FableP2TeamB.verify_gc_iso_accepts_out_of_arena_relocation_clobbered_by_alloc
#print axioms FableP2TeamB.z3_t06_bv32_guard_universal_wraparound
#print axioms FableP2TeamB.z3_t06_bv32_guard_misses_toInt32_wraparound
#print axioms FableP2TeamB.teamA_reachableSubgraphIso_accepts_out_of_arena_and_clobbers_root
#print axioms FableP2TeamB.teamA_reachableSubgraphIso_accepts_swapped_stack_roots
#print axioms FableP2TeamB.mir_print_ptr_breaks_splitmix64_seed_invariance
