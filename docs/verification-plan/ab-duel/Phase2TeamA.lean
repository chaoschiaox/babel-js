/-
  Fable Phase 2 Team A: True-Positive & Non-Vacuity Kernel Proofs (Zero Proof Holes)
  ==================================================================================
  Core Lean 4 (`Init` + `Std.Tactic.BVDecide`) constructive formalization for Phase 2 of
  `babel-js` (`sources/src/ir/heap.rs`, `sources/src/ir/interp.rs`, `sources/src/verify/z3_smt.rs`):

    1. Monotonic `BlockId` Heap (`allocWithStride` & 64-bit checked `tryAllocWithStride`):
       - Freshness (`h.get h.nextId = none`), strict `nextId` growth, older-block preservation,
         `WellFormed` / `WellFormed64` invariant preservation, deterministic `none` on `u64::MAX`
         exhaustion, and `bv_decide` 64-bit `checked_add(stride.max(1))` strict growth.
    2. Executable Constructive Mark-Sweep GC & CertiGC Isomorphism (`Array`, `Record`, `Closure`):
       - Iterative monotone fixed-point marker `execReach` proved equivalent (`iff`) to inductive
         multi-hop graph reachability `Reach` over cyclic heaps with `0 Classical.choice`.
       - GC `nextId` monotonicity (`(h.collectGarbage roots).nextId = h.nextId`), proving post-GC
         allocations never collide with pre-GC live or reclaimed addresses.
       - Reachable-subgraph preservation (`Reach (h.collectGarbage roots) roots k <-> Reach h roots k`,
         full CertiGC `ReachableSubgraphIso`), unreachable-garbage reclamation completeness
         (`liveCount = reachableCount`), `collectGarbage_idempotent`, and full executable
         `verifyGcIsomorphism` + `verifyGcGuards` bijectivity (`fwd`/`rev` duality, `-0.0`/`NaN`
         scalar check, and rejection of collapsed/broken cyclic two-block graphs & unswept garbage).
    3. Shadow-Root Pinning, Nominal Record Laws & Array Bounds Safety (`omega` + `bv_decide`):
       - Shadow-root stack preservation (direct + transitive child survival) and `truncate(mark)`
         unreferenced temporary reclamation across mid-expression GC cycles.
       - Nominal record `upsertField` / `lookupField` and heap-level `recordSet` / `recordGet` laws.
       - `omega` integer bounds check (`checkedArrayGet`, `checkedArraySet`, `arrayPush`) +
         `bv_decide` 32-bit signed/unsigned `Z3_T06` guard soundness.
    4. Explicit `Exists` Non-Vacuity Witnesses for every theorem family (including 5-block and
       cyclic two-block object graphs with address relocation and adversarial corruptions).
-/

import Std.Tactic.BVDecide

namespace FableP2TeamA

/-! ## 1. Runtime Values, Heap Objects & Monotonic `BlockId` Arena -/

abbrev BlockId := Nat
abbrev FieldName := String

inductive RuntimeVal where
  | num (bits : BitVec 64)
  | bool (b : Bool)
  | str (s : String)
  | unit
  | ptr (id : BlockId)
  deriving DecidableEq, Repr

inductive HeapObj where
  | array (elems : List RuntimeVal)
  | record (recordName : String) (fields : List (FieldName × RuntimeVal))
  | closure (funcName : String) (envPtr : BlockId)
  deriving DecidableEq, Repr

def RuntimeVal.ptrTarget : RuntimeVal → Option BlockId
  | .ptr id => some id
  | _ => none

def HeapObj.children : HeapObj → List BlockId
  | .array elems => elems.filterMap RuntimeVal.ptrTarget
  | .record _ fields => fields.filterMap (fun kv => kv.2.ptrTarget)
  | .closure _ envPtr => [envPtr]

def RuntimeVal.mapPtr (f : BlockId → BlockId) : RuntimeVal → RuntimeVal
  | .ptr id => .ptr (f id)
  | other => other

def HeapObj.mapPtr (f : BlockId → BlockId) : HeapObj → HeapObj
  | .array elems => .array (elems.map (RuntimeVal.mapPtr f))
  | .record name fields => .record name (fields.map (fun kv => (kv.1, kv.2.mapPtr f)))
  | .closure fn env => .closure fn (f env)

@[simp] theorem RuntimeVal.mapPtr_id (v : RuntimeVal) : v.mapPtr id = v := by
  cases v <;> rfl

@[simp] theorem HeapObj.mapPtr_id (o : HeapObj) : o.mapPtr id = o := by
  cases o with
  | array elems =>
    simp only [HeapObj.mapPtr]
    congr 1
    induction elems with
    | nil => rfl
    | cons x xs ih => simp [RuntimeVal.mapPtr_id, ih]
  | record name fields =>
    simp only [HeapObj.mapPtr]
    congr 1
    induction fields with
    | nil => rfl
    | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      simp [RuntimeVal.mapPtr_id, ih]
  | closure fn env => rfl

def lookupEntries (id : BlockId) : List (BlockId × HeapObj) → Option HeapObj
  | [] => none
  | (k, obj) :: rest => if k == id then some obj else lookupEntries id rest

/-- Constructive finite heap backing `Heap` in `sources/src/ir/heap.rs`. -/
structure Heap where
  nextId : BlockId
  entries : List (BlockId × HeapObj)
  deriving DecidableEq, Repr

def Heap.empty (initialId : BlockId := 1) : Heap :=
  { nextId := max initialId 1, entries := [] }

def Heap.get (h : Heap) (id : BlockId) : Option HeapObj :=
  lookupEntries id h.entries

def Heap.liveCount (h : Heap) : Nat :=
  h.entries.length

def NoDupIds : List (BlockId × HeapObj) → Prop
  | [] => True
  | (k, _) :: rest => lookupEntries k rest = none ∧ NoDupIds rest

def AllBelow (bound : BlockId) : List (BlockId × HeapObj) → Prop
  | [] => True
  | (k, _) :: rest => k < bound ∧ AllBelow bound rest

def Heap.WellFormed (h : Heap) : Prop :=
  NoDupIds h.entries ∧ AllBelow h.nextId h.entries

theorem allBelow_mono {b1 b2 : BlockId} (hLe : b1 ≤ b2) :
    ∀ entries, AllBelow b1 entries → AllBelow b2 entries
  | [], _ => trivial
  | (_, _) :: rest, ⟨hk, hRest⟩ => ⟨Nat.lt_of_lt_of_le hk hLe, allBelow_mono hLe rest hRest⟩

theorem lookupEntries_none_of_allBelow {bound id : BlockId} (hGe : bound ≤ id) :
    ∀ entries, AllBelow bound entries → lookupEntries id entries = none
  | [], _ => rfl
  | (k, _) :: rest, ⟨hk, hRest⟩ => by
    have hNe : (k == id) = false := by
      cases hBeq : (k == id) with
      | false => rfl
      | true =>
        have hEq : k = id := LawfulBEq.eq_of_beq hBeq
        exact False.elim (Nat.ne_of_lt (Nat.lt_of_lt_of_le hk hGe) hEq)
    simp [lookupEntries, hNe, lookupEntries_none_of_allBelow hGe rest hRest]

theorem lookupEntries_mem {id : BlockId} {obj : HeapObj} :
    ∀ entries, lookupEntries id entries = some obj → (id, obj) ∈ entries
  | [], h => nomatch h
  | (k, o) :: rest, h => by
    simp only [lookupEntries] at h
    cases hBeq : (k == id) with
    | true =>
      rw [hBeq] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      have hEq : k = id := LawfulBEq.eq_of_beq hBeq
      subst hEq h
      exact List.Mem.head _
    | false =>
      rw [hBeq] at h
      exact List.Mem.tail _ (lookupEntries_mem rest h)

theorem allBelow_lt_of_get_some {h : Heap} {id : BlockId} {obj : HeapObj}
    (hBelow : AllBelow h.nextId h.entries) (hGet : h.get id = some obj) :
    id < h.nextId := by
  by_cases hLt : id < h.nextId
  · exact hLt
  · have hGe : h.nextId ≤ id := Nat.le_of_not_lt hLt
    have hNone := lookupEntries_none_of_allBelow hGe h.entries hBelow
    simp [Heap.get] at hGet
    rw [hNone] at hGet
    nomatch hGet

/-- Allocate a fresh block with positive stride `max stride 1` (`SplitMix64` jitter model). -/
def Heap.allocWithStride (h : Heap) (obj : HeapObj) (stride : Nat) : Heap × BlockId :=
  let bid := h.nextId
  let step := max stride 1
  ({ nextId := bid + step, entries := (bid, obj) :: h.entries }, bid)

def Heap.alloc (h : Heap) (obj : HeapObj) : Heap × BlockId :=
  h.allocWithStride obj 1

/-- **Theorem 1a (Monotonic `BlockId` Freshness & Strict Growth):** -/
theorem allocWithStride_fresh (h : Heap) (obj : HeapObj) (stride : Nat)
    (hWf : h.WellFormed) :
    let res := h.allocWithStride obj stride
    res.2 = h.nextId ∧
    h.get res.2 = none ∧
    res.1.get res.2 = some obj ∧
    h.nextId < res.1.nextId ∧
    res.1.WellFormed := by
  have hStepPos : 0 < max stride 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right stride 1)
  have hLtNext : h.nextId < h.nextId + max stride 1 := Nat.lt_add_of_pos_right hStepPos
  refine ⟨rfl, ?_, ?_, hLtNext, ?_⟩
  · exact lookupEntries_none_of_allBelow (Nat.le_refl _) h.entries hWf.2
  · simp [Heap.allocWithStride, Heap.get, lookupEntries]
  · refine ⟨⟨?_, hWf.1⟩, ?_⟩
    · exact lookupEntries_none_of_allBelow (Nat.le_refl _) h.entries hWf.2
    · exact ⟨hLtNext, allBelow_mono (Nat.le_add_right _ _) h.entries hWf.2⟩

/-- **Theorem 1b (Older-Block & Non-Target Preservation Across Allocation):** -/
theorem allocWithStride_preserves_ne (h : Heap) (obj : HeapObj) (stride : Nat) (k : BlockId)
    (hNe : k ≠ h.nextId) :
    (h.allocWithStride obj stride).1.get k = h.get k := by
  have hBeq : (h.nextId == k) = false := by
    cases hb : (h.nextId == k) with
    | false => rfl
    | true => exact False.elim (hNe (LawfulBEq.eq_of_beq hb).symm)
  simp [Heap.allocWithStride, Heap.get, lookupEntries, hBeq]

theorem allocWithStride_preserves_older (h : Heap) (obj : HeapObj) (stride : Nat) (k : BlockId)
    (hOld : k < h.nextId) :
    (h.allocWithStride obj stride).1.get k = h.get k :=
  allocWithStride_preserves_ne h obj stride k (Nat.ne_of_lt hOld)

/-! ## 2. Constructive Mark-Sweep GC: Reachability Equivalence, Completeness & Isomorphism -/

/-- Inductive multi-hop object-graph reachability over `Array`, `Record`, and `Closure`. -/
inductive Reach (h : Heap) (roots : List BlockId) : BlockId → Prop where
  | root (b : BlockId) (o : HeapObj) :
      b ∈ roots → h.get b = some o → Reach h roots b
  | step (b c : BlockId) (ob oc : HeapObj) :
      Reach h roots b →
      h.get b = some ob →
      c ∈ ob.children →
      h.get c = some oc →
      Reach h roots c

theorem Reach.is_live {h : Heap} {roots : List BlockId} {k : BlockId}
    (hr : Reach h roots k) : ∃ o, h.get k = some o := by
  cases hr with
  | root _ o _ hGet => exact ⟨o, hGet⟩
  | step _ _ _ oc _ _ _ hcGet => exact ⟨oc, hcGet⟩

def initMark (h : Heap) (roots : List BlockId) (k : BlockId) : Bool :=
  decide (k ∈ roots) && (h.get k).isSome

def hasMarkedParent (h : Heap) (m : BlockId → Bool) (k : BlockId) : Bool :=
  h.entries.any (fun p =>
    m p.1 &&
    match h.get p.1 with
    | some pob => decide (k ∈ pob.children)
    | none => false)

def stepMark (h : Heap) (m : BlockId → Bool) (k : BlockId) : Bool :=
  m k || ((h.get k).isSome && hasMarkedParent h m k)

def iterMark (h : Heap) : Nat → (BlockId → Bool) → (BlockId → Bool)
  | 0, m => m
  | fuel + 1, m =>
    let m' := stepMark h m
    if h.entries.any (fun p => !m p.1 && m' p.1) then
      iterMark h fuel m'
    else
      m

/-- Executable total decision procedure for transitive heap reachability. -/
def execReach (h : Heap) (roots : List BlockId) : BlockId → Bool :=
  iterMark h (h.entries.length + 1) (initMark h roots)

def countMarked (m : BlockId → Bool) : List (BlockId × HeapObj) → Nat
  | [] => 0
  | (k, _) :: rest => (if m k then 1 else 0) + countMarked m rest

theorem countMarked_le_length (m : BlockId → Bool) :
    ∀ entries, countMarked m entries ≤ entries.length
  | [] => Nat.le_refl 0
  | (k, _) :: rest => by
    have ih := countMarked_le_length m rest
    cases hmk : m k <;> simp only [countMarked, hmk, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem countMarked_mono {m m' : BlockId → Bool} (hMono : ∀ k, m k = true → m' k = true) :
    ∀ entries, countMarked m entries ≤ countMarked m' entries
  | [] => Nat.le_refl 0
  | (k, _) :: rest => by
    have ih := countMarked_mono hMono rest
    cases hmk : m k with
    | false =>
      cases hm'k : m' k <;> simp only [countMarked, hmk, hm'k, Bool.false_eq_true, ↓reduceIte] <;> omega
    | true =>
      have hm'k : m' k = true := hMono k hmk
      simp only [countMarked, hmk, hm'k, ↓reduceIte]
      omega

theorem countMarked_strict_lt {m m' : BlockId → Bool}
    (hMono : ∀ k, m k = true → m' k = true) :
    ∀ entries, entries.any (fun p => !m p.1 && m' p.1) = true →
      countMarked m entries < countMarked m' entries
  | [], hAny => nomatch hAny
  | (k, o) :: rest, hAny => by
    simp only [List.any_cons, Bool.or_eq_true] at hAny
    rcases hAny with hHead | hTail
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hHead
      have hMonoRest := countMarked_mono hMono rest
      simp only [countMarked, hHead.1, hHead.2, Bool.false_eq_true, ↓reduceIte]
      omega
    · have ih := countMarked_strict_lt hMono rest hTail
      cases hmk : m k with
      | false =>
        cases hm'k : m' k <;> simp only [countMarked, hmk, hm'k, Bool.false_eq_true, ↓reduceIte] <;> omega
      | true =>
        have hm'k : m' k = true := hMono k hmk
        simp only [countMarked, hmk, hm'k, ↓reduceIte]
        omega

theorem stepMark_mono (h : Heap) (m : BlockId → Bool) (k : BlockId) (hm : m k = true) :
    stepMark h m k = true := by
  simp [stepMark, hm]

theorem stepMark_sound (h : Heap) (roots : List BlockId) (m : BlockId → Bool)
    (hSound : ∀ x, m x = true → Reach h roots x) :
    ∀ k, stepMark h m k = true → Reach h roots k := by
  intro k hStep
  simp only [stepMark, Bool.or_eq_true, Bool.and_eq_true] at hStep
  rcases hStep with hm | ⟨hSome, hParent⟩
  · exact hSound k hm
  · cases hkGet : h.get k with
    | none =>
      rw [hkGet] at hSome
      nomatch hSome
    | some oc =>
      simp only [hasMarkedParent, List.any_eq_true, Bool.and_eq_true] at hParent
      rcases hParent with ⟨⟨pId, _⟩, _, hpMark, hpChild⟩
      cases hpGet : h.get pId with
      | none =>
        rw [hpGet] at hpChild
        nomatch hpChild
      | some ob =>
        rw [hpGet] at hpChild
        simp only [decide_eq_true_eq] at hpChild
        exact Reach.step pId k ob oc (hSound pId hpMark) hpGet hpChild hkGet

theorem iterMark_sound (h : Heap) (roots : List BlockId) :
    ∀ fuel m, (∀ x, m x = true → Reach h roots x) →
      ∀ k, iterMark h fuel m k = true → Reach h roots k
  | 0, m, hSound, k, hk => hSound k hk
  | fuel + 1, m, hSound, k, hk => by
    simp only [iterMark] at hk
    cases hAny : h.entries.any (fun p => !m p.1 && stepMark h m p.1) with
    | true =>
      rw [hAny] at hk
      exact iterMark_sound h roots fuel (stepMark h m) (stepMark_sound h roots m hSound) k hk
    | false =>
      rw [hAny] at hk
      exact hSound k hk

theorem iterMark_fixpoint (h : Heap) :
    ∀ fuel m,
      h.entries.length < fuel + countMarked m h.entries →
      (∀ k, m k = true → iterMark h fuel m k = true) ∧
      h.entries.any (fun p => !(iterMark h fuel m p.1) && stepMark h (iterMark h fuel m) p.1) = false
  | 0, m, hBound =>
    False.elim (by
      have hLe := countMarked_le_length m h.entries
      omega)
  | fuel + 1, m, hBound => by
    dsimp only [iterMark]
    cases hAny : h.entries.any (fun p => !m p.1 && stepMark h m p.1) with
    | false =>
      rw [if_neg Bool.noConfusion]
      exact ⟨fun _ hk => hk, hAny⟩
    | true =>
      rw [if_pos rfl]
      have hStrict := countMarked_strict_lt (stepMark_mono h m) h.entries hAny
      have hNextBound : h.entries.length < fuel + countMarked (stepMark h m) h.entries := by omega
      have ⟨hMonoNext, hFix⟩ := iterMark_fixpoint h fuel (stepMark h m) hNextBound
      exact ⟨fun k hk => hMonoNext k (stepMark_mono h m k hk), hFix⟩

/-- **Theorem 2a (Constructive Mark-Phase Soundness & Completeness Equivalence):**
    `execReach` decides `Reach` without axioms beyond Core Lean 4 (`0` `Classical.choice`). -/
theorem execReach_iff_reach (h : Heap) (roots : List BlockId) (k : BlockId) :
    execReach h roots k = true ↔ Reach h roots k := by
  constructor
  · apply iterMark_sound h roots (h.entries.length + 1) (initMark h roots)
    intro x hx
    simp only [initMark, Bool.and_eq_true, decide_eq_true_eq] at hx
    cases hxGet : h.get x with
    | none =>
      rw [hxGet] at hx
      nomatch hx.2
    | some o =>
      exact Reach.root x o hx.1 hxGet
  · intro hReach
    have hBound : h.entries.length < (h.entries.length + 1) + countMarked (initMark h roots) h.entries := by
      omega
    have ⟨hInitMono, hFix⟩ := iterMark_fixpoint h (h.entries.length + 1) (initMark h roots) hBound
    change iterMark h (h.entries.length + 1) (initMark h roots) k = true
    let mf := iterMark h (h.entries.length + 1) (initMark h roots)
    change mf k = true
    induction hReach with
    | root b o hMem hbGet =>
      apply hInitMono
      simp [initMark, hMem, hbGet]
    | step b c ob oc _ hbGet hcChild hcGet ih =>
      have hStepC : stepMark h mf c = true := by
        simp only [stepMark, Bool.or_eq_true, Bool.and_eq_true]
        right
        refine ⟨by simp [hcGet], ?_⟩
        simp only [hasMarkedParent, List.any_eq_true, Bool.and_eq_true]
        refine ⟨(b, ob), lookupEntries_mem h.entries hbGet, ih, ?_⟩
        simp [hbGet, hcChild]
      cases hmc : mf c with
      | true => rfl
      | false =>
        have hMemC : (c, oc) ∈ h.entries := lookupEntries_mem h.entries hcGet
        have hWitness : h.entries.any (fun p => !mf p.1 && stepMark h mf p.1) = true := by
          rw [List.any_eq_true]
          exact ⟨(c, oc), hMemC, by simp [hmc, hStepC]⟩
        rw [hFix] at hWitness
        nomatch hWitness

/-- Executable Mark-Sweep garbage collector mirroring `Heap::collect_garbage` (`heap.rs:163`). -/
def Heap.collectGarbage (h : Heap) (roots : List BlockId) : Heap :=
  { nextId := h.nextId
  , entries := h.entries.filter (fun p => execReach h roots p.1) }

def Heap.reachableIds (h : Heap) (roots : List BlockId) : List BlockId :=
  (h.entries.filter (fun p => execReach h roots p.1)).map Prod.fst

def Heap.reachableCount (h : Heap) (roots : List BlockId) : Nat :=
  (h.reachableIds roots).length

def Heap.reclaimedCount (h : Heap) (roots : List BlockId) : Nat :=
  (h.entries.filter (fun p => !execReach h roots p.1)).length

theorem lookupEntries_filter (pred : BlockId → Bool) (id : BlockId) :
    ∀ entries,
      lookupEntries id (entries.filter (fun p => pred p.1)) =
      if pred id then lookupEntries id entries else none
  | [] => by split <;> rfl
  | (k, o) :: rest => by
    have ih := lookupEntries_filter pred id rest
    by_cases hEq : k = id
    · subst hEq
      cases hpk : pred k <;> simp [List.filter, hpk, lookupEntries, ih]
    · have hBeq : (k == id) = false := by
        cases hb : (k == id) with
        | false => rfl
        | true => exact False.elim (hEq (LawfulBEq.eq_of_beq hb))
      cases hpk : pred k <;> simp [List.filter, hpk, lookupEntries, hBeq, ih]

theorem collectGarbage_get_eq (h : Heap) (roots : List BlockId) (k : BlockId) :
    (h.collectGarbage roots).get k = if execReach h roots k then h.get k else none :=
  lookupEntries_filter (execReach h roots) k h.entries

/-- **Theorem 2b (Mark-Sweep Reachable Lookup Preservation):** -/
theorem collectGarbage_preserves_reachable (h : Heap) (roots : List BlockId) (k : BlockId)
    (hReach : Reach h roots k) :
    (h.collectGarbage roots).get k = h.get k := by
  have hExec : execReach h roots k = true := (execReach_iff_reach h roots k).mpr hReach
  simp [collectGarbage_get_eq, hExec]

/-- **Theorem 2c (Unreachable-Garbage Lookup Reclamation):** -/
theorem collectGarbage_reclaims_unreachable (h : Heap) (roots : List BlockId) (k : BlockId)
    (hUnreach : ¬ Reach h roots k) :
    (h.collectGarbage roots).get k = none := by
  cases hExec : execReach h roots k with
  | false => simp [collectGarbage_get_eq, hExec]
  | true => exact False.elim (hUnreach ((execReach_iff_reach h roots k).mp hExec))

/-- **Theorem 2d (GC Monotonicity & Post-GC Allocation Non-Collision with Pre-GC Addresses):** -/
@[simp] theorem collectGarbage_nextId (h : Heap) (roots : List BlockId) :
    (h.collectGarbage roots).nextId = h.nextId := rfl

theorem collectGarbage_preserves_wf (h : Heap) (roots : List BlockId) (hWf : h.WellFormed) :
    (h.collectGarbage roots).WellFormed := by
  have hNoDup : ∀ entries, NoDupIds entries →
      NoDupIds (entries.filter (fun p => execReach h roots p.1)) := by
    intro entries hNd
    induction entries with
    | nil => trivial
    | cons hd tl ih =>
      rcases hd with ⟨k, o⟩
      rcases hNd with ⟨hkNone, hNdTl⟩
      cases hKeep : execReach h roots k with
      | false => simp [List.filter, hKeep, ih hNdTl]
      | true =>
        simp only [List.filter, hKeep]
        refine ⟨?_, ih hNdTl⟩
        rw [lookupEntries_filter, hkNone]
        split <;> rfl
  have hBelow : ∀ entries, AllBelow h.nextId entries →
      AllBelow h.nextId (entries.filter (fun p => execReach h roots p.1)) := by
    intro entries hAb
    induction entries with
    | nil => trivial
    | cons hd tl ih =>
      rcases hd with ⟨k, o⟩
      rcases hAb with ⟨hkLt, hAbTl⟩
      cases hKeep : execReach h roots k <;> simp [List.filter, AllBelow, hKeep, hkLt, ih hAbTl]
  exact ⟨hNoDup h.entries hWf.1, hBelow h.entries hWf.2⟩

theorem post_gc_alloc_never_collides_pre_gc
    (h : Heap) (roots : List BlockId) (postObj : HeapObj) (stride : Nat) (oldId : BlockId)
    (hOld : oldId < h.nextId) :
    let hGc := h.collectGarbage roots
    let (hPost, freshId) := hGc.allocWithStride postObj stride
    oldId < freshId ∧
    freshId ≠ oldId ∧
    hPost.get oldId = hGc.get oldId ∧
    (¬ Reach h roots oldId → hPost.get oldId = none) := by
  dsimp only
  have hEqNext : (h.collectGarbage roots).nextId = h.nextId := rfl
  have hLtFresh : oldId < ((h.collectGarbage roots).allocWithStride postObj stride).2 := by
    simpa [Heap.allocWithStride, hEqNext] using hOld
  have hPres := allocWithStride_preserves_older (h.collectGarbage roots) postObj stride oldId
    (by simpa [hEqNext] using hOld)
  refine ⟨hLtFresh, Nat.ne_of_gt hLtFresh, hPres, ?_⟩
  intro hUnreach
  rw [hPres]
  exact collectGarbage_reclaims_unreachable h roots oldId hUnreach

/-- **Theorem 2e (Bi-Directional Reachable-Subgraph Preservation Across Mark-Sweep):** -/
theorem collectGarbage_reach_iff (h : Heap) (roots : List BlockId) (k : BlockId) :
    Reach (h.collectGarbage roots) roots k ↔ Reach h roots k := by
  constructor
  · intro hrAfter
    induction hrAfter with
    | root b o hMem hbAfter =>
      rw [collectGarbage_get_eq] at hbAfter
      cases hExec : execReach h roots b with
      | false => rw [hExec] at hbAfter; nomatch hbAfter
      | true => exact (execReach_iff_reach h roots b).mp hExec
    | step b c ob oc _ hbAfter hcChild hcAfter ih =>
      rw [collectGarbage_get_eq] at hcAfter
      cases hExec : execReach h roots c with
      | false => rw [hExec] at hcAfter; nomatch hcAfter
      | true => exact (execReach_iff_reach h roots c).mp hExec
  · intro hrBefore
    induction hrBefore with
    | root b o hMem hbGet =>
      have hbAfter := collectGarbage_preserves_reachable h roots b (Reach.root b o hMem hbGet)
      exact Reach.root b o hMem (by rw [hbAfter]; exact hbGet)
    | step b c ob oc hrB hbGet hcChild hcGet ih =>
      have hrC := Reach.step b c ob oc hrB hbGet hcChild hcGet
      have hbAfter := collectGarbage_preserves_reachable h roots b hrB
      have hcAfter := collectGarbage_preserves_reachable h roots c hrC
      exact Reach.step b c ob oc ih (by rw [hbAfter]; exact hbGet) hcChild
        (by rw [hcAfter]; exact hcGet)

/-- CertiGC-style Reachable-Subgraph Isomorphism specification. -/
structure ReachableSubgraphIso (before after : Heap) (rootsBefore rootsAfter : List BlockId)
    (addrMap : BlockId → BlockId) : Prop where
  nextId_monotone : before.nextId ≤ after.nextId
  fwd_reach : ∀ b, Reach before rootsBefore b → Reach after rootsAfter (addrMap b)
  rev_surj : ∀ a, Reach after rootsAfter a → ∃ b, Reach before rootsBefore b ∧ addrMap b = a
  inj_on_reach : ∀ b1 b2, Reach before rootsBefore b1 → Reach before rootsBefore b2 →
      addrMap b1 = addrMap b2 → b1 = b2
  obj_preserved : ∀ b, Reach before rootsBefore b →
      after.get (addrMap b) = (before.get b).map (HeapObj.mapPtr addrMap)
  no_unreachable_garbage : after.liveCount = before.reachableCount rootsBefore

/-- **Theorem 2f (Full CertiGC Isomorphism + Reclamation Completeness `liveCount = reachableCount`):** -/
theorem collectGarbage_isomorphic_and_complete (h : Heap) (roots : List BlockId) :
    ReachableSubgraphIso h (h.collectGarbage roots) roots roots id := by
  refine ⟨Nat.le_refl _, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    exact (collectGarbage_reach_iff h roots b).mpr hb
  · intro a ha
    exact ⟨a, (collectGarbage_reach_iff h roots a).mp ha, rfl⟩
  · intro b1 b2 _ _ hEq
    exact hEq
  · intro b hb
    rw [id, collectGarbage_preserves_reachable h roots b hb]
    cases h.get b with
    | none => rfl
    | some o => simp [HeapObj.mapPtr_id]
  · simp [Heap.collectGarbage, Heap.liveCount, Heap.reachableCount, Heap.reachableIds]

/-- `reachableIds` characterizes the exact duplicate-free set of reachable `BlockId`s. -/
theorem mem_reachableIds_iff (h : Heap) (roots : List BlockId) (k : BlockId) :
    k ∈ h.reachableIds roots ↔ Reach h roots k := by
  simp only [Heap.reachableIds, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨id0, _⟩, ⟨_, hExec⟩, rfl⟩
    exact (execReach_iff_reach h roots id0).mp hExec
  · intro hReach
    rcases hReach.is_live with ⟨o, hGet⟩
    have hExec : execReach h roots k = true := (execReach_iff_reach h roots k).mpr hReach
    exact ⟨(k, o), ⟨lookupEntries_mem h.entries hGet, hExec⟩, rfl⟩

/-- **Theorem 2g (`GcStats` Partition Conservation & Post-GC Zero-Garbage Completeness):** -/
theorem filter_compl_length_sum (pred : α → Bool) :
    ∀ xs : List α,
      (xs.filter pred).length + (xs.filter (fun x => !pred x)).length = xs.length
  | [] => rfl
  | x :: rest => by
    have ih := filter_compl_length_sum pred rest
    cases hx : pred x <;> simp [List.filter, hx] <;> omega

theorem gcStats_partition_conservation (h : Heap) (roots : List BlockId) :
    (h.collectGarbage roots).liveCount + h.reclaimedCount roots = h.liveCount := by
  simpa [Heap.collectGarbage, Heap.liveCount, Heap.reclaimedCount] using
    filter_compl_length_sum (fun p : BlockId × HeapObj => execReach h roots p.1) h.entries

theorem filter_eq_nil_of_forall_false {pred : α → Bool} :
    ∀ xs : List α, (∀ x ∈ xs, pred x = false) → xs.filter pred = []
  | [], _ => rfl
  | x :: rest, hAll => by
    have hx : pred x = false := hAll x (List.Mem.head _)
    simp [List.filter, hx,
      filter_eq_nil_of_forall_false rest (fun y hy => hAll y (List.Mem.tail _ hy))]

theorem collectGarbage_zero_remaining_garbage (h : Heap) (roots : List BlockId) :
    (h.collectGarbage roots).reclaimedCount roots = 0 := by
  let after := h.collectGarbage roots
  have hEmpty : after.entries.filter (fun p => !execReach after roots p.1) = [] := by
    apply filter_eq_nil_of_forall_false
    intro p hp
    have hpFilt : p ∈ h.entries.filter (fun q => execReach h roots q.1) := hp
    rw [List.mem_filter] at hpFilt
    have hReachBefore : Reach h roots p.1 := (execReach_iff_reach h roots p.1).mp hpFilt.2
    have hReachAfter : Reach after roots p.1 := (collectGarbage_reach_iff h roots p.1).mpr hReachBefore
    have hTrue : execReach after roots p.1 = true := (execReach_iff_reach after roots p.1).mpr hReachAfter
    simp [hTrue]
  simp [Heap.reclaimedCount, after, hEmpty]

/-- Hardened `verify_gc_isomorphism` (`heap.rs:187,287`) boolean gate over `nextId` & `liveCount`. -/
def verifyGcGuards (before after : Heap) (revLen : Nat) : Bool :=
  decide (before.nextId ≤ after.nextId) && decide (after.liveCount = revLen)

theorem verifyGcGuards_rejects_shrunk_nextId (before after : Heap) (revLen : Nat)
    (hShrunk : after.nextId < before.nextId) :
    verifyGcGuards before after revLen = false := by
  unfold verifyGcGuards
  have hFalse : decide (before.nextId ≤ after.nextId) = false := by
    rw [decide_eq_false_iff_not]
    exact Nat.not_le_of_gt hShrunk
  simp [hFalse]

theorem verifyGcGuards_rejects_retained_garbage (before after : Heap) (revLen extraGarbage : Nat)
    (hRetained : after.liveCount = revLen + extraGarbage)
    (hPos : 0 < extraGarbage) :
    verifyGcGuards before after revLen = false := by
  unfold verifyGcGuards
  have hFalse : decide (after.liveCount = revLen) = false := by
    rw [decide_eq_false_iff_not]
    omega
  simp [hFalse]

/-! ## 3. Shadow-Root Pinning, Nominal Record Laws & Array Bounds Safety (`omega` + `bv_decide`) -/

/-- **Theorem 3a (`interp.rs` `shadow_roots` Pinning Preserves Live Temporaries Across GC):** -/
theorem shadow_root_pinned_survives_gc (h : Heap) (shadowRoots frameRoots : List BlockId)
    (tempId : BlockId) (tempObj : HeapObj)
    (hPinned : tempId ∈ shadowRoots)
    (hLive : h.get tempId = some tempObj) :
    (h.collectGarbage (shadowRoots ++ frameRoots)).get tempId = some tempObj := by
  have hIn : tempId ∈ shadowRoots ++ frameRoots := List.mem_append_left frameRoots hPinned
  have hReach : Reach h (shadowRoots ++ frameRoots) tempId := Reach.root tempId tempObj hIn hLive
  rw [collectGarbage_preserves_reachable h (shadowRoots ++ frameRoots) tempId hReach, hLive]

/-- Nominal record field lookup & upsert (`BTreeMap::get` / `BTreeMap::insert`). -/
def lookupField (target : FieldName) : List (FieldName × RuntimeVal) → Option RuntimeVal
  | [] => none
  | (k, v) :: rest => if k == target then some v else lookupField target rest

def upsertField (target : FieldName) (val : RuntimeVal) :
    List (FieldName × RuntimeVal) → List (FieldName × RuntimeVal)
  | [] => [(target, val)]
  | (k, v) :: rest =>
    if k == target then (target, val) :: rest else (k, v) :: upsertField target val rest

/-- **Theorem 3b (Nominal Record Read-Over-Write Same & Frame Laws):** -/
theorem lookupField_upsert_same (f : FieldName) (v : RuntimeVal) :
    ∀ fields, lookupField f (upsertField f v fields) = some v
  | [] => by simp [upsertField, lookupField]
  | (k, oldV) :: rest => by
    cases hBeq : (k == f) with
    | true => simp [upsertField, hBeq, lookupField]
    | false => simp [upsertField, hBeq, lookupField, lookupField_upsert_same f v rest]

theorem lookupField_upsert_other (f f' : FieldName) (v : RuntimeVal) (hNe : f ≠ f') :
    ∀ fields, lookupField f' (upsertField f v fields) = lookupField f' fields
  | [] => by
    have hBeq : (f == f') = false := by
      cases hb : (f == f') with
      | false => rfl
      | true => exact False.elim (hNe (LawfulBEq.eq_of_beq hb))
    simp [upsertField, lookupField, hBeq]
  | (k, oldV) :: rest => by
    cases hkf : (k == f) with
    | true =>
      have hkEq : k = f := LawfulBEq.eq_of_beq hkf
      have hff' : (f == f') = false := by
        cases hb : (f == f') with
        | false => rfl
        | true => exact False.elim (hNe (LawfulBEq.eq_of_beq hb))
      have hkf' : (k == f') = false := by rw [hkEq]; exact hff'
      simp [upsertField, hkf, lookupField, hff', hkf']
    | false =>
      simp only [upsertField, hkf, Bool.false_eq_true, ↓reduceIte, lookupField]
      cases (k == f') with
      | true => rfl
      | false => exact lookupField_upsert_other f f' v hNe rest

/-- Bounds-checked integer array indexing (`interp.rs:765` `checked_index_in_bounds`). -/
def checkedArrayGet (elems : List RuntimeVal) (idx : Int) : Option RuntimeVal :=
  if h1 : 0 ≤ idx then
    if h2 : idx < (elems.length : Int) then
      have hNat : idx.toNat < elems.length := by omega
      some (elems[idx.toNat]'hNat)
    else
      none
  else
    none

/-- **Theorem 3c (`omega` Integer Array Bounds Safety & Deterministic OOB Trap):** -/
theorem array_checked_index_safe_omega (len idx : Int) (hNonNeg : 0 ≤ idx) (hLt : idx < len) :
    idx.toNat < len.toNat := by
  omega

theorem checkedArrayGet_in_bounds_some (elems : List RuntimeVal) (idx : Int)
    (hNonNeg : 0 ≤ idx) (hLt : idx < (elems.length : Int)) :
    ∃ v, checkedArrayGet elems idx = some v := by
  simp [checkedArrayGet, hNonNeg, hLt]

theorem checkedArrayGet_neg_traps (elems : List RuntimeVal) (idx : Int) (hNeg : idx < 0) :
    checkedArrayGet elems idx = none := by
  have hNot : ¬ (0 ≤ idx) := by omega
  simp [checkedArrayGet, hNot]

theorem checkedArrayGet_oob_traps (elems : List RuntimeVal) (idx : Int)
    (hOob : (elems.length : Int) ≤ idx) :
    checkedArrayGet elems idx = none := by
  by_cases hNonNeg : 0 ≤ idx
  · have hNotLt : ¬ (idx < (elems.length : Int)) := by omega
    simp [checkedArrayGet, hNonNeg, hNotLt]
  · simp [checkedArrayGet, hNonNeg]

/-- **Theorem 3d (`BVDecide` 32-Bit Signed/Unsigned Bounds Guard Soundness, `Z3_T06`):** -/
def z3T06Guard32 (idx len : BitVec 32) : Bool :=
  BitVec.sle 0#32 len && BitVec.sle 0#32 idx && BitVec.slt idx len

theorem z3_t06_bv32_guard_implies_ult (idx len : BitVec 32)
    (hGuard : z3T06Guard32 idx len = true) :
    BitVec.ult idx len = true := by
  unfold z3T06Guard32 at hGuard
  bv_decide

theorem bv32_signed_bounds_strengthened (idx len : BitVec 32)
    (hNonNegIdx : BitVec.sle 0#32 idx = true)
    (hSlt : BitVec.slt idx len = true) :
    BitVec.ult idx len = true ∧ BitVec.slt 0#32 len = true := by
  bv_decide

theorem z3_t06_bv32_toNat_in_bounds (idx len : BitVec 32)
    (hGuard : z3T06Guard32 idx len = true) :
    idx.toNat < len.toNat := by
  have hUlt := z3_t06_bv32_guard_implies_ult idx len hGuard
  simpa [BitVec.ult] using hUlt

theorem bv32_neg_index_always_rejected (idx len : BitVec 32)
    (hNeg : BitVec.slt idx 0#32 = true) :
    z3T06Guard32 idx len = false := by
  unfold z3T06Guard32
  bv_decide

/-- Mutant `M08` formal refutation: replacing `<` (`slt`) with `<=` (`sle`) breaks unsigned `<`! -/
theorem mutant_m08_off_by_one_refuted :
    ∃ idx len : BitVec 32,
      BitVec.slt 0#32 len = true ∧
      BitVec.sle 0#32 idx = true ∧
      BitVec.sle idx len = true ∧
      BitVec.ult idx len = false := by
  exact ⟨3#32, 3#32, by decide, by decide, by decide, by decide⟩

/-! ## 4. Explicit `Exists` Non-Vacuity Witnesses for All Phase 2 Theorem Families -/

/-- **Witness 4a (Non-Vacuity of Strided Monotonic Allocation & Older-Block Preservation):** -/
theorem nonVacuous_allocWithStride :
    ∃ (h : Heap) (obj : HeapObj) (stride : Nat) (oldId : BlockId),
      h.WellFormed ∧
      oldId < h.nextId ∧
      h.get oldId ≠ none ∧
      (h.allocWithStride obj stride).1.get (h.allocWithStride obj stride).2 = some obj ∧
      (h.allocWithStride obj stride).1.get oldId = h.get oldId ∧
      (h.allocWithStride obj stride).1.WellFormed := by
  let h0 := Heap.empty 10
  let step1 := h0.allocWithStride (.array [.num 1#64]) 3
  let h1 := step1.1
  let id1 := step1.2
  have hWf0 : h0.WellFormed := ⟨trivial, trivial⟩
  have hFresh1 := allocWithStride_fresh h0 (.array [.num 1#64]) 3 hWf0
  let obj2 := HeapObj.record "Pt" [("x", .num 2#64)]
  have hFresh2 := allocWithStride_fresh h1 obj2 5 hFresh1.2.2.2.2
  have hOldLt : id1 < h1.nextId := by decide
  refine ⟨h1, obj2, 5, id1, hFresh1.2.2.2.2, hOldLt, by decide, hFresh2.2.2.1, ?_, hFresh2.2.2.2.2⟩
  exact allocWithStride_preserves_older h1 obj2 5 id1 hOldLt

/-- Concrete 5-block cyclic heap:
    - Live subgraph (`3` blocks): root closure `10` -> env record `11` -> array `12`;
    - Unreachable 2-node garbage cycle (`2` blocks): record `13` <-> record `14`;
    - `nextId = 15`. -/
def cyclicDemoHeap : Heap :=
  { nextId := 15
  , entries :=
      [ (14, .record "Node" [("next", .ptr 13)])
      , (13, .record "Node" [("next", .ptr 14)])
      , (12, .array [.num 42#64, .bool true])
      , (11, .record "Env" [("arr", .ptr 12)])
      , (10, .closure "fn_worker" 11)
      ] }

/-- **Witness 4b (Non-Vacuity of Mark-Sweep Subgraph Preservation, Cycle Reclamation & Post-GC Disjointness):** -/
theorem nonVacuous_markSweep_and_postGc_monotonicity :
    ∃ (h : Heap) (roots : List BlockId) (liveLeaf deadCycleA deadCycleB : BlockId) (postObj : HeapObj),
      h.WellFormed ∧
      h.liveCount = 5 ∧
      Reach h roots liveLeaf ∧
      ¬ Reach h roots deadCycleA ∧
      ¬ Reach h roots deadCycleB ∧
      h.get deadCycleA ≠ none ∧
      h.get deadCycleB ≠ none ∧
      (let hGc := h.collectGarbage roots
       let (hPost, freshId) := hGc.allocWithStride postObj 2
       hGc.liveCount = 3 ∧
       h.reachableCount roots = 3 ∧
       h.reclaimedCount roots = 2 ∧
       ReachableSubgraphIso h hGc roots roots id ∧
       hGc.get liveLeaf = h.get liveLeaf ∧
       hGc.get deadCycleA = none ∧
       hGc.get deadCycleB = none ∧
       deadCycleA < freshId ∧
       deadCycleB < freshId ∧
       hPost.get deadCycleA = none ∧
       hPost.get freshId = some postObj) := by
  let roots : List BlockId := [10]
  let postObj : HeapObj := .array [.str "fresh"]
  have hWf : cyclicDemoHeap.WellFormed := by
    refine ⟨?_, ?_⟩
    · simp [cyclicDemoHeap, NoDupIds, lookupEntries]
    · simp [cyclicDemoHeap, AllBelow]
  have hExec12 : execReach cyclicDemoHeap roots 12 = true := by decide
  have hExec13 : execReach cyclicDemoHeap roots 13 = false := by decide
  have hExec14 : execReach cyclicDemoHeap roots 14 = false := by decide
  have hReach12 : Reach cyclicDemoHeap roots 12 :=
    (execReach_iff_reach cyclicDemoHeap roots 12).mp hExec12
  have hNotReach13 : ¬ Reach cyclicDemoHeap roots 13 := by
    intro hr
    have ht := (execReach_iff_reach cyclicDemoHeap roots 13).mpr hr
    rw [hExec13] at ht
    nomatch ht
  have hNotReach14 : ¬ Reach cyclicDemoHeap roots 14 := by
    intro hr
    have ht := (execReach_iff_reach cyclicDemoHeap roots 14).mpr hr
    rw [hExec14] at ht
    nomatch ht
  refine ⟨cyclicDemoHeap, roots, 12, 13, 14, postObj,
    hWf, rfl, hReach12, hNotReach13, hNotReach14, by decide, by decide, ?_⟩
  refine ⟨by decide, by decide, by decide,
    collectGarbage_isomorphic_and_complete cyclicDemoHeap roots,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Witness 4c (Non-Vacuity of Hardened `verifyGcGuards` Rejecting Retained Garbage):** -/
theorem nonVacuous_verifyGcGuards :
    ∃ (before afterGood afterUnswept : Heap),
      verifyGcGuards before afterGood (before.reachableCount [10]) = true ∧
      verifyGcGuards before afterUnswept (before.reachableCount [10]) = false := by
  exact ⟨cyclicDemoHeap, cyclicDemoHeap.collectGarbage [10], cyclicDemoHeap, by decide, by decide⟩

/-- **Witness 4d (Non-Vacuity of Nominal Record Read-Over-Write & Shadow-Root Pinning):** -/
theorem nonVacuous_record_and_shadow_roots :
    ∃ (h : Heap) (shadowRoots frameRoots : List BlockId) (tempId : BlockId) (fields : List (FieldName × RuntimeVal)),
      tempId ∈ shadowRoots ∧
      (h.collectGarbage (shadowRoots ++ frameRoots)).get tempId ≠ none ∧
      lookupField "x" (upsertField "x" (.num 99#64) fields) = some (.num 99#64) ∧
      lookupField "y" (upsertField "x" (.num 99#64) fields) = some (.bool true) := by
  refine ⟨cyclicDemoHeap, [13], [10], 13, [("x", .num 1#64), ("y", .bool true)],
    by decide, by decide, by decide, by decide⟩

/-- **Witness 4e (Non-Vacuity of `omega` & `BVDecide` `Z3_T06` Array Bounds Guards):** -/
theorem nonVacuous_array_bounds_guards :
    ∃ (elems : List RuntimeVal) (idx : Int) (idx32 len32 : BitVec 32),
      0 ≤ idx ∧
      idx < Int.ofNat elems.length ∧
      checkedArrayGet elems idx = some (.num 20#64) ∧
      z3T06Guard32 idx32 len32 = true ∧
      BitVec.ult idx32 len32 = true := by
  exact ⟨[.num 10#64, .num 20#64, .num 30#64], 1, 1#32, 3#32,
    by omega, by decide, by decide, by decide, by decide⟩

/-! ## 5. Strengthened Fidelity Extensions (`tryAllocWithStride`, `verifyGcIsomorphism` Cyclic Bijectivity, `RecordSet`, `ArraySet`/`ArrayPush`, `shadow_roots` Truncation) -/

/-- 64-bit unsigned address ceiling (`u64::MAX = 2^64 - 1`, `heap.rs:94`). -/
def u64Max : Nat := 0xFFFF_FFFF_FFFF_FFFF

def Heap.WellFormed64 (h : Heap) : Prop :=
  h.WellFormed ∧ 1 ≤ h.nextId ∧ h.nextId ≤ u64Max

/-- Fallible 64-bit checked strided allocation mirroring `Heap::try_alloc_with_stride` (`heap.rs:94-100`).
    Returns `none` if `nextId + max stride 1 > u64::MAX` (never wrapping or saturating at `u64::MAX`). -/
def Heap.tryAllocWithStride (h : Heap) (obj : HeapObj) (stride : Nat) : Option (Heap × BlockId) :=
  let bid := h.nextId
  let step := max stride 1
  if bid + step ≤ u64Max then
    some (h.allocWithStride obj stride)
  else
    none

/-- **Theorem 5a (`try_alloc_with_stride` 64-Bit Checked Monotonicity & Disjointness):** -/
theorem tryAllocWithStride_checked_monotone (h : Heap) (obj : HeapObj) (stride : Nat)
    (hWf64 : h.WellFormed64)
    {hPost : Heap} {bid : BlockId}
    (hSome : h.tryAllocWithStride obj stride = some (hPost, bid)) :
    bid = h.nextId ∧
    1 ≤ bid ∧
    bid < u64Max ∧
    h.get bid = none ∧
    hPost.get bid = some obj ∧
    h.nextId < hPost.nextId ∧
    hPost.WellFormed64 ∧
    (∀ k, k ≠ bid → hPost.get k = h.get k) := by
  unfold Heap.tryAllocWithStride at hSome
  dsimp only at hSome
  by_cases hFit : h.nextId + max stride 1 ≤ u64Max
  · rw [if_pos hFit] at hSome
    simp only [Option.some.injEq] at hSome
    have hPostEq : hPost = (h.allocWithStride obj stride).1 := (congrArg Prod.fst hSome).symm
    have hBidEq : bid = (h.allocWithStride obj stride).2 := (congrArg Prod.snd hSome).symm
    subst hPostEq hBidEq
    have hFresh := allocWithStride_fresh h obj stride hWf64.1
    have hStepPos : 1 ≤ max stride 1 := Nat.le_max_right stride 1
    have hBidLtMax : h.nextId < u64Max := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hStepPos) hFit
    have hNextGe1 : 1 ≤ (h.allocWithStride obj stride).1.nextId :=
      Nat.le_trans hWf64.2.1 (Nat.le_of_lt hFresh.2.2.2.1)
    have hNextLeMax : (h.allocWithStride obj stride).1.nextId ≤ u64Max := by
      simpa [Heap.allocWithStride] using hFit
    refine ⟨hFresh.1, ?_, ?_, hFresh.2.1, hFresh.2.2.1, hFresh.2.2.2.1,
      ⟨hFresh.2.2.2.2, hNextGe1, hNextLeMax⟩, ?_⟩
    · simpa [Heap.allocWithStride] using hWf64.2.1
    · simpa [Heap.allocWithStride] using hBidLtMax
    · intro k hNe
      have hNeNext : k ≠ h.nextId := by simpa [Heap.allocWithStride] using hNe
      exact allocWithStride_preserves_ne h obj stride k hNeNext
  · rw [if_neg hFit] at hSome
    nomatch hSome

/-- **Theorem 5b (`try_alloc_with_stride` Deterministic `None` on 64-Bit Address Exhaustion):** -/
theorem tryAllocWithStride_overflow_none (h : Heap) (obj : HeapObj) (stride : Nat)
    (hOv : u64Max < h.nextId + max stride 1) :
    h.tryAllocWithStride obj stride = none := by
  unfold Heap.tryAllocWithStride
  dsimp only
  exact if_neg (Nat.not_le_of_gt hOv)

/-- 64-bit hardware bit-vector stride step `stride.max(1)` (`heap.rs:96`). -/
def bv64StrideStep (stride : BitVec 64) : BitVec 64 :=
  if stride == 0#64 then 1#64 else stride

/-- Exact 64-bit unsigned `checked_add` guard on `BitVec 64`. -/
def bv64CheckedAddOk (nextId stride : BitVec 64) : Bool :=
  let step := bv64StrideStep stride
  !BitVec.ult (nextId + step) nextId

/-- **Theorem 5c (`BVDecide` 64-Bit `checked_add(stride.max(1))` Strict Unsigned Growth):** -/
theorem bv64_checked_alloc_strict_lt (nextId stride : BitVec 64)
    (hOk : bv64CheckedAddOk nextId stride = true) :
    BitVec.ult nextId (nextId + bv64StrideStep stride) = true := by
  unfold bv64CheckedAddOk bv64StrideStep at *
  bv_decide

/-- **Theorem 5d (`BVDecide` `u64::MAX` Never Saturates or Re-Issues `0xFFFF_FFFF_FFFF_FFFF`):** -/
theorem bv64_u64Max_always_overflows (stride : BitVec 64) :
    bv64CheckedAddOk 0xFFFF_FFFF_FFFF_FFFF#64 stride = false := by
  unfold bv64CheckedAddOk bv64StrideStep
  bv_decide

theorem filter_eq_self_of_forall_true {pred : α → Bool} :
    ∀ xs : List α, (∀ x ∈ xs, pred x = true) → xs.filter pred = xs
  | [], _ => rfl
  | x :: rest, hAll => by
    have hx : pred x = true := hAll x (List.Mem.head _)
    simp [List.filter, hx,
      filter_eq_self_of_forall_true rest (fun y hy => hAll y (List.Mem.tail _ hy))]

/-- **Theorem 5e (Mark-Sweep GC Idempotence):** -/
theorem collectGarbage_idempotent (h : Heap) (roots : List BlockId) :
    (h.collectGarbage roots).collectGarbage roots = h.collectGarbage roots := by
  let after := h.collectGarbage roots
  have hKeepAll : after.entries.filter (fun p => execReach after roots p.1) = after.entries := by
    apply filter_eq_self_of_forall_true
    intro p hp
    have hpFilt : p ∈ h.entries.filter (fun q => execReach h roots q.1) := hp
    rw [List.mem_filter] at hpFilt
    have hReachBefore : Reach h roots p.1 := (execReach_iff_reach h roots p.1).mp hpFilt.2
    have hReachAfter : Reach after roots p.1 := (collectGarbage_reach_iff h roots p.1).mpr hReachBefore
    exact (execReach_iff_reach after roots p.1).mpr hReachAfter
  cases h with
  | mk nid ents =>
    simp only [Heap.collectGarbage, after] at hKeepAll ⊢
    exact congrArg (Heap.mk nid) hKeepAll

/-- IEEE-754 binary64 `NaN` bit check mirroring `a.is_nan()` in `check_val_pair` (`heap.rs:306`). -/
def isNanBits64 (bits : BitVec 64) : Bool :=
  ((bits >>> 52) &&& 0x7FF#64) == 0x7FF#64 && (bits &&& 0x000F_FFFF_FFFF_FFFF#64) != 0#64

/-- Scalar/pointer pair verifier mirroring `check_val_pair` (`heap.rs:299-319`). -/
def checkValPair (vb va : RuntimeVal) : Option (List (BlockId × BlockId)) :=
  match vb, va with
  | .num a, .num b =>
    if (isNanBits64 a && isNanBits64 b) || a == b then some [] else none
  | .bool a, .bool b => if a == b then some [] else none
  | .str a, .str b => if a == b then some [] else none
  | .unit, .unit => some []
  | .ptr pb, .ptr pa => some [(pb, pa)]
  | _, _ => none

def checkValListPairs : List RuntimeVal → List RuntimeVal → Option (List (BlockId × BlockId))
  | [], [] => some []
  | vb :: restB, va :: restA =>
    match checkValPair vb va, checkValListPairs restB restA with
    | some ps1, some ps2 => some (ps1 ++ ps2)
    | _, _ => none
  | _, _ => none

def checkFieldListPairs :
    List (FieldName × RuntimeVal) → List (FieldName × RuntimeVal) → Option (List (BlockId × BlockId))
  | [], [] => some []
  | (kb, vb) :: restB, (ka, va) :: restA =>
    if kb == ka then
      match checkValPair vb va, checkFieldListPairs restB restA with
      | some ps1, some ps2 => some (ps1 ++ ps2)
      | _, _ => none
    else
      none
  | _, _ => none

def checkObjPair (ob oa : HeapObj) : Option (List (BlockId × BlockId)) :=
  match ob, oa with
  | .array eb, .array ea => checkValListPairs eb ea
  | .record nb fb, .record na fa =>
    if nb == na then checkFieldListPairs fb fa else none
  | .closure fnb epb, .closure fna epa =>
    if fnb == fna then some [(epb, epa)] else none
  | _, _ => none

abbrev AddrMap := List (BlockId × BlockId)

def lookupAddr (id : BlockId) : AddrMap → Option BlockId
  | [] => none
  | (k, v) :: rest => if k == id then some v else lookupAddr id rest

/-- Exact partial-bijection invariant between `fwd` (`before -> after`) and `rev` (`after -> before`). -/
def IsBijectiveAddrPair (fwd rev : AddrMap) : Prop :=
  (∀ b a, lookupAddr b fwd = some a ↔ lookupAddr a rev = some b) ∧
  fwd.length = rev.length

def AddrArenaValid (before after : Heap) (fwd : AddrMap) : Prop :=
  ∀ b a, lookupAddr b fwd = some a →
    b < before.nextId ∧ a < after.nextId ∧ (before.get b).isSome = true ∧ (after.get a).isSome = true

theorem isBijectiveAddrPair_insert {fwd rev : AddrMap} {bId aId : BlockId}
    (hBij : IsBijectiveAddrPair fwd rev)
    (hFwdNone : lookupAddr bId fwd = none)
    (hRevNone : lookupAddr aId rev = none) :
    IsBijectiveAddrPair ((bId, aId) :: fwd) ((aId, bId) :: rev) := by
  refine ⟨?_, congrArg Nat.succ hBij.2⟩
  intro b a
  simp only [lookupAddr]
  cases hb : (bId == b) with
  | true =>
    have hbEq : bId = b := LawfulBEq.eq_of_beq hb
    subst hbEq
    cases ha : (aId == a) with
    | true =>
      have haEq : aId = a := LawfulBEq.eq_of_beq ha
      subst haEq
      simp
    | false =>
      simp only [if_true, Bool.false_eq_true, if_false]
      constructor
      · intro hEq
        cases hEq
        simp at ha
      · intro hRev
        have hFwd : lookupAddr bId fwd = some a := (hBij.1 bId a).mpr hRev
        rw [hFwdNone] at hFwd
        nomatch hFwd
  | false =>
    simp only [Bool.false_eq_true, if_false]
    cases ha : (aId == a) with
    | true =>
      have haEq : aId = a := LawfulBEq.eq_of_beq ha
      subst haEq
      simp only [if_true]
      constructor
      · intro hFwd
        have hRev : lookupAddr aId rev = some b := (hBij.1 b aId).mp hFwd
        rw [hRevNone] at hRev
        nomatch hRev
      · intro hEq
        cases hEq
        simp at hb
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact hBij.1 b a

/-- Lockstep BFS graph-isomorphism checker mirroring `verify_gc_isomorphism` (`heap.rs:193-285`). -/
def verifyGcBfs (before after : Heap) :
    Nat → List (BlockId × BlockId) → AddrMap → AddrMap → Option (AddrMap × AddrMap)
  | _, [], fwd, rev => some (fwd, rev)
  | 0, _ :: _, _, _ => none
  | fuel + 1, (bId, aId) :: queue, fwd, rev =>
    match lookupAddr bId fwd with
    | some existingA =>
      if existingA == aId then
        verifyGcBfs before after fuel queue fwd rev
      else
        none
    | none =>
      match lookupAddr aId rev with
      | some _ => none
      | none =>
        match before.get bId, after.get aId with
        | some ob, some oa =>
          if decide (bId < before.nextId) && decide (aId < after.nextId) then
            match checkObjPair ob oa with
            | some childPairs =>
              verifyGcBfs before after fuel (queue ++ childPairs)
                ((bId, aId) :: fwd) ((aId, bId) :: rev)
            | none => none
          else
            none
        | _, _ => none

def heapEdgeBudget (h : Heap) : Nat :=
  h.entries.foldr (fun p acc => p.2.children.length + acc) 0

/-- Full executable CertiGC isomorphism verifier mirroring `verify_gc_isomorphism` (`heap.rs:178-297`). -/
def verifyGcIsomorphism (before after : Heap) (rootsBefore rootsAfter : List BlockId) : Bool :=
  if rootsBefore.length == rootsAfter.length then
    let initQueue := rootsBefore.zip rootsAfter
    let fuel := initQueue.length + heapEdgeBudget before + before.entries.length + 1
    match verifyGcBfs before after fuel initQueue [] [] with
    | some (_, rev) => verifyGcGuards before after rev.length
    | none => false
  else
    false

theorem verifyGcBfs_sound_bijection (before after : Heap) :
    ∀ fuel queue fwd rev fwdOut revOut,
      IsBijectiveAddrPair fwd rev →
      AddrArenaValid before after fwd →
      verifyGcBfs before after fuel queue fwd rev = some (fwdOut, revOut) →
      IsBijectiveAddrPair fwdOut revOut ∧ AddrArenaValid before after fwdOut
  | _, [], fwd, rev, fwdOut, revOut, hBij, hValid, hRes => by
    simp only [verifyGcBfs, Option.some.injEq, Prod.mk.injEq] at hRes
    rcases hRes with ⟨rfl, rfl⟩
    exact ⟨hBij, hValid⟩
  | 0, _ :: _, _, _, _, _, _, _, hRes => nomatch hRes
  | fuel + 1, (bId, aId) :: queue, fwd, rev, fwdOut, revOut, hBij, hValid, hRes => by
    simp only [verifyGcBfs] at hRes
    cases hFwd : lookupAddr bId fwd with
    | some existingA =>
      rw [hFwd] at hRes
      dsimp only at hRes
      cases hEq : (existingA == aId) with
      | false =>
        rw [hEq, if_neg Bool.noConfusion] at hRes
        nomatch hRes
      | true =>
        rw [hEq, if_pos rfl] at hRes
        exact verifyGcBfs_sound_bijection before after fuel queue fwd rev fwdOut revOut hBij hValid hRes
    | none =>
      rw [hFwd] at hRes
      dsimp only at hRes
      cases hRev : lookupAddr aId rev with
      | some _ => rw [hRev] at hRes; nomatch hRes
      | none =>
        rw [hRev] at hRes
        dsimp only at hRes
        cases hbGet : before.get bId with
        | none => rw [hbGet] at hRes; nomatch hRes
        | some ob =>
          rw [hbGet] at hRes
          cases haGet : after.get aId with
          | none => rw [haGet] at hRes; nomatch hRes
          | some oa =>
            rw [haGet] at hRes
            dsimp only at hRes
            cases hBounds : (decide (bId < before.nextId) && decide (aId < after.nextId)) with
            | false =>
              rw [hBounds, if_neg Bool.noConfusion] at hRes
              nomatch hRes
            | true =>
              rw [hBounds, if_pos rfl] at hRes
              cases hChk : checkObjPair ob oa with
              | none => rw [hChk] at hRes; nomatch hRes
              | some childPairs =>
                rw [hChk] at hRes
                dsimp only at hRes
                have hBijNext := isBijectiveAddrPair_insert hBij hFwd hRev
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hBounds
                have hValidNext : AddrArenaValid before after ((bId, aId) :: fwd) := by
                  intro b a hLook
                  simp only [lookupAddr] at hLook
                  cases hbb : (bId == b) with
                  | true =>
                    rw [hbb, if_pos rfl] at hLook
                    simp only [Option.some.injEq] at hLook
                    have hbEq : bId = b := LawfulBEq.eq_of_beq hbb
                    subst hbEq hLook
                    exact ⟨hBounds.1, hBounds.2, by simp [hbGet], by simp [haGet]⟩
                  | false =>
                    rw [hbb, if_neg Bool.noConfusion] at hLook
                    exact hValid b a hLook
                exact verifyGcBfs_sound_bijection before after fuel (queue ++ childPairs)
                  ((bId, aId) :: fwd) ((aId, bId) :: rev) fwdOut revOut hBijNext hValidNext hRes

/-- **Theorem 5f (`verifyGcIsomorphism` Bijectivity, Arena Validity & `verifyGcGuards` Soundness):** -/
theorem verifyGcIsomorphism_implies_bijection_and_guards
    (before after : Heap) (rootsBefore rootsAfter : List BlockId)
    (hOk : verifyGcIsomorphism before after rootsBefore rootsAfter = true) :
    rootsBefore.length = rootsAfter.length ∧
    before.nextId ≤ after.nextId ∧
    ∃ fwd rev,
      IsBijectiveAddrPair fwd rev ∧
      AddrArenaValid before after fwd ∧
      verifyGcGuards before after rev.length = true ∧
      after.liveCount = rev.length ∧
      (∀ b1 b2 a, lookupAddr b1 fwd = some a → lookupAddr b2 fwd = some a → b1 = b2) := by
  unfold verifyGcIsomorphism at hOk
  cases hLen : (rootsBefore.length == rootsAfter.length) with
  | false =>
    rw [hLen, if_neg Bool.noConfusion] at hOk
    nomatch hOk
  | true =>
    rw [hLen, if_pos rfl] at hOk
    let initQueue := rootsBefore.zip rootsAfter
    let fuel := initQueue.length + heapEdgeBudget before + before.entries.length + 1
    change (match verifyGcBfs before after fuel initQueue [] [] with
      | some (_, rev) => verifyGcGuards before after rev.length
      | none => false) = true at hOk
    cases hBfs : verifyGcBfs before after fuel initQueue [] [] with
    | none => rw [hBfs] at hOk; nomatch hOk
    | some pair =>
      rw [hBfs] at hOk
      rcases pair with ⟨fwd, rev⟩
      have hBijInit : IsBijectiveAddrPair [] [] :=
        ⟨fun _ _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h), rfl⟩
      have hValidInit : AddrArenaValid before after [] := fun _ _ h => nomatch h
      have ⟨hBij, hValid⟩ := verifyGcBfs_sound_bijection before after fuel initQueue [] [] fwd rev
        hBijInit hValidInit hBfs
      have hGuards := hOk
      unfold verifyGcGuards at hOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
      refine ⟨LawfulBEq.eq_of_beq hLen, hOk.1, fwd, rev, hBij, hValid, hGuards, hOk.2, ?_⟩
      intro b1 b2 a hb1 hb2
      have hr1 : lookupAddr a rev = some b1 := (hBij.1 b1 a).mp hb1
      have hr2 : lookupAddr a rev = some b2 := (hBij.1 b2 a).mp hb2
      rw [hr1] at hr2
      injection hr2

/-- **Theorem 5g (Transitive Child Survival & `shadow_roots.truncate(mark)` Reclamation):** -/
theorem shadow_root_transitive_child_survives_gc (h : Heap) (shadowRoots frameRoots : List BlockId)
    (tempId childId : BlockId) (tempObj childObj : HeapObj)
    (hPinned : tempId ∈ shadowRoots)
    (hTempLive : h.get tempId = some tempObj)
    (hChild : childId ∈ tempObj.children)
    (hChildLive : h.get childId = some childObj) :
    (h.collectGarbage (shadowRoots ++ frameRoots)).get childId = some childObj := by
  have hIn : tempId ∈ shadowRoots ++ frameRoots := List.mem_append_left frameRoots hPinned
  have hReachTemp : Reach h (shadowRoots ++ frameRoots) tempId :=
    Reach.root tempId tempObj hIn hTempLive
  have hReachChild : Reach h (shadowRoots ++ frameRoots) childId :=
    Reach.step tempId childId tempObj childObj hReachTemp hTempLive hChild hChildLive
  rw [collectGarbage_preserves_reachable h (shadowRoots ++ frameRoots) childId hReachChild, hChildLive]

theorem take_append_prefix_exact (xs ys : List α) :
    (xs ++ ys).take xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [List.take, ih]

theorem shadow_root_truncate_reclaims_unreferenced
    (h : Heap) (baseShadow pinnedTemps frameRoots : List BlockId) (tempId : BlockId)
    (hUnreachAfterTrunc : ¬ Reach h (baseShadow ++ frameRoots) tempId) :
    let activeShadow := baseShadow ++ pinnedTemps
    let truncatedShadow := activeShadow.take baseShadow.length
    truncatedShadow = baseShadow ∧
    (h.collectGarbage (truncatedShadow ++ frameRoots)).get tempId = none := by
  dsimp only
  have hTake := take_append_prefix_exact baseShadow pinnedTemps
  refine ⟨hTake, ?_⟩
  rw [hTake]
  exact collectGarbage_reclaims_unreachable h (baseShadow ++ frameRoots) tempId hUnreachAfterTrunc

/-- Heap-level `MirStmt::RecordSet` (`interp.rs:387-409`) & `MirExpr::RecordGet` (`interp.rs:723-733`). -/
def updateEntriesObj (target : BlockId) (newObj : HeapObj) :
    List (BlockId × HeapObj) → List (BlockId × HeapObj)
  | [] => []
  | (k, o) :: rest =>
    if k == target then (k, newObj) :: rest else (k, o) :: updateEntriesObj target newObj rest

theorem lookupEntries_update_same {target : BlockId} {oldObj : HeapObj} (newObj : HeapObj) :
    ∀ entries, lookupEntries target entries = some oldObj →
      lookupEntries target (updateEntriesObj target newObj entries) = some newObj
  | [], h => nomatch h
  | (k, o) :: rest, h => by
    simp only [lookupEntries] at h
    cases hBeq : (k == target) with
    | true =>
      simp [updateEntriesObj, hBeq, lookupEntries]
    | false =>
      rw [hBeq, if_neg Bool.noConfusion] at h
      simp [updateEntriesObj, hBeq, lookupEntries, lookupEntries_update_same newObj rest h]

theorem lookupEntries_update_other {target other : BlockId} (newObj : HeapObj) (hNe : target ≠ other) :
    ∀ entries, lookupEntries other (updateEntriesObj target newObj entries) = lookupEntries other entries
  | [] => rfl
  | (k, o) :: rest => by
    cases hkt : (k == target) with
    | true =>
      have hkEq : k = target := LawfulBEq.eq_of_beq hkt
      have hko : (k == other) = false := by
        cases hb : (k == other) with
        | false => rfl
        | true => exact False.elim (hNe (hkEq.symm.trans (LawfulBEq.eq_of_beq hb)))
      simp [updateEntriesObj, hkt, lookupEntries, hko]
    | false =>
      simp only [updateEntriesObj, hkt, Bool.false_eq_true, if_false, lookupEntries]
      cases (k == other) with
      | true => rfl
      | false => exact lookupEntries_update_other newObj hNe rest

theorem lookupEntries_update_none {target other : BlockId} (newObj : HeapObj) :
    ∀ entries, lookupEntries other entries = none →
      lookupEntries other (updateEntriesObj target newObj entries) = none
  | [], _ => rfl
  | (k, o) :: rest, hNone => by
    simp only [lookupEntries] at hNone
    cases hko : (k == other) with
    | true => rw [hko, if_pos rfl] at hNone; nomatch hNone
    | false =>
      rw [hko, if_neg Bool.noConfusion] at hNone
      cases hkt : (k == target) with
      | true => simp [updateEntriesObj, hkt, lookupEntries, hko, hNone]
      | false => simp [updateEntriesObj, hkt, lookupEntries, hko, lookupEntries_update_none newObj rest hNone]

def Heap.recordGet (h : Heap) (ptr : BlockId) (field : FieldName) : Option RuntimeVal :=
  match h.get ptr with
  | some (.record _ fields) => lookupField field fields
  | _ => none

def Heap.recordSet (h : Heap) (ptr : BlockId) (field : FieldName) (val : RuntimeVal) : Option Heap :=
  match h.get ptr with
  | some (.record name fields) =>
    let updated := HeapObj.record name (upsertField field val fields)
    some { nextId := h.nextId, entries := updateEntriesObj ptr updated h.entries }
  | _ => none

/-- **Theorem 5h (Heap-Level `RecordSet` Read-Over-Write, Frame & `WellFormed` Preservation):** -/
theorem heap_recordSet_laws (h : Heap) (ptr : BlockId) (name : String)
    (fields : List (FieldName × RuntimeVal)) (field : FieldName) (val : RuntimeVal)
    (hWf : h.WellFormed)
    (hGet : h.get ptr = some (.record name fields)) :
    ∃ h',
      h.recordSet ptr field val = some h' ∧
      h'.nextId = h.nextId ∧
      h'.WellFormed ∧
      h'.recordGet ptr field = some val ∧
      (∀ f', field ≠ f' → h'.recordGet ptr f' = h.recordGet ptr f') ∧
      (∀ k, ptr ≠ k → h'.get k = h.get k) := by
  let updated := HeapObj.record name (upsertField field val fields)
  let h' : Heap := { nextId := h.nextId, entries := updateEntriesObj ptr updated h.entries }
  have hGetUpd : h'.get ptr = some updated :=
    lookupEntries_update_same updated h.entries hGet
  have hNoDupUpd : ∀ entries, NoDupIds entries → NoDupIds (updateEntriesObj ptr updated entries) := by
    intro entries hNd
    induction entries with
    | nil => trivial
    | cons hd tl ih =>
      rcases hd with ⟨k, o⟩
      rcases hNd with ⟨hkNone, hNdTl⟩
      cases hkp : (k == ptr) with
      | true => simp [updateEntriesObj, hkp, NoDupIds, hkNone, hNdTl]
      | false =>
        simp only [updateEntriesObj, hkp, Bool.false_eq_true, if_false, NoDupIds]
        exact ⟨lookupEntries_update_none updated tl hkNone, ih hNdTl⟩
  have hBelowUpd : ∀ entries, AllBelow h.nextId entries →
      AllBelow h.nextId (updateEntriesObj ptr updated entries) := by
    intro entries hAb
    induction entries with
    | nil => trivial
    | cons hd tl ih =>
      rcases hd with ⟨k, o⟩
      rcases hAb with ⟨hkLt, hAbTl⟩
      cases hkp : (k == ptr) with
      | true => simp [updateEntriesObj, hkp, AllBelow, hkLt, hAbTl]
      | false => simp [updateEntriesObj, hkp, AllBelow, hkLt, ih hAbTl]
  refine ⟨h', ?_, rfl, ⟨hNoDupUpd h.entries hWf.1, hBelowUpd h.entries hWf.2⟩, ?_, ?_, ?_⟩
  · simp [Heap.recordSet, hGet, h', updated]
  · simp [Heap.recordGet, hGetUpd, updated, lookupField_upsert_same]
  · intro f' hNe
    simp [Heap.recordGet, hGetUpd, hGet, updated, lookupField_upsert_other field f' val hNe]
  · intro k hNe
    exact lookupEntries_update_other updated hNe h.entries

/-- Bounds-checked `MirStmt::ArraySet` (`interp.rs:344-368`) & `MirStmt::ArrayPush` (`interp.rs:369-386`). -/
def checkedArraySet (elems : List RuntimeVal) (idx : Int) (val : RuntimeVal) : Option (List RuntimeVal) :=
  if _ : 0 ≤ idx then
    if _ : idx < (elems.length : Int) then
      some (elems.set idx.toNat val)
    else
      none
  else
    none

def arrayPush (elems : List RuntimeVal) (val : RuntimeVal) : List RuntimeVal :=
  elems ++ [val]

/-- **Theorem 5i (`ArraySet` & `ArrayPush` Length, Read-Over-Write, Frame & OOB Trap Laws):** -/
theorem checkedArraySet_length {elems elems' : List RuntimeVal} {idx : Int} {val : RuntimeVal}
    (hSet : checkedArraySet elems idx val = some elems') :
    elems'.length = elems.length := by
  unfold checkedArraySet at hSet
  by_cases h1 : 0 ≤ idx
  · rw [dif_pos h1] at hSet
    by_cases h2 : idx < (elems.length : Int)
    · rw [dif_pos h2] at hSet
      simp only [Option.some.injEq] at hSet
      subst hSet
      exact List.length_set elems idx.toNat val
    · rw [dif_neg h2] at hSet; nomatch hSet
  · rw [dif_neg h1] at hSet; nomatch hSet

theorem checkedArrayGet_set_same (elems : List RuntimeVal) (idx : Int) (val : RuntimeVal)
    (hNonNeg : 0 ≤ idx) (hLt : idx < (elems.length : Int)) :
    ∃ elems', checkedArraySet elems idx val = some elems' ∧ checkedArrayGet elems' idx = some val := by
  refine ⟨elems.set idx.toNat val, ?_, ?_⟩
  · unfold checkedArraySet
    rw [dif_pos hNonNeg, dif_pos hLt]
  · have hLen : (elems.set idx.toNat val).length = elems.length := List.length_set elems idx.toNat val
    have hNatSet : idx.toNat < (elems.set idx.toNat val).length := by omega
    unfold checkedArrayGet
    rw [dif_pos hNonNeg, dif_pos (by omega)]
    exact congrArg some (List.getElem_set_self hNatSet)

theorem checkedArrayGet_set_other (elems : List RuntimeVal) (idx idx' : Int) (val : RuntimeVal)
    (hNonNeg : 0 ≤ idx) (_hLt : idx < (elems.length : Int)) (hNe : idx ≠ idx') :
    checkedArrayGet (elems.set idx.toNat val) idx' = checkedArrayGet elems idx' := by
  have hLen : (elems.set idx.toNat val).length = elems.length := List.length_set elems idx.toNat val
  by_cases h1 : 0 ≤ idx'
  · by_cases h2 : idx' < (elems.length : Int)
    · have h2Set : idx' < ((elems.set idx.toNat val).length : Int) := by omega
      have hNeNat : idx.toNat ≠ idx'.toNat := by omega
      unfold checkedArrayGet
      rw [dif_pos h1, dif_pos h2Set, dif_pos h1, dif_pos h2]
      exact congrArg some (List.getElem_set_ne hNeNat (by omega))
    · have h2Set : ¬ (idx' < ((elems.set idx.toNat val).length : Int)) := by omega
      unfold checkedArrayGet
      rw [dif_pos h1, dif_neg h2Set, dif_pos h1, dif_neg h2]
  · unfold checkedArrayGet
    rw [dif_neg h1, dif_neg h1]

theorem checkedArraySet_oob_traps (elems : List RuntimeVal) (idx : Int) (val : RuntimeVal)
    (hOob : idx < 0 ∨ (elems.length : Int) ≤ idx) :
    checkedArraySet elems idx val = none := by
  rcases hOob with hNeg | hGe
  · have hNot : ¬ (0 ≤ idx) := by omega
    unfold checkedArraySet
    exact dif_neg hNot
  · by_cases h1 : 0 ≤ idx
    · have hNotLt : ¬ (idx < (elems.length : Int)) := by omega
      unfold checkedArraySet
      rw [dif_pos h1, dif_neg hNotLt]
    · unfold checkedArraySet
      exact dif_neg h1

theorem arrayPush_length (elems : List RuntimeVal) (val : RuntimeVal) :
    (arrayPush elems val).length = elems.length + 1 := by
  simp [arrayPush]

theorem checkedArrayGet_push_last (elems : List RuntimeVal) (val : RuntimeVal) :
    checkedArrayGet (arrayPush elems val) (elems.length : Int) = some val := by
  have hNonNeg : (0 : Int) ≤ (elems.length : Int) := by omega
  have hLt : (elems.length : Int) < ((arrayPush elems val).length : Int) := by
    simp [arrayPush]; omega
  unfold checkedArrayGet
  rw [dif_pos hNonNeg, dif_pos hLt]
  have hToNat : (elems.length : Int).toNat = elems.length := by omega
  simp [arrayPush, hToNat]

theorem checkedArrayGet_push_older (elems : List RuntimeVal) (val : RuntimeVal) (idx : Int)
    (hNonNeg : 0 ≤ idx) (hLt : idx < (elems.length : Int)) :
    checkedArrayGet (arrayPush elems val) idx = checkedArrayGet elems idx := by
  have hLtPush : idx < ((arrayPush elems val).length : Int) := by
    simp [arrayPush]; omega
  have hNat : idx.toNat < elems.length := by omega
  unfold checkedArrayGet
  rw [dif_pos hNonNeg, dif_pos hLtPush, dif_pos hNonNeg, dif_pos hLt]
  exact congrArg some (List.getElem_append_left hNat)

/-! ## 6. Additional `Exists` Non-Vacuity Witnesses for Strengthened Theorems -/

def cyclicTwoBlockBefore : Heap :=
  { nextId := 13
  , entries :=
      [ (12, .array [.num 99#64])
      , (11, .record "Node" [("next", .ptr 10), ("tag", .num 0x8000_0000_0000_0000#64)])
      , (10, .record "Node" [("next", .ptr 11), ("tag", .num 0x8000_0000_0000_0000#64)])
      ] }

def cyclicTwoBlockRelocated : Heap :=
  { nextId := 22
  , entries :=
      [ (21, .record "Node" [("next", .ptr 20), ("tag", .num 0x8000_0000_0000_0000#64)])
      , (20, .record "Node" [("next", .ptr 21), ("tag", .num 0x8000_0000_0000_0000#64)])
      ] }

def cyclicTwoBlockCollapsed : Heap :=
  { nextId := 22
  , entries :=
      [ (20, .record "Node" [("next", .ptr 20), ("tag", .num 0x8000_0000_0000_0000#64)])
      ] }

def cyclicTwoBlockBrokenBackedge : Heap :=
  { nextId := 22
  , entries :=
      [ (21, .record "Node" [("next", .ptr 21), ("tag", .num 0x8000_0000_0000_0000#64)])
      , (20, .record "Node" [("next", .ptr 21), ("tag", .num 0x8000_0000_0000_0000#64)])
      ] }

def cyclicTwoBlockShrunkNextId : Heap :=
  { nextId := 12
  , entries :=
      [ (11, .record "Node" [("next", .ptr 10), ("tag", .num 0x8000_0000_0000_0000#64)])
      , (10, .record "Node" [("next", .ptr 11), ("tag", .num 0x8000_0000_0000_0000#64)])
      ] }

def cyclicTwoBlockPlusZeroCorrupt : Heap :=
  { nextId := 22
  , entries :=
      [ (21, .record "Node" [("next", .ptr 20), ("tag", .num 0#64)])
      , (20, .record "Node" [("next", .ptr 21), ("tag", .num 0x8000_0000_0000_0000#64)])
      ] }

/-- **Witness 6a (Non-Vacuity of `tryAllocWithStride` Checked Success & `u64::MAX` Exhaustion):** -/
theorem nonVacuous_tryAllocWithStride_64 :
    ∃ (hOk hExhausted : Heap) (obj : HeapObj) (hPost : Heap) (bid : BlockId),
      hOk.WellFormed64 ∧
      hOk.tryAllocWithStride obj 4 = some (hPost, bid) ∧
      bid = 10 ∧
      hPost.nextId = 14 ∧
      hPost.WellFormed64 ∧
      hExhausted.nextId = u64Max ∧
      hExhausted.tryAllocWithStride obj 1 = none ∧
      bv64CheckedAddOk 10#64 4#64 = true ∧
      bv64CheckedAddOk 0xFFFF_FFFF_FFFF_FFFF#64 1#64 = false := by
  let hOk := Heap.empty 10
  let obj := HeapObj.array [.num 7#64]
  let hExhausted : Heap := { nextId := u64Max, entries := [] }
  have hWfOk : hOk.WellFormed64 := ⟨⟨trivial, trivial⟩, by decide, by decide⟩
  have hSome : hOk.tryAllocWithStride obj 4 = some (hOk.allocWithStride obj 4) := by decide
  have hMono := tryAllocWithStride_checked_monotone hOk obj 4 hWfOk hSome
  refine ⟨hOk, hExhausted, obj, (hOk.allocWithStride obj 4).1, (hOk.allocWithStride obj 4).2,
    hWfOk, hSome, by decide, by decide, hMono.2.2.2.2.2.2.1, rfl, by decide, by decide, by decide⟩

/-- **Witness 6b (Non-Vacuity of `verifyGcIsomorphism` & `verifyGcGuards` Bijectivity on Cyclic Two-Block Graphs + GC Idempotence):** -/
theorem nonVacuous_verifyGcIsomorphism_cyclic_two_block :
    ∃ (before swept relocated collapsed broken shrunk negZeroBad : Heap),
      swept = before.collectGarbage [10] ∧
      swept.collectGarbage [10] = swept ∧
      verifyGcIsomorphism before swept [10] [10] = true ∧
      verifyGcIsomorphism before relocated [10] [20] = true ∧
      verifyGcGuards before relocated 2 = true ∧
      verifyGcIsomorphism before collapsed [10] [20] = false ∧
      verifyGcIsomorphism before broken [10] [20] = false ∧
      verifyGcGuards before shrunk 2 = false ∧
      verifyGcIsomorphism before shrunk [10] [10] = false ∧
      verifyGcIsomorphism before negZeroBad [10] [20] = false := by
  exact ⟨cyclicTwoBlockBefore, cyclicTwoBlockBefore.collectGarbage [10], cyclicTwoBlockRelocated,
    cyclicTwoBlockCollapsed, cyclicTwoBlockBrokenBackedge, cyclicTwoBlockShrunkNextId,
    cyclicTwoBlockPlusZeroCorrupt,
    rfl, collectGarbage_idempotent cyclicTwoBlockBefore [10],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Witness 6c (Non-Vacuity of Transitive `shadow_roots` Survival, `truncate` Reclamation, Heap `RecordSet`, `ArraySet` & `ArrayPush`):** -/
theorem nonVacuous_shadow_truncate_recordSet_arrayMut :
    ∃ (h hRecUpdated : Heap) (elems elemsSet elemsPushed : List RuntimeVal),
      (h.collectGarbage ([13] ++ [10])).get 14 ≠ none ∧
      (h.collectGarbage (([10] ++ [13]).take ([10] : List BlockId).length ++ [])).get 13 = none ∧
      h.recordSet 11 "arr" (.num 77#64) = some hRecUpdated ∧
      hRecUpdated.recordGet 11 "arr" = some (.num 77#64) ∧
      checkedArraySet elems 1 (.num 55#64) = some elemsSet ∧
      checkedArrayGet elemsSet 1 = some (.num 55#64) ∧
      checkedArrayGet elemsSet 0 = some (.num 10#64) ∧
      checkedArraySet elems (-1) (.num 55#64) = none ∧
      checkedArraySet elems 2 (.num 55#64) = none ∧
      elemsPushed = arrayPush elems (.num 30#64) ∧
      checkedArrayGet elemsPushed 2 = some (.num 30#64) ∧
      z3T06Guard32 (BitVec.ofInt 32 (-1)) 2#32 = false := by
  let elems : List RuntimeVal := [.num 10#64, .num 20#64]
  refine ⟨cyclicDemoHeap,
    { nextId := 15
    , entries := updateEntriesObj 11 (.record "Env" [("arr", .num 77#64)]) cyclicDemoHeap.entries },
    elems,
    [.num 10#64, .num 55#64],
    [.num 10#64, .num 20#64, .num 30#64],
    by decide, by decide, rfl, by decide,
    by decide, by decide, by decide, by decide, by decide, rfl, by decide, by decide⟩

end FableP2TeamA

#print axioms FableP2TeamA.allocWithStride_fresh
#print axioms FableP2TeamA.allocWithStride_preserves_older
#print axioms FableP2TeamA.tryAllocWithStride_checked_monotone
#print axioms FableP2TeamA.tryAllocWithStride_overflow_none
#print axioms FableP2TeamA.bv64_checked_alloc_strict_lt
#print axioms FableP2TeamA.bv64_u64Max_always_overflows
#print axioms FableP2TeamA.execReach_iff_reach
#print axioms FableP2TeamA.post_gc_alloc_never_collides_pre_gc
#print axioms FableP2TeamA.collectGarbage_isomorphic_and_complete
#print axioms FableP2TeamA.gcStats_partition_conservation
#print axioms FableP2TeamA.collectGarbage_zero_remaining_garbage
#print axioms FableP2TeamA.collectGarbage_idempotent
#print axioms FableP2TeamA.verifyGcGuards_rejects_shrunk_nextId
#print axioms FableP2TeamA.verifyGcGuards_rejects_retained_garbage
#print axioms FableP2TeamA.verifyGcIsomorphism_implies_bijection_and_guards
#print axioms FableP2TeamA.shadow_root_pinned_survives_gc
#print axioms FableP2TeamA.shadow_root_transitive_child_survives_gc
#print axioms FableP2TeamA.shadow_root_truncate_reclaims_unreferenced
#print axioms FableP2TeamA.lookupField_upsert_same
#print axioms FableP2TeamA.lookupField_upsert_other
#print axioms FableP2TeamA.heap_recordSet_laws
#print axioms FableP2TeamA.array_checked_index_safe_omega
#print axioms FableP2TeamA.checkedArrayGet_set_same
#print axioms FableP2TeamA.checkedArrayGet_set_other
#print axioms FableP2TeamA.checkedArrayGet_push_last
#print axioms FableP2TeamA.checkedArrayGet_push_older
#print axioms FableP2TeamA.z3_t06_bv32_guard_implies_ult
#print axioms FableP2TeamA.nonVacuous_allocWithStride
#print axioms FableP2TeamA.nonVacuous_markSweep_and_postGc_monotonicity
#print axioms FableP2TeamA.nonVacuous_array_bounds_guards
#print axioms FableP2TeamA.nonVacuous_tryAllocWithStride_64
#print axioms FableP2TeamA.nonVacuous_verifyGcIsomorphism_cyclic_two_block
#print axioms FableP2TeamA.nonVacuous_shadow_truncate_recordSet_arrayMut
