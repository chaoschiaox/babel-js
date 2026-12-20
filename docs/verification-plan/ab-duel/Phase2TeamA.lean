/-
  Fable Phase 2 Team A: True-Positive & Non-Vacuity Kernel Proofs (Zero Proof Holes)
  ==================================================================================
  Core Lean 4 (`Init` + `Std.Tactic.BVDecide`) constructive formalization for Phase 2 of
  `babel-js` (`sources/src/ir/heap.rs`, `sources/src/ir/interp.rs`, `sources/src/verify/z3_smt.rs`):

    1. Monotonic `BlockId` Heap (`allocWithStride` with `stride >= 1`):
       - Freshness (`h.get h.nextId = none`), strict `nextId` growth, older-block preservation,
         and `WellFormed` (`NoDupIds` + `AllBelow`) invariant preservation.
    2. Executable Constructive Mark-Sweep GC & Transitive Reachability (`Array`, `Record`, `Closure`):
       - Iterative monotone fixed-point marker `execReach` proved equivalent (`iff`) to inductive
         multi-hop graph reachability `Reach` over cyclic heaps without `Classical.choice`.
       - GC `nextId` monotonicity (`(h.collectGarbage roots).nextId = h.nextId`), proving post-GC
         allocations never collide with pre-GC live or reclaimed addresses.
       - Reachable-subgraph preservation (`Reach (h.collectGarbage roots) roots k <-> Reach h roots k`,
         full CertiGC `ReachableSubgraphIso`) AND unreachable-garbage reclamation completeness
         (`liveCount = reachableCount`, `NoDupIds` set-cardinality equivalence, GC idempotence,
         and hardened `verifyGcIsoSpec` rejection of unswept garbage & non-monotone `nextId`).
    3. Shadow-Root Pinning, Nominal Record Read-Over-Write & Array Bounds Safety (`omega` + `bv_decide`):
       - Shadow-root stack preservation across mid-expression GC cycles.
       - Nominal record field `upsert` / `lookup` read-over-write laws.
       - `omega` integer bounds check + `bv_decide` 32-bit signed/unsigned `Z3_T06` guard soundness.
    4. Explicit `Exists` Non-Vacuity Witnesses for every theorem family (including a 5-block cyclic
       heap reclaiming a 2-node unreachable cycle while preserving a 3-node live subgraph).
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
  | 0, m, hBound => by
    have hLe := countMarked_le_length m h.entries
    omega
  | fuel + 1, m, hBound => by
    simp only [iterMark]
    cases hAny : h.entries.any (fun p => !m p.1 && stepMark h m p.1) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ hk => hk, hAny⟩
    | true =>
      simp only [↓reduceIte]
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

/-- Executable Mark-Sweep garbage collector mirroring `Heap::collect_garbage` (`heap.rs:156`). -/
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

/-- Hardened `verify_gc_isomorphism` (`heap.rs:180,268`) boolean gate over `nextId` & `liveCount`. -/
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

/-- Bounds-checked integer array indexing (`interp.rs:753` `checked_index_in_bounds`). -/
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

end FableP2TeamA

#print axioms FableP2TeamA.allocWithStride_fresh
#print axioms FableP2TeamA.allocWithStride_preserves_older
#print axioms FableP2TeamA.execReach_iff_reach
#print axioms FableP2TeamA.post_gc_alloc_never_collides_pre_gc
#print axioms FableP2TeamA.collectGarbage_isomorphic_and_complete
#print axioms FableP2TeamA.gcStats_partition_conservation
#print axioms FableP2TeamA.collectGarbage_zero_remaining_garbage
#print axioms FableP2TeamA.verifyGcGuards_rejects_shrunk_nextId
#print axioms FableP2TeamA.verifyGcGuards_rejects_retained_garbage
#print axioms FableP2TeamA.shadow_root_pinned_survives_gc
#print axioms FableP2TeamA.lookupField_upsert_same
#print axioms FableP2TeamA.lookupField_upsert_other
#print axioms FableP2TeamA.array_checked_index_safe_omega
#print axioms FableP2TeamA.z3_t06_bv32_guard_implies_ult
#print axioms FableP2TeamA.nonVacuous_allocWithStride
#print axioms FableP2TeamA.nonVacuous_markSweep_and_postGc_monotonicity
#print axioms FableP2TeamA.nonVacuous_array_bounds_guards
