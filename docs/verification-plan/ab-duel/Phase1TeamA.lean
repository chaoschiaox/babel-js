/-
  Phase 1 Team A Formal Metatheory (`fable_p1_team_a.lean`)
  =========================================================
  Core Lean 4 (`Init` only, zero proof holes, zero custom axioms) proving:
    1. Polymorphic `Cell_<T>` heap simulation for closure conversion across outer scopes and
       nested closures (including mutated outer closure parameters `cpcell_<p>`) + monotonic
       `CellId` frame isolation across distinct closure instances.
    2. Pure trap-free single-return function inlining soundness (`inline_small_functions` &
       `subst_vars`) over `MirExpr` and `MirStmt` with observable stdout trace and OOB traps,
       including zero-use arguments, multi-use arguments, parameter-name collisions, and
       multi-level nested pure calls `f(g(x))`.
    3. Explicit existential (`∃`) non-vacuity witnesses for every theorem.
-/

namespace FableP1TeamA

abbrev VarId := Nat
abbrev CellId := Nat
abbrev FnId := Nat

/-! ## Part 1: Polymorphic `Cell_<T>` Closure Conversion & Nested Mutated Parameters -/

structure CellHeap (T : Type) where
  nextId : CellId
  cells  : CellId → Option T

def CellHeap.empty : CellHeap T :=
  { nextId := 0, cells := fun _ => none }

def CellHeap.alloc (h : CellHeap T) (init : T) : CellHeap T × CellId :=
  let cid := h.nextId
  ({ nextId := cid + 1
   , cells  := fun k => if k == cid then some init else h.cells k }, cid)

def CellHeap.read (h : CellHeap T) (cid : CellId) : Option T :=
  h.cells cid

def CellHeap.write (h : CellHeap T) (cid : CellId) (v : T) : Option (CellHeap T) :=
  match h.cells cid with
  | none   => none
  | some _ =>
    some { nextId := h.nextId
         , cells  := fun k => if k == cid then some v else h.cells k }

abbrev LexEnv (T : Type) := List (VarId × T)
abbrev CellEnv := List (VarId × CellId)

def lookupAssoc (x : VarId) : List (VarId × α) → Option α
  | [] => none
  | (k, v) :: rest => if k == x then some v else lookupAssoc x rest

def updateLex (x : VarId) (v : T) : LexEnv T → Option (LexEnv T)
  | [] => none
  | (k, old) :: rest =>
    if k == x then some ((k, v) :: rest)
    else match updateLex x v rest with
         | some rest' => some ((k, old) :: rest')
         | none => none

/-- Projects a `CellEnv` onto a closure's free-variable list `caps` (`Env_Clo` record). -/
def projectCellEnv (caps : List VarId) (cenv : CellEnv) : CellEnv :=
  caps.filterMap (fun x =>
    match lookupAssoc x cenv with
    | some cid => some (x, cid)
    | none => none)

theorem beq_self_nat (n : Nat) : (n == n) = true :=
  LawfulBEq.rfl

theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hEq : (a == b) with
  | false => rfl
  | true => exact False.elim (h (LawfulBEq.eq_of_beq hEq))

theorem lookup_projectCellEnv_none (x : VarId) (caps : List VarId) (cenv : CellEnv)
    (hNone : lookupAssoc x cenv = none) :
    lookupAssoc x (projectCellEnv caps cenv) = none := by
  induction caps with
  | nil => rfl
  | cons c rest ih =>
    simp only [projectCellEnv, List.filterMap]
    cases hVal : lookupAssoc c cenv with
    | none => exact ih
    | some cid =>
      have hNe : c ≠ x := by
        intro hEq
        rw [hEq, hNone] at hVal
        cases hVal
      simp [lookupAssoc, beq_false_of_ne hNe]
      exact ih

theorem lookup_projectCellEnv (x : VarId) (caps : List VarId) (cenv : CellEnv)
    (hMem : x ∈ caps) :
    lookupAssoc x (projectCellEnv caps cenv) = lookupAssoc x cenv := by
  induction caps with
  | nil => nomatch hMem
  | cons c rest ih =>
    simp only [projectCellEnv, List.filterMap]
    cases hVal : lookupAssoc c cenv with
    | none =>
      by_cases hEq : c = x
      · subst hEq
        simpa only [hVal, projectCellEnv] using lookup_projectCellEnv_none c rest cenv hVal
      · cases hMem with
        | head => exact False.elim (hEq rfl)
        | tail _ hTail => exact ih hTail
    | some cid =>
      by_cases hEq : c = x
      · subst hEq
        simp [lookupAssoc, beq_self_nat, hVal]
      · simp only [lookupAssoc, beq_false_of_ne hEq]
        cases hMem with
        | head => exact False.elim (hEq rfl)
        | tail _ hTail => exact ih hTail

theorem updateLex_exists_of_lookup_some {x : VarId} {old : T} (v : T) :
    ∀ (lex : LexEnv T), lookupAssoc x lex = some old →
      ∃ lex', updateLex x v lex = some lex' := by
  intro lex hLook
  induction lex with
  | nil => cases hLook
  | cons hd rest ih =>
    obtain ⟨k, kv⟩ := hd
    simp only [lookupAssoc] at hLook
    simp only [updateLex]
    cases hEq : (k == x) with
    | true => exact ⟨(k, v) :: rest, rfl⟩
    | false =>
      rw [hEq] at hLook
      obtain ⟨rest', hRest'⟩ := ih hLook
      rw [hRest']
      exact ⟨(k, kv) :: rest', rfl⟩

theorem lookup_updateLex {x y : VarId} {v : T} :
    ∀ {lex lex' : LexEnv T}, updateLex x v lex = some lex' →
      lookupAssoc y lex' = (if y == x then some v else lookupAssoc y lex) := by
  intro lex
  induction lex with
  | nil =>
    intro _ hUpd
    cases hUpd
  | cons hd rest ih =>
    obtain ⟨k, old⟩ := hd
    intro lex' hUpd
    simp only [updateLex] at hUpd
    cases hKX : (k == x) with
    | true =>
      rw [hKX] at hUpd
      injection hUpd with hLex'
      subst hLex'
      have hEqKX : k = x := LawfulBEq.eq_of_beq hKX
      subst hEqKX
      cases hKY : (k == y) with
      | true =>
        have hEqKY : k = y := LawfulBEq.eq_of_beq hKY
        subst hEqKY
        simp [lookupAssoc, beq_self_nat]
      | false =>
        have hNeYK : y ≠ k := fun h => by
          rw [h, beq_self_nat] at hKY
          cases hKY
        simp [lookupAssoc, hKY, beq_false_of_ne hNeYK]
    | false =>
      rw [hKX] at hUpd
      cases hRec : updateLex x v rest with
      | none =>
        rw [hRec] at hUpd
        cases hUpd
      | some rest' =>
        rw [hRec] at hUpd
        injection hUpd with hLex'
        subst hLex'
        cases hKY : (k == y) with
        | true =>
          have hEqKY : k = y := LawfulBEq.eq_of_beq hKY
          subst hEqKY
          have hNeKX : k ≠ x := fun h => by
            rw [h, beq_self_nat] at hKX
            cases hKX
          simp [lookupAssoc, beq_self_nat, beq_false_of_ne hNeKX]
        | false =>
          simp only [lookupAssoc, hKY]
          exact ih hRec

/-- Simulation invariant relating lexical environment `lex` and `Cell_<T>` heap `(cenv, h)`. -/
structure EnvHeapSim (dom : List VarId) (lex : LexEnv T) (cenv : CellEnv) (h : CellHeap T) : Prop where
  val_agree : ∀ x, x ∈ dom →
    ∃ cid v, lookupAssoc x cenv = some cid ∧
             cid < h.nextId ∧
             lookupAssoc x lex = some v ∧
             h.read cid = some v
  no_alias  : ∀ x y cx cy, x ∈ dom → y ∈ dom → x ≠ y →
    lookupAssoc x cenv = some cx → lookupAssoc y cenv = some cy → cx ≠ cy

theorem empty_envHeapSim {T : Type} : EnvHeapSim ([] : List VarId) ([] : LexEnv T) [] CellHeap.empty where
  val_agree := fun _ hMem => nomatch hMem
  no_alias  := fun _ _ _ _ hMem => nomatch hMem

/-- **Theorem 1A (`allocFreshCell_sim`):** Boxing a fresh local or mutated closure parameter `p`
    (`cpcell_<p>` in `lower.rs:816-835`) into `Cell_<T>` preserves all existing cells `< h.nextId`
    and extends `EnvHeapSim` to `p :: dom`. -/
theorem allocFreshCell_sim {dom : List VarId} {lex : LexEnv T} {cenv : CellEnv} {h : CellHeap T}
    (p : VarId) (initVal : T)
    (hFresh : p ∉ dom)
    (hSim : EnvHeapSim dom lex cenv h) :
    let (h', cid) := h.alloc initVal
    EnvHeapSim (p :: dom) ((p, initVal) :: lex) ((p, cid) :: cenv) h' ∧
    (∀ k, k < h.nextId → h'.read k = h.read k) := by
  dsimp only [CellHeap.alloc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    cases hx with
    | head =>
      refine ⟨h.nextId, initVal, ?_, Nat.lt_succ_self h.nextId, ?_, ?_⟩
      · simp [lookupAssoc, beq_self_nat]
      · simp [lookupAssoc, beq_self_nat]
      · simp [CellHeap.read, beq_self_nat]
    | tail _ hInDom =>
      have hNePX : p ≠ x := fun hEq => hFresh (hEq ▸ hInDom)
      obtain ⟨cid, v, hC, hLt, hL, hR⟩ := hSim.val_agree x hInDom
      refine ⟨cid, v, ?_, Nat.lt_trans hLt (Nat.lt_succ_self _), ?_, ?_⟩
      · simp [lookupAssoc, beq_false_of_ne hNePX, hC]
      · simp [lookupAssoc, beq_false_of_ne hNePX, hL]
      · simp only [CellHeap.read] at hR ⊢
        simp [beq_false_of_ne (Nat.ne_of_lt hLt), hR]
  · intro x y cx cy hx hy hNeXY hCX hCY
    cases hx with
    | head =>
      cases hy with
      | head => exact False.elim (hNeXY rfl)
      | tail _ hyDom =>
        simp only [lookupAssoc, beq_self_nat, ↓reduceIte] at hCX
        injection hCX with hCXEq
        simp only [lookupAssoc, beq_false_of_ne hNeXY, ↓reduceIte] at hCY
        obtain ⟨cidY, _, hCY0, hLtY, _, _⟩ := hSim.val_agree y hyDom
        rw [hCY0] at hCY
        injection hCY with hCYEq
        rw [← hCXEq, ← hCYEq]
        exact Nat.ne_of_gt hLtY
    | tail _ hxDom =>
      have hNePX : p ≠ x := fun hEq => hFresh (hEq ▸ hxDom)
      simp only [lookupAssoc, beq_false_of_ne hNePX, ↓reduceIte] at hCX
      cases hy with
      | head =>
        simp only [lookupAssoc, beq_self_nat, ↓reduceIte] at hCY
        injection hCY with hCYEq
        obtain ⟨cidX, _, hCX0, hLtX, _, _⟩ := hSim.val_agree x hxDom
        rw [hCX0] at hCX
        injection hCX with hCXEq
        rw [← hCXEq, ← hCYEq]
        exact Nat.ne_of_lt hLtX
      | tail _ hyDom =>
        have hNePY : p ≠ y := fun hEq => hFresh (hEq ▸ hyDom)
        simp only [lookupAssoc, beq_false_of_ne hNePY, ↓reduceIte] at hCY
        exact hSim.no_alias x y cx cy hxDom hyDom hNeXY hCX hCY
  · intro k hk
    simp [CellHeap.read, beq_false_of_ne (Nat.ne_of_lt hk)]

/-- Projecting `cenv` onto `caps ⊆ dom` preserves `EnvHeapSim` on `caps`. -/
theorem projectCellEnv_sim {dom caps : List VarId} {lex : LexEnv T} {cenv : CellEnv} {h : CellHeap T}
    (hSub : ∀ x, x ∈ caps → x ∈ dom)
    (hSim : EnvHeapSim dom lex cenv h) :
    EnvHeapSim caps lex (projectCellEnv caps cenv) h := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [lookup_projectCellEnv x caps cenv hx]
    exact hSim.val_agree x (hSub x hx)
  · intro x y cx cy hx hy hNe hCX hCY
    rw [lookup_projectCellEnv x caps cenv hx] at hCX
    rw [lookup_projectCellEnv y caps cenv hy] at hCY
    exact hSim.no_alias x y cx cy (hSub x hx) (hSub y hy) hNe hCX hCY

inductive CloExpr where
  | lit  (n : Int)
  | var  (x : VarId)
  | add  (e1 e2 : CloExpr)
  | sub  (e1 e2 : CloExpr)
  deriving DecidableEq, Repr

inductive CloStmt where
  | skip
  | assign (x : VarId) (rhs : CloExpr)
  | seq    (s1 s2 : CloStmt)
  | ifPos  (cond : CloExpr) (thenS elseS : CloStmt)
  deriving DecidableEq, Repr

def exprVarsIn (caps : List VarId) : CloExpr → Prop
  | .lit _ => True
  | .var x => x ∈ caps
  | .add e1 e2 => exprVarsIn caps e1 ∧ exprVarsIn caps e2
  | .sub e1 e2 => exprVarsIn caps e1 ∧ exprVarsIn caps e2

def stmtVarsIn (caps : List VarId) : CloStmt → Prop
  | .skip => True
  | .assign x rhs => x ∈ caps ∧ exprVarsIn caps rhs
  | .seq s1 s2 => stmtVarsIn caps s1 ∧ stmtVarsIn caps s2
  | .ifPos c t e => exprVarsIn caps c ∧ stmtVarsIn caps t ∧ stmtVarsIn caps e

def evalLexExpr (lex : LexEnv Int) : CloExpr → Option Int
  | .lit n => some n
  | .var x => lookupAssoc x lex
  | .add e1 e2 =>
    match evalLexExpr lex e1, evalLexExpr lex e2 with
    | some v1, some v2 => some (v1 + v2)
    | _, _ => none
  | .sub e1 e2 =>
    match evalLexExpr lex e1, evalLexExpr lex e2 with
    | some v1, some v2 => some (v1 - v2)
    | _, _ => none

def evalCellExpr (capEnv : CellEnv) (h : CellHeap Int) : CloExpr → Option Int
  | .lit n => some n
  | .var x =>
    match lookupAssoc x capEnv with
    | some cid => h.read cid
    | none => none
  | .add e1 e2 =>
    match evalCellExpr capEnv h e1, evalCellExpr capEnv h e2 with
    | some v1, some v2 => some (v1 + v2)
    | _, _ => none
  | .sub e1 e2 =>
    match evalCellExpr capEnv h e1, evalCellExpr capEnv h e2 with
    | some v1, some v2 => some (v1 - v2)
    | _, _ => none

def evalLexStmt (lex : LexEnv Int) : CloStmt → Option (LexEnv Int)
  | .skip => some lex
  | .assign x rhs =>
    match evalLexExpr lex rhs with
    | some v => updateLex x v lex
    | none => none
  | .seq s1 s2 =>
    match evalLexStmt lex s1 with
    | some lex1 => evalLexStmt lex1 s2
    | none => none
  | .ifPos c t e =>
    match evalLexExpr lex c with
    | some cv => if 0 < cv then evalLexStmt lex t else evalLexStmt lex e
    | none => none

def evalCellStmt (capEnv : CellEnv) (h : CellHeap Int) : CloStmt → Option (CellHeap Int)
  | .skip => some h
  | .assign x rhs =>
    match evalCellExpr capEnv h rhs, lookupAssoc x capEnv with
    | some v, some cid => h.write cid v
    | _, _ => none
  | .seq s1 s2 =>
    match evalCellStmt capEnv h s1 with
    | some h1 => evalCellStmt capEnv h1 s2
    | none => none
  | .ifPos c t e =>
    match evalCellExpr capEnv h c with
    | some cv => if 0 < cv then evalCellStmt capEnv h t else evalCellStmt capEnv h e
    | none => none

/-- **Theorem 1B-Expr (`closureConvert_expr_sim`):** Evaluating any `CloExpr` against a projected
    `Env_Clo` record and `Cell_<Int>` heap matches lexical evaluation and succeeds totally. -/
theorem closureConvert_expr_sim
    {dom caps : List VarId} {lex : LexEnv Int} {cenv : CellEnv} {h : CellHeap Int}
    (e : CloExpr)
    (hSub : ∀ x, x ∈ caps → x ∈ dom)
    (hClosed : exprVarsIn caps e)
    (hSim : EnvHeapSim dom lex cenv h) :
    ∃ v, evalLexExpr lex e = some v ∧
         evalCellExpr (projectCellEnv caps cenv) h e = some v := by
  induction e with
  | lit n => exact ⟨n, rfl, rfl⟩
  | var x =>
    obtain ⟨cid, v, hC, _, hL, hR⟩ := hSim.val_agree x (hSub x hClosed)
    refine ⟨v, ?_, ?_⟩
    · simp [evalLexExpr, hL]
    · simp [evalCellExpr, lookup_projectCellEnv x caps cenv hClosed, hC, hR]
  | add e1 e2 ih1 ih2 =>
    obtain ⟨v1, hL1, hC1⟩ := ih1 hClosed.1
    obtain ⟨v2, hL2, hC2⟩ := ih2 hClosed.2
    exact ⟨v1 + v2, by simp [evalLexExpr, hL1, hL2], by simp [evalCellExpr, hC1, hC2]⟩
  | sub e1 e2 ih1 ih2 =>
    obtain ⟨v1, hL1, hC1⟩ := ih1 hClosed.1
    obtain ⟨v2, hL2, hC2⟩ := ih2 hClosed.2
    exact ⟨v1 - v2, by simp [evalLexExpr, hL1, hL2], by simp [evalCellExpr, hC1, hC2]⟩

/-- **Theorem 1B-Stmt (`closureConvert_stmt_sim`):** Executing any mutating `CloStmt` through a
    closure's projected capture record `projectCellEnv caps cenv` preserves `EnvHeapSim` across
    the ENTIRE enclosing domain `dom` while leaving every cell outside `cenv(caps)` untouched. -/
theorem closureConvert_stmt_sim
    {dom caps : List VarId} {lex : LexEnv Int} {cenv : CellEnv} {h : CellHeap Int}
    (s : CloStmt)
    (hSub : ∀ x, x ∈ caps → x ∈ dom)
    (hClosed : stmtVarsIn caps s)
    (hSim : EnvHeapSim dom lex cenv h) :
    ∃ lex' h',
      evalLexStmt lex s = some lex' ∧
      evalCellStmt (projectCellEnv caps cenv) h s = some h' ∧
      h'.nextId = h.nextId ∧
      EnvHeapSim dom lex' cenv h' ∧
      (∀ k, (∀ x, x ∈ caps → lookupAssoc x cenv ≠ some k) → h'.read k = h.read k) := by
  induction s generalizing lex h with
  | skip =>
    exact ⟨lex, h, rfl, rfl, rfl, hSim, fun _ _ => rfl⟩
  | assign x rhs =>
    obtain ⟨hxCap, hRhsCap⟩ := hClosed
    obtain ⟨v, hLexRhs, hCellRhs⟩ := closureConvert_expr_sim rhs hSub hRhsCap hSim
    obtain ⟨cid, oldV, hCX, hLtCid, hLX, hRX⟩ := hSim.val_agree x (hSub x hxCap)
    obtain ⟨lex', hUpdLex⟩ := updateLex_exists_of_lookup_some v lex hLX
    have hProjX : lookupAssoc x (projectCellEnv caps cenv) = some cid := by
      rw [lookup_projectCellEnv x caps cenv hxCap, hCX]
    let h' : CellHeap Int :=
      { nextId := h.nextId
      , cells  := fun k => if k == cid then some v else h.cells k }
    have hCellsOld : h.cells cid = some oldV := hRX
    have hWrite : h.write cid v = some h' := by
      simp [CellHeap.write, hCellsOld, h']
    refine ⟨lex', h', ?_, ?_, rfl, ?_, ?_⟩
    · simp [evalLexStmt, hLexRhs, hUpdLex]
    · simp [evalCellStmt, hCellRhs, hProjX, hWrite]
    · refine ⟨?_, hSim.no_alias⟩
      intro y hyDom
      by_cases hYX : y = x
      · subst hYX
        refine ⟨cid, v, hCX, hLtCid, ?_, ?_⟩
        · simp [lookup_updateLex hUpdLex, beq_self_nat]
        · simp [h', CellHeap.read, beq_self_nat]
      · obtain ⟨cy, vy, hCY, hLtY, hLY, hRY⟩ := hSim.val_agree y hyDom
        have hNeCid : cy ≠ cid :=
          hSim.no_alias y x cy cid hyDom (hSub x hxCap) hYX hCY hCX
        refine ⟨cy, vy, hCY, hLtY, ?_, ?_⟩
        · simp [lookup_updateLex hUpdLex, beq_false_of_ne hYX, hLY]
        · simp only [CellHeap.read] at hRY ⊢
          simp [h', beq_false_of_ne hNeCid, hRY]
    · intro k hNotCap
      have hKNeCid : k ≠ cid := by
        intro hEq
        subst hEq
        exact hNotCap x hxCap hCX
      simp [h', CellHeap.read, beq_false_of_ne hKNeCid]
  | seq s1 s2 ih1 ih2 =>
    obtain ⟨lex1, h1, hL1, hC1, hNext1, hSim1, hFrame1⟩ := ih1 hClosed.1 hSim
    obtain ⟨lex2, h2, hL2, hC2, hNext2, hSim2, hFrame2⟩ := ih2 hClosed.2 hSim1
    refine ⟨lex2, h2, ?_, ?_, hNext2.trans hNext1, hSim2, ?_⟩
    · simp [evalLexStmt, hL1, hL2]
    · simp [evalCellStmt, hC1, hC2]
    · intro k hNotCap
      rw [hFrame2 k hNotCap, hFrame1 k hNotCap]
  | ifPos c t e iht ihe =>
    obtain ⟨hcCap, htCap, heCap⟩ := hClosed
    obtain ⟨cv, hLC, hCC⟩ := closureConvert_expr_sim c hSub hcCap hSim
    by_cases hPos : 0 < cv
    · obtain ⟨lex', h', hLT, hCT, hNext, hSim', hFrame⟩ := iht htCap hSim
      exact ⟨lex', h', by simp [evalLexStmt, hLC, hPos, hLT],
             by simp [evalCellStmt, hCC, hPos, hCT], hNext, hSim', hFrame⟩
    · obtain ⟨lex', h', hLE, hCE, hNext, hSim', hFrame⟩ := ihe heCap hSim
      exact ⟨lex', h', by simp [evalLexStmt, hLC, hPos, hLE],
             by simp [evalCellStmt, hCC, hPos, hCE], hNext, hSim', hFrame⟩

def runLexClosureCall (lex : LexEnv Int) (body : CloStmt) (ret : CloExpr) : Option (Int × LexEnv Int) :=
  match evalLexStmt lex body with
  | some lex' =>
    match evalLexExpr lex' ret with
    | some v => some (v, lex')
    | none => none
  | none => none

def runCellClosureCall (capEnv : CellEnv) (h : CellHeap Int) (body : CloStmt) (ret : CloExpr) :
    Option (Int × CellHeap Int) :=
  match evalCellStmt capEnv h body with
  | some h' =>
    match evalCellExpr capEnv h' ret with
    | some v => some (v, h')
    | none => none
  | none => none

/-- **Theorem 1C (`nested_closure_mutated_param_sim`):**
    Models an outer closure `(p: number) => { return () => { innerBody; return innerRet; }; }`
    where `p` is boxed into `cpcell_<p>` (`lower.rs:816-835`) alongside enclosing upvalues
    `outerDom`, and the returned nested closure is invoked TWICE sequentially. -/
theorem nested_closure_mutated_param_sim
    {outerDom outerCaps innerCaps : List VarId}
    {lex0 : LexEnv Int} {cenv0 : CellEnv} {h0 : CellHeap Int}
    (p : VarId) (paramVal : Int)
    (innerBody : CloStmt) (innerRet : CloExpr)
    (hSubOuter : ∀ x, x ∈ outerCaps → x ∈ outerDom)
    (hFreshP   : p ∉ outerCaps)
    (hSubInner : ∀ x, x ∈ innerCaps → x ∈ p :: outerCaps)
    (hBodyVars : stmtVarsIn innerCaps innerBody)
    (hRetVars  : exprVarsIn innerCaps innerRet)
    (hSim0     : EnvHeapSim outerDom lex0 cenv0 h0) :
    let outerCapEnv := projectCellEnv outerCaps cenv0
    let (h1, cidP)  := h0.alloc paramVal
    let envWithP    := (p, cidP) :: outerCapEnv
    let innerCapEnv := projectCellEnv innerCaps envWithP
    let lexWithP    := (p, paramVal) :: lex0
    ∃ v1 v2 lex1 lex2 h2 h3,
      runLexClosureCall lexWithP innerBody innerRet = some (v1, lex1) ∧
      runLexClosureCall lex1 innerBody innerRet = some (v2, lex2) ∧
      runCellClosureCall innerCapEnv h1 innerBody innerRet = some (v1, h2) ∧
      runCellClosureCall innerCapEnv h2 innerBody innerRet = some (v2, h3) ∧
      EnvHeapSim (p :: outerCaps) lex2 envWithP h3 := by
  have hSimOuter : EnvHeapSim outerCaps lex0 (projectCellEnv outerCaps cenv0) h0 :=
    projectCellEnv_sim hSubOuter hSim0
  have hBoxP := (allocFreshCell_sim p paramVal hFreshP hSimOuter).1
  obtain ⟨lex1, h2, hLS1, hCS1, _, hSim1, _⟩ :=
    closureConvert_stmt_sim innerBody hSubInner hBodyVars hBoxP
  obtain ⟨v1, hLR1, hCR1⟩ :=
    closureConvert_expr_sim innerRet hSubInner hRetVars hSim1
  obtain ⟨lex2, h3, hLS2, hCS2, _, hSim2, _⟩ :=
    closureConvert_stmt_sim innerBody hSubInner hBodyVars hSim1
  obtain ⟨v2, hLR2, hCR2⟩ :=
    closureConvert_expr_sim innerRet hSubInner hRetVars hSim2
  exact ⟨v1, v2, lex1, lex2, h2, h3,
         by simp only [runLexClosureCall, hLS1, hLR1],
         by simp only [runLexClosureCall, hLS2, hLR2],
         by simp only [runCellClosureCall, hCS1, hCR1],
         by simp only [runCellClosureCall, hCS2, hCR2],
         hSim2⟩

/-- **Theorem 1D (`distinct_closure_instances_isolated`):**
    Two closure instances `instA` (cells `< boundary`) and `instB` (cells `≥ boundary`) are
    isolated: mutating `instA` via ANY `CloStmt` leaves `instB`'s heap cells and evaluation unchanged. -/
theorem distinct_closure_instances_isolated
    {domA capsA domB capsB : List VarId}
    {lexA lexB : LexEnv Int} {cenvA cenvB : CellEnv} {h : CellHeap Int}
    (boundary : CellId)
    (sA : CloStmt) (eB : CloExpr)
    (hSubA    : ∀ x, x ∈ capsA → x ∈ domA)
    (hSubB    : ∀ x, x ∈ capsB → x ∈ domB)
    (hBelowA  : ∀ x cid, x ∈ domA → lookupAssoc x cenvA = some cid → cid < boundary)
    (hAboveB  : ∀ x cid, x ∈ domB → lookupAssoc x cenvB = some cid → boundary ≤ cid)
    (hClosedA : stmtVarsIn capsA sA)
    (hClosedB : exprVarsIn capsB eB)
    (hSimA    : EnvHeapSim domA lexA cenvA h)
    (hSimB    : EnvHeapSim domB lexB cenvB h) :
    ∃ lexA' h',
      evalLexStmt lexA sA = some lexA' ∧
      evalCellStmt (projectCellEnv capsA cenvA) h sA = some h' ∧
      EnvHeapSim domA lexA' cenvA h' ∧
      EnvHeapSim domB lexB cenvB h' ∧
      evalCellExpr (projectCellEnv capsB cenvB) h' eB =
        evalCellExpr (projectCellEnv capsB cenvB) h eB := by
  obtain ⟨lexA', h', hLA, hCA, hNext, hSimA', hFrame⟩ :=
    closureConvert_stmt_sim sA hSubA hClosedA hSimA
  have hSimB' : EnvHeapSim domB lexB cenvB h' := by
    refine ⟨?_, hSimB.no_alias⟩
    intro y hyB
    obtain ⟨cidB, vB, hCB, hLtB, hLB, hRB⟩ := hSimB.val_agree y hyB
    have hGe : boundary ≤ cidB := hAboveB y cidB hyB hCB
    have hNotInA : ∀ x, x ∈ capsA → lookupAssoc x cenvA ≠ some cidB := by
      intro x hxCap hEq
      have hLt : cidB < boundary := hBelowA x cidB (hSubA x hxCap) hEq
      exact Nat.not_lt_of_ge hGe hLt
    refine ⟨cidB, vB, hCB, hNext ▸ hLtB, hLB, ?_⟩
    rw [hFrame cidB hNotInA, hRB]
  obtain ⟨vB0, hLB0, hCB0⟩ := closureConvert_expr_sim eB hSubB hClosedB hSimB
  obtain ⟨vB1, hLB1, hCB1⟩ := closureConvert_expr_sim eB hSubB hClosedB hSimB'
  have hSameV : vB1 = vB0 := by
    rw [hLB0] at hLB1
    injection hLB1 with hEq
    exact hEq.symm
  subst hSameV
  exact ⟨lexA', h', hLA, hCA, hSimA', hSimB', hCB1.trans hCB0.symm⟩

/-! ## Part 2: Pure Trap-Free Single-Return Function Inlining (`inline_small_functions`) -/

inductive MirTy where
  | numTy
  | boolTy
  | strTy
  | arrTy
  | unitTy
  deriving DecidableEq, Repr

inductive MirVal where
  | num  (n : Int)
  | bool (b : Bool)
  | str  (s : String)
  | arr  (elems : List Int)
  | unit
  deriving DecidableEq, Repr

def ValTyped : MirVal → MirTy → Prop
  | .num _,  .numTy  => True
  | .bool _, .boolTy => True
  | .str _,  .strTy  => True
  | .arr _,  .arrTy  => True
  | .unit,   .unitTy => True
  | _,       _       => False

inductive MirUnOp where
  | neg
  | notOp
  deriving DecidableEq, Repr

inductive MirBinOp where
  | addOp
  | subOp
  | mulOp
  | eqOp
  | ltOp
  | andOp
  | orOp
  deriving DecidableEq, Repr

inductive MirExpr where
  | numLit   (n : Int)
  | boolLit  (b : Bool)
  | strLit   (s : String)
  | unitLit
  | var      (x : VarId)
  | unary    (op : MirUnOp) (e : MirExpr)
  | binary   (op : MirBinOp) (lhs rhs : MirExpr)
  | ternary  (cond thenE elseE : MirExpr)
  | strLen   (s : MirExpr)
  | arrayLen (a : MirExpr)
  | arrayGet (a idx : MirExpr)
  | call     (callee : FnId) (args : List MirExpr)
  deriving Repr

inductive MirStmt where
  | skip
  | letBind (name : VarId) (init : MirExpr)
  | assign  (name : VarId) (val : MirExpr)
  | print   (expr : MirExpr)
  | exprS   (expr : MirExpr)
  | seq     (s1 s2 : MirStmt)
  | ifS     (cond : MirExpr) (thenS elseS : MirStmt)
  | ret     (expr : MirExpr)
  deriving Repr

/-- Exact mirror of `sources/src/opt/mod.rs:184-215` (`is_pure_and_trap_free`). -/
def isPureAndTrapFree : MirExpr → Bool
  | .numLit _ | .boolLit _ | .strLit _ | .unitLit | .var _ => true
  | .unary _ e => isPureAndTrapFree e
  | .binary _ l r => isPureAndTrapFree l && isPureAndTrapFree r
  | .ternary c t e => isPureAndTrapFree c && isPureAndTrapFree t && isPureAndTrapFree e
  | .strLen s => isPureAndTrapFree s
  | .arrayLen a => isPureAndTrapFree a
  | .arrayGet _ _ => false
  | .call _ _ => false

def allPureAndTrapFree : List MirExpr → Bool
  | [] => true
  | e :: rest => isPureAndTrapFree e && allPureAndTrapFree rest

/-- Exhaustive simultaneous substitution (`sources/src/opt/mod.rs:970-1064`, `subst_vars`). -/
abbrev Subst := List (VarId × MirExpr)

mutual
  def substVars (σ : Subst) : MirExpr → MirExpr
    | .numLit n => .numLit n
    | .boolLit b => .boolLit b
    | .strLit s => .strLit s
    | .unitLit => .unitLit
    | .var x =>
      match lookupAssoc x σ with
      | some repl => repl
      | none => .var x
    | .unary op e => .unary op (substVars σ e)
    | .binary op l r => .binary op (substVars σ l) (substVars σ r)
    | .ternary c t e => .ternary (substVars σ c) (substVars σ t) (substVars σ e)
    | .strLen s => .strLen (substVars σ s)
    | .arrayLen a => .arrayLen (substVars σ a)
    | .arrayGet a i => .arrayGet (substVars σ a) (substVars σ i)
    | .call fn args => .call fn (substVarsList σ args)

  def substVarsList (σ : Subst) : List MirExpr → List MirExpr
    | [] => []
    | e :: rest => substVars σ e :: substVarsList σ rest
end

abbrev TyEnv := List (VarId × MirTy)
abbrev ValEnv := List (VarId × MirVal)
abbrev Trace := List MirVal

structure FnDef where
  params   : List VarId
  paramTys : List MirTy
  retTy    : MirTy
  body     : MirStmt

abbrev FnTable := List (FnId × FnDef)

def lookupFn (fid : FnId) : FnTable → Option FnDef
  | [] => none
  | (k, f) :: rest => if k == fid then some f else lookupFn fid rest

mutual
  inductive WellTypedExpr (fns : FnTable) (Γ : TyEnv) : MirExpr → MirTy → Prop where
    | numLit   (n : Int) : WellTypedExpr fns Γ (.numLit n) .numTy
    | boolLit  (b : Bool) : WellTypedExpr fns Γ (.boolLit b) .boolTy
    | strLit   (s : String) : WellTypedExpr fns Γ (.strLit s) .strTy
    | unitLit  : WellTypedExpr fns Γ .unitLit .unitTy
    | var      (x : VarId) (τ : MirTy) (h : lookupAssoc x Γ = some τ) :
        WellTypedExpr fns Γ (.var x) τ
    | neg      (e : MirExpr) (h : WellTypedExpr fns Γ e .numTy) :
        WellTypedExpr fns Γ (.unary .neg e) .numTy
    | notOp    (e : MirExpr) (h : WellTypedExpr fns Γ e .boolTy) :
        WellTypedExpr fns Γ (.unary .notOp e) .boolTy
    | addOp    (l r : MirExpr) (hl : WellTypedExpr fns Γ l .numTy) (hr : WellTypedExpr fns Γ r .numTy) :
        WellTypedExpr fns Γ (.binary .addOp l r) .numTy
    | subOp    (l r : MirExpr) (hl : WellTypedExpr fns Γ l .numTy) (hr : WellTypedExpr fns Γ r .numTy) :
        WellTypedExpr fns Γ (.binary .subOp l r) .numTy
    | mulOp    (l r : MirExpr) (hl : WellTypedExpr fns Γ l .numTy) (hr : WellTypedExpr fns Γ r .numTy) :
        WellTypedExpr fns Γ (.binary .mulOp l r) .numTy
    | eqOp     (l r : MirExpr) (hl : WellTypedExpr fns Γ l .numTy) (hr : WellTypedExpr fns Γ r .numTy) :
        WellTypedExpr fns Γ (.binary .eqOp l r) .boolTy
    | ltOp     (l r : MirExpr) (hl : WellTypedExpr fns Γ l .numTy) (hr : WellTypedExpr fns Γ r .numTy) :
        WellTypedExpr fns Γ (.binary .ltOp l r) .boolTy
    | andOp    (l r : MirExpr) (hl : WellTypedExpr fns Γ l .boolTy) (hr : WellTypedExpr fns Γ r .boolTy) :
        WellTypedExpr fns Γ (.binary .andOp l r) .boolTy
    | orOp     (l r : MirExpr) (hl : WellTypedExpr fns Γ l .boolTy) (hr : WellTypedExpr fns Γ r .boolTy) :
        WellTypedExpr fns Γ (.binary .orOp l r) .boolTy
    | ternary  (c t e : MirExpr) (τ : MirTy)
        (hc : WellTypedExpr fns Γ c .boolTy)
        (ht : WellTypedExpr fns Γ t τ)
        (he : WellTypedExpr fns Γ e τ) :
        WellTypedExpr fns Γ (.ternary c t e) τ
    | strLen   (s : MirExpr) (hs : WellTypedExpr fns Γ s .strTy) :
        WellTypedExpr fns Γ (.strLen s) .numTy
    | arrayLen (a : MirExpr) (ha : WellTypedExpr fns Γ a .arrTy) :
        WellTypedExpr fns Γ (.arrayLen a) .numTy
    | arrayGet (a i : MirExpr)
        (ha : WellTypedExpr fns Γ a .arrTy)
        (hi : WellTypedExpr fns Γ i .numTy) :
        WellTypedExpr fns Γ (.arrayGet a i) .numTy
    | call     (fid : FnId) (args : List MirExpr) (fdef : FnDef)
        (hFn   : lookupFn fid fns = some fdef)
        (hArgs : WellTypedArgs fns Γ args fdef.paramTys) :
        WellTypedExpr fns Γ (.call fid args) fdef.retTy

  inductive WellTypedArgs (fns : FnTable) (Γ : TyEnv) : List MirExpr → List MirTy → Prop where
    | nil  : WellTypedArgs fns Γ [] []
    | cons {e : MirExpr} {es : List MirExpr} {τ : MirTy} {τs : List MirTy}
        (he  : WellTypedExpr fns Γ e τ)
        (hes : WellTypedArgs fns Γ es τs) :
        WellTypedArgs fns Γ (e :: es) (τ :: τs)
end

def EnvTyped (Γ : TyEnv) (ρ : ValEnv) : Prop :=
  ∀ x τ, lookupAssoc x Γ = some τ → ∃ v, lookupAssoc x ρ = some v ∧ ValTyped v τ

inductive EvalRes (α : Type) where
  | ok        (val : α) (trace : Trace)
  | trap      (trace : Trace)
  | typeErr
  | outOfFuel
  deriving DecidableEq, Repr

inductive StmtOutcome where
  | next (env : ValEnv)
  | retV (val : MirVal)
  deriving DecidableEq, Repr

def checkedArrGet (elems : List Int) (idx : Int) : Option Int :=
  if idx < 0 then none
  else elems[idx.toNat]?

abbrev CallHook := FnId → List MirVal → Trace → EvalRes MirVal

-- Structural expression evaluator parameterized by `callHook` (generates exact definitional equations).
mutual
  def evalExprWith (callHook : CallHook) (ρ : ValEnv) (tr : Trace) : MirExpr → EvalRes MirVal
    | .numLit n  => .ok (.num n) tr
    | .boolLit b => .ok (.bool b) tr
    | .strLit s  => .ok (.str s) tr
    | .unitLit   => .ok .unit tr
    | .var x     =>
      match lookupAssoc x ρ with
      | some v => .ok v tr
      | none   => .typeErr
    | .unary op e =>
      match evalExprWith callHook ρ tr e with
      | .ok v tr1 =>
        match op, v with
        | .neg,   .num n  => .ok (.num (-n)) tr1
        | .notOp, .bool b => .ok (.bool (!b)) tr1
        | _,      _       => .typeErr
      | err => err
    | .binary op l r =>
      match op with
      | .andOp =>
        match evalExprWith callHook ρ tr l with
        | .ok (.bool false) tr1 => .ok (.bool false) tr1
        | .ok (.bool true)  tr1 =>
          match evalExprWith callHook ρ tr1 r with
          | .ok (.bool b2) tr2 => .ok (.bool b2) tr2
          | .ok _ _            => .typeErr
          | err                => err
        | .ok _ _ => .typeErr
        | err     => err
      | .orOp =>
        match evalExprWith callHook ρ tr l with
        | .ok (.bool true)  tr1 => .ok (.bool true) tr1
        | .ok (.bool false) tr1 =>
          match evalExprWith callHook ρ tr1 r with
          | .ok (.bool b2) tr2 => .ok (.bool b2) tr2
          | .ok _ _            => .typeErr
          | err                => err
        | .ok _ _ => .typeErr
        | err     => err
      | .addOp =>
        match evalExprWith callHook ρ tr l with
        | .ok vl tr1 =>
          match evalExprWith callHook ρ tr1 r with
          | .ok vr tr2 =>
            match vl, vr with
            | .num a, .num b => .ok (.num (a + b)) tr2
            | _,      _      => .typeErr
          | err => err
        | err => err
      | .subOp =>
        match evalExprWith callHook ρ tr l with
        | .ok vl tr1 =>
          match evalExprWith callHook ρ tr1 r with
          | .ok vr tr2 =>
            match vl, vr with
            | .num a, .num b => .ok (.num (a - b)) tr2
            | _,      _      => .typeErr
          | err => err
        | err => err
      | .mulOp =>
        match evalExprWith callHook ρ tr l with
        | .ok vl tr1 =>
          match evalExprWith callHook ρ tr1 r with
          | .ok vr tr2 =>
            match vl, vr with
            | .num a, .num b => .ok (.num (a * b)) tr2
            | _,      _      => .typeErr
          | err => err
        | err => err
      | .eqOp =>
        match evalExprWith callHook ρ tr l with
        | .ok vl tr1 =>
          match evalExprWith callHook ρ tr1 r with
          | .ok vr tr2 =>
            match vl, vr with
            | .num a, .num b => .ok (.bool (a == b)) tr2
            | _,      _      => .typeErr
          | err => err
        | err => err
      | .ltOp =>
        match evalExprWith callHook ρ tr l with
        | .ok vl tr1 =>
          match evalExprWith callHook ρ tr1 r with
          | .ok vr tr2 =>
            match vl, vr with
            | .num a, .num b => .ok (.bool (decide (a < b))) tr2
            | _,      _      => .typeErr
          | err => err
        | err => err
    | .ternary c t e =>
      match evalExprWith callHook ρ tr c with
      | .ok (.bool true)  tr1 => evalExprWith callHook ρ tr1 t
      | .ok (.bool false) tr1 => evalExprWith callHook ρ tr1 e
      | .ok _ _               => .typeErr
      | err                   => err
    | .strLen s =>
      match evalExprWith callHook ρ tr s with
      | .ok (.str sv) tr1 => .ok (.num (Int.ofNat sv.length)) tr1
      | .ok _ _           => .typeErr
      | err               => err
    | .arrayLen a =>
      match evalExprWith callHook ρ tr a with
      | .ok (.arr elems) tr1 => .ok (.num (Int.ofNat elems.length)) tr1
      | .ok _ _              => .typeErr
      | err                  => err
    | .arrayGet a i =>
      match evalExprWith callHook ρ tr a with
      | .ok (.arr elems) tr1 =>
        match evalExprWith callHook ρ tr1 i with
        | .ok (.num idx) tr2 =>
          match checkedArrGet elems idx with
          | some elem => .ok (.num elem) tr2
          | none      => .trap tr2
        | .ok _ _ => .typeErr
        | err     => err
      | .ok _ _ => .typeErr
      | err     => err
    | .call fid args =>
      match evalArgsWith callHook ρ tr args with
      | .ok argVals tr1 => callHook fid argVals tr1
      | .trap tr1       => .trap tr1
      | .typeErr        => .typeErr
      | .outOfFuel      => .outOfFuel

  def evalArgsWith (callHook : CallHook) (ρ : ValEnv) (tr : Trace) : List MirExpr → EvalRes (List MirVal)
    | [] => .ok [] tr
    | e :: rest =>
      match evalExprWith callHook ρ tr e with
      | .ok v tr1 =>
        match evalArgsWith callHook ρ tr1 rest with
        | .ok vs tr2 => .ok (v :: vs) tr2
        | err        => err
      | .trap tr1  => .trap tr1
      | .typeErr   => .typeErr
      | .outOfFuel => .outOfFuel
end

def evalStmtWith (callHook : CallHook) (ρ : ValEnv) (tr : Trace) : MirStmt → EvalRes StmtOutcome
  | .skip => .ok (.next ρ) tr
  | .letBind x init =>
    match evalExprWith callHook ρ tr init with
    | .ok v tr1  => .ok (.next ((x, v) :: ρ)) tr1
    | .trap tr1  => .trap tr1
    | .typeErr   => .typeErr
    | .outOfFuel => .outOfFuel
  | .assign x rhs =>
    match evalExprWith callHook ρ tr rhs with
    | .ok v tr1 =>
      match updateLex x v ρ with
      | some ρ' => .ok (.next ρ') tr1
      | none    => .typeErr
    | .trap tr1  => .trap tr1
    | .typeErr   => .typeErr
    | .outOfFuel => .outOfFuel
  | .print e =>
    match evalExprWith callHook ρ tr e with
    | .ok v tr1  => .ok (.next ρ) (tr1 ++ [v])
    | .trap tr1  => .trap tr1
    | .typeErr   => .typeErr
    | .outOfFuel => .outOfFuel
  | .exprS e =>
    match evalExprWith callHook ρ tr e with
    | .ok _ tr1  => .ok (.next ρ) tr1
    | .trap tr1  => .trap tr1
    | .typeErr   => .typeErr
    | .outOfFuel => .outOfFuel
  | .seq s1 s2 =>
    match evalStmtWith callHook ρ tr s1 with
    | .ok (.next ρ1) tr1 => evalStmtWith callHook ρ1 tr1 s2
    | .ok (.retV rv) tr1 => .ok (.retV rv) tr1
    | err                => err
  | .ifS c t e =>
    match evalExprWith callHook ρ tr c with
    | .ok (.bool true)  tr1 => evalStmtWith callHook ρ tr1 t
    | .ok (.bool false) tr1 => evalStmtWith callHook ρ tr1 e
    | .ok _ _               => .typeErr
    | .trap tr1             => .trap tr1
    | .typeErr              => .typeErr
    | .outOfFuel            => .outOfFuel
  | .ret e =>
    match evalExprWith callHook ρ tr e with
    | .ok v tr1  => .ok (.retV v) tr1
    | .trap tr1  => .trap tr1
    | .typeErr   => .typeErr
    | .outOfFuel => .outOfFuel

/-- Structural call-depth fuel stepper. -/
def evalCallFuel (fns : FnTable) : Nat → CallHook
  | 0, _, _, _ => .outOfFuel
  | fuel' + 1, fid, argVals, tr1 =>
    match lookupFn fid fns with
    | none => .typeErr
    | some fdef =>
      if fdef.params.length == argVals.length then
        match evalStmtWith (evalCallFuel fns fuel') (List.zip fdef.params argVals) tr1 fdef.body with
        | .ok (.retV rv) tr2 => .ok rv tr2
        | .ok (.next _)  _   => .typeErr
        | .trap tr2          => .trap tr2
        | .typeErr           => .typeErr
        | .outOfFuel         => .outOfFuel
      else .typeErr

abbrev evalExpr (fns : FnTable) (fuel : Nat) := evalExprWith (evalCallFuel fns fuel)
abbrev evalArgs (fns : FnTable) (fuel : Nat) := evalArgsWith (evalCallFuel fns fuel)
abbrev evalStmt (fns : FnTable) (fuel : Nat) := evalStmtWith (evalCallFuel fns fuel)

/-- **Lemma 2A (`pure_eval_hook_indep`):** Pure trap-free expressions never invoke `callHook`,
    so evaluation is invariant across ALL `FnTable`s and ALL `fuel : Nat`. -/
theorem pure_eval_hook_indep (h1 h2 : CallHook) (ρ : ValEnv) :
    ∀ (e : MirExpr) (tr : Trace), isPureAndTrapFree e = true →
      evalExprWith h1 ρ tr e = evalExprWith h2 ρ tr e
  | .numLit _,  _, _ => rfl
  | .boolLit _, _, _ => rfl
  | .strLit _,  _, _ => rfl
  | .unitLit,   _, _ => rfl
  | .var _,     _, _ => rfl
  | .unary op inner, tr, hP => by
    simp only [isPureAndTrapFree] at hP
    simp only [evalExprWith, pure_eval_hook_indep h1 h2 ρ inner tr hP]
  | .binary op l r, tr, hP => by
    simp only [isPureAndTrapFree, Bool.and_eq_true] at hP
    have ihL := pure_eval_hook_indep h1 h2 ρ l tr hP.1
    cases op with
    | andOp =>
      simp only [evalExprWith, ihL]
      cases evalExprWith h2 ρ tr l with
      | ok vl tr1 =>
        cases vl with
        | bool bl =>
          cases bl with
          | false => rfl
          | true => dsimp only; rw [pure_eval_hook_indep h1 h2 ρ r tr1 hP.2]
        | _ => rfl
      | trap _ | typeErr | outOfFuel => rfl
    | orOp =>
      simp only [evalExprWith, ihL]
      cases evalExprWith h2 ρ tr l with
      | ok vl tr1 =>
        cases vl with
        | bool bl =>
          cases bl with
          | true => rfl
          | false => dsimp only; rw [pure_eval_hook_indep h1 h2 ρ r tr1 hP.2]
        | _ => rfl
      | trap _ | typeErr | outOfFuel => rfl
    | addOp | subOp | mulOp | eqOp | ltOp =>
      simp only [evalExprWith, ihL]
      cases evalExprWith h2 ρ tr l with
      | ok vl tr1 =>
        dsimp only; rw [pure_eval_hook_indep h1 h2 ρ r tr1 hP.2]
      | trap _ | typeErr | outOfFuel => rfl
  | .ternary c t e, tr, hP => by
    simp only [isPureAndTrapFree, Bool.and_eq_true] at hP
    simp only [evalExprWith, pure_eval_hook_indep h1 h2 ρ c tr hP.1.1]
    cases evalExprWith h2 ρ tr c with
    | ok vc tr1 =>
      cases vc with
      | bool bc =>
        cases bc with
        | true  => exact pure_eval_hook_indep h1 h2 ρ t tr1 hP.1.2
        | false => exact pure_eval_hook_indep h1 h2 ρ e tr1 hP.2
      | _ => rfl
    | trap _ | typeErr | outOfFuel => rfl
  | .strLen s, tr, hP => by
    simp only [isPureAndTrapFree] at hP
    simp only [evalExprWith, pure_eval_hook_indep h1 h2 ρ s tr hP]
  | .arrayLen a, tr, hP => by
    simp only [isPureAndTrapFree] at hP
    simp only [evalExprWith, pure_eval_hook_indep h1 h2 ρ a tr hP]
  | .arrayGet _ _, _, hP => by simp [isPureAndTrapFree] at hP
  | .call _ _, _, hP => by simp [isPureAndTrapFree] at hP

/-- **Lemma 2A-bis (`pure_eval_props`):** Any `isPureAndTrapFree` expression never `.trap`s,
    preserves `Trace` (`t1 = t0`), and produces the exact same value on any starting trace `tAny`. -/
theorem pure_eval_props (hook : CallHook) (ρ : ValEnv) :
    ∀ (e : MirExpr), isPureAndTrapFree e = true →
      (∀ t0 tt, evalExprWith hook ρ t0 e ≠ .trap tt) ∧
      (∀ t0 t1 v, evalExprWith hook ρ t0 e = .ok v t1 →
        t1 = t0 ∧ ∀ tAny, evalExprWith hook ρ tAny e = .ok v tAny)
  | .numLit _, _ => by
    refine ⟨?_, ?_⟩
    · intro _ _ h; cases h
    · intro _ _ _ hOk; injection hOk with hv ht; subst hv; exact ⟨ht.symm, fun _ => rfl⟩
  | .boolLit _, _ => by
    refine ⟨?_, ?_⟩
    · intro _ _ h; cases h
    · intro _ _ _ hOk; injection hOk with hv ht; subst hv; exact ⟨ht.symm, fun _ => rfl⟩
  | .strLit _, _ => by
    refine ⟨?_, ?_⟩
    · intro _ _ h; cases h
    · intro _ _ _ hOk; injection hOk with hv ht; subst hv; exact ⟨ht.symm, fun _ => rfl⟩
  | .unitLit, _ => by
    refine ⟨?_, ?_⟩
    · intro _ _ h; cases h
    · intro _ _ _ hOk; injection hOk with hv ht; subst hv; exact ⟨ht.symm, fun _ => rfl⟩
  | .var z, _ => by
    refine ⟨?_, ?_⟩
    · intro t0 tt hT; simp only [evalExprWith] at hT
      cases hLZ : lookupAssoc z ρ <;> simp only [hLZ] at hT <;> cases hT
    · intro t0 t1 v hOk; simp only [evalExprWith] at hOk ⊢
      cases hLZ : lookupAssoc z ρ with
      | none => simp only [hLZ] at hOk; cases hOk
      | some vz =>
        simp only [hLZ] at hOk; injection hOk with hv ht; subst hv
        exact ⟨ht.symm, fun _ => rfl⟩
  | .unary op inner, hP => by
    simp only [isPureAndTrapFree] at hP
    obtain ⟨hNT, hOK⟩ := pure_eval_props hook ρ inner hP
    refine ⟨?_, ?_⟩
    · intro t0 tt hT; simp only [evalExprWith] at hT
      cases hEI : evalExprWith hook ρ t0 inner with
      | trap t2 => exact hNT t0 t2 hEI
      | typeErr | outOfFuel => simp only [hEI] at hT; cases hT
      | ok vi _ => simp only [hEI] at hT; cases op <;> cases vi <;> cases hT
    · intro t0 t1 v hOk; simp only [evalExprWith] at hOk ⊢
      cases hEI : evalExprWith hook ρ t0 inner with
      | trap _ | typeErr | outOfFuel => simp only [hEI] at hOk; cases hOk
      | ok vi ti =>
        simp only [hEI] at hOk
        obtain ⟨hti, hAnyI⟩ := hOK t0 ti vi hEI
        rw [hti] at hOk
        refine ⟨?_, fun tAny => ?_⟩
        · cases op <;> cases vi <;> cases hOk <;> rfl
        · simp only [hAnyI tAny]; cases op <;> cases vi <;> cases hOk <;> rfl
  | .binary op l r, hP => by
    simp only [isPureAndTrapFree, Bool.and_eq_true] at hP
    obtain ⟨hNTL, hOKL⟩ := pure_eval_props hook ρ l hP.1
    obtain ⟨hNTR, hOKR⟩ := pure_eval_props hook ρ r hP.2
    refine ⟨?_, ?_⟩
    · intro t0 tt hT
      cases op with
      | andOp =>
        simp only [evalExprWith] at hT
        cases hEL : evalExprWith hook ρ t0 l with
        | trap t2 => exact hNTL t0 t2 hEL
        | typeErr | outOfFuel => simp only [hEL] at hT; cases hT
        | ok vl tl =>
          simp only [hEL] at hT; cases vl <;> try (cases hT; done)
          rename_i bl
          cases bl with
          | false => cases hT
          | true =>
            cases hER : evalExprWith hook ρ tl r with
            | trap t3 => exact hNTR tl t3 hER
            | typeErr | outOfFuel => simp only [hER] at hT; cases hT
            | ok vr _ => simp only [hER] at hT; cases vr <;> cases hT
      | orOp =>
        simp only [evalExprWith] at hT
        cases hEL : evalExprWith hook ρ t0 l with
        | trap t2 => exact hNTL t0 t2 hEL
        | typeErr | outOfFuel => simp only [hEL] at hT; cases hT
        | ok vl tl =>
          simp only [hEL] at hT; cases vl <;> try (cases hT; done)
          rename_i bl
          cases bl with
          | true => cases hT
          | false =>
            cases hER : evalExprWith hook ρ tl r with
            | trap t3 => exact hNTR tl t3 hER
            | typeErr | outOfFuel => simp only [hER] at hT; cases hT
            | ok vr _ => simp only [hER] at hT; cases vr <;> cases hT
      | addOp | subOp | mulOp | eqOp | ltOp =>
        simp only [evalExprWith] at hT
        cases hEL : evalExprWith hook ρ t0 l with
        | trap t2 => exact hNTL t0 t2 hEL
        | typeErr | outOfFuel => simp only [hEL] at hT; cases hT
        | ok vl tl =>
          simp only [hEL] at hT
          cases hER : evalExprWith hook ρ tl r with
          | trap t3 => exact hNTR tl t3 hER
          | typeErr | outOfFuel => simp only [hER] at hT; cases hT
          | ok vr _ => simp only [hER] at hT; cases vl <;> cases vr <;> cases hT
    · intro t0 t1 v hOk
      cases op with
      | andOp =>
        simp only [evalExprWith] at hOk ⊢
        cases hEL : evalExprWith hook ρ t0 l with
        | trap _ | typeErr | outOfFuel => simp only [hEL] at hOk; cases hOk
        | ok vl tl =>
          simp only [hEL] at hOk
          obtain ⟨htl, hAnyL⟩ := hOKL t0 tl vl hEL
          rw [htl] at hOk
          cases vl <;> try (cases hOk; done)
          rename_i bl
          cases bl with
          | false =>
            injection hOk with hv ht; subst hv
            exact ⟨ht.symm, fun tAny => by simp only [hAnyL tAny]⟩
          | true =>
            cases hER : evalExprWith hook ρ t0 r with
            | trap _ | typeErr | outOfFuel => simp only [hER] at hOk; cases hOk
            | ok vr tr2 =>
              simp only [hER] at hOk
              obtain ⟨htr2, hAnyR⟩ := hOKR t0 tr2 vr hER
              rw [htr2] at hOk
              cases vr <;> try (cases hOk; done)
              injection hOk with hv ht; subst hv
              exact ⟨ht.symm, fun tAny => by simp only [hAnyL tAny, hAnyR tAny]⟩
      | orOp =>
        simp only [evalExprWith] at hOk ⊢
        cases hEL : evalExprWith hook ρ t0 l with
        | trap _ | typeErr | outOfFuel => simp only [hEL] at hOk; cases hOk
        | ok vl tl =>
          simp only [hEL] at hOk
          obtain ⟨htl, hAnyL⟩ := hOKL t0 tl vl hEL
          rw [htl] at hOk
          cases vl <;> try (cases hOk; done)
          rename_i bl
          cases bl with
          | true =>
            injection hOk with hv ht; subst hv
            exact ⟨ht.symm, fun tAny => by simp only [hAnyL tAny]⟩
          | false =>
            cases hER : evalExprWith hook ρ t0 r with
            | trap _ | typeErr | outOfFuel => simp only [hER] at hOk; cases hOk
            | ok vr tr2 =>
              simp only [hER] at hOk
              obtain ⟨htr2, hAnyR⟩ := hOKR t0 tr2 vr hER
              rw [htr2] at hOk
              cases vr <;> try (cases hOk; done)
              injection hOk with hv ht; subst hv
              exact ⟨ht.symm, fun tAny => by simp only [hAnyL tAny, hAnyR tAny]⟩
      | addOp | subOp | mulOp | eqOp | ltOp =>
        simp only [evalExprWith] at hOk ⊢
        cases hEL : evalExprWith hook ρ t0 l with
        | trap _ | typeErr | outOfFuel => simp only [hEL] at hOk; cases hOk
        | ok vl tl =>
          simp only [hEL] at hOk
          obtain ⟨htl, hAnyL⟩ := hOKL t0 tl vl hEL
          rw [htl] at hOk
          cases hER : evalExprWith hook ρ t0 r with
          | trap _ | typeErr | outOfFuel => simp only [hER] at hOk; cases hOk
          | ok vr tr2 =>
            simp only [hER] at hOk
            obtain ⟨htr2, hAnyR⟩ := hOKR t0 tr2 vr hER
            rw [htr2] at hOk
            refine ⟨?_, fun tAny => ?_⟩
            · cases vl <;> cases vr <;> cases hOk <;> rfl
            · simp only [hAnyL tAny, hAnyR tAny]; cases vl <;> cases vr <;> cases hOk <;> rfl
  | .ternary c t e, hP => by
    simp only [isPureAndTrapFree, Bool.and_eq_true] at hP
    obtain ⟨hNTC, hOKC⟩ := pure_eval_props hook ρ c hP.1.1
    obtain ⟨hNTT, hOKT⟩ := pure_eval_props hook ρ t hP.1.2
    obtain ⟨hNTE, hOKE⟩ := pure_eval_props hook ρ e hP.2
    refine ⟨?_, ?_⟩
    · intro t0 tt hT; simp only [evalExprWith] at hT
      cases hEC : evalExprWith hook ρ t0 c with
      | trap t2 => exact hNTC t0 t2 hEC
      | typeErr | outOfFuel => simp only [hEC] at hT; cases hT
      | ok vc tc =>
        simp only [hEC] at hT; cases vc <;> try (cases hT; done)
        rename_i bc
        cases bc with
        | true  => exact hNTT tc tt hT
        | false => exact hNTE tc tt hT
    · intro t0 t1 v hOk; simp only [evalExprWith] at hOk ⊢
      cases hEC : evalExprWith hook ρ t0 c with
      | trap _ | typeErr | outOfFuel => simp only [hEC] at hOk; cases hOk
      | ok vc tc =>
        simp only [hEC] at hOk
        obtain ⟨htc, hAnyC⟩ := hOKC t0 tc vc hEC
        rw [htc] at hOk
        cases vc <;> try (cases hOk; done)
        rename_i bc
        cases bc with
        | true =>
          obtain ⟨htt, hAnyT⟩ := hOKT t0 t1 v hOk
          exact ⟨htt, fun tAny => by simp only [hAnyC tAny, hAnyT tAny]⟩
        | false =>
          obtain ⟨hte, hAnyE⟩ := hOKE t0 t1 v hOk
          exact ⟨hte, fun tAny => by simp only [hAnyC tAny, hAnyE tAny]⟩
  | .strLen s, hP => by
    simp only [isPureAndTrapFree] at hP
    obtain ⟨hNTS, hOKS⟩ := pure_eval_props hook ρ s hP
    refine ⟨?_, ?_⟩
    · intro t0 tt hT; simp only [evalExprWith] at hT
      cases hES : evalExprWith hook ρ t0 s with
      | trap t2 => exact hNTS t0 t2 hES
      | typeErr | outOfFuel => simp only [hES] at hT; cases hT
      | ok vs _ => simp only [hES] at hT; cases vs <;> cases hT
    · intro t0 t1 v hOk; simp only [evalExprWith] at hOk ⊢
      cases hES : evalExprWith hook ρ t0 s with
      | trap _ | typeErr | outOfFuel => simp only [hES] at hOk; cases hOk
      | ok vs ts =>
        simp only [hES] at hOk
        obtain ⟨hts, hAnyS⟩ := hOKS t0 ts vs hES
        rw [hts] at hOk; cases vs <;> cases hOk
        exact ⟨rfl, fun tAny => by simp only [hAnyS tAny]⟩
  | .arrayLen a, hP => by
    simp only [isPureAndTrapFree] at hP
    obtain ⟨hNTA, hOKA⟩ := pure_eval_props hook ρ a hP
    refine ⟨?_, ?_⟩
    · intro t0 tt hT; simp only [evalExprWith] at hT
      cases hEA : evalExprWith hook ρ t0 a with
      | trap t2 => exact hNTA t0 t2 hEA
      | typeErr | outOfFuel => simp only [hEA] at hT; cases hT
      | ok va _ => simp only [hEA] at hT; cases va <;> cases hT
    · intro t0 t1 v hOk; simp only [evalExprWith] at hOk ⊢
      cases hEA : evalExprWith hook ρ t0 a with
      | trap _ | typeErr | outOfFuel => simp only [hEA] at hOk; cases hOk
      | ok va ta =>
        simp only [hEA] at hOk
        obtain ⟨hta, hAnyA⟩ := hOKA t0 ta va hEA
        rw [hta] at hOk; cases va <;> cases hOk
        exact ⟨rfl, fun tAny => by simp only [hAnyA tAny]⟩
  | .arrayGet _ _, hP => by simp [isPureAndTrapFree] at hP
  | .call _ _, hP => by simp [isPureAndTrapFree] at hP

/-- **Theorem 2B (`typed_pure_expr_total_and_trace_preserving`):**
    Every statically well-typed `isPureAndTrapFree` expression evaluates totally to `.ok v tr`
    (never trapping, never exhausting fuel, and never mutating `Trace`). -/
theorem typed_pure_expr_total_and_trace_preserving
    {fns : FnTable} {Γ : TyEnv} {ρ : ValEnv}
    (fuel : Nat) (tr : Trace) :
    ∀ {e : MirExpr} {τ : MirTy},
      WellTypedExpr fns Γ e τ →
      isPureAndTrapFree e = true →
      EnvTyped Γ ρ →
      ∃ v, evalExpr fns fuel ρ tr e = .ok v tr ∧ ValTyped v τ
  | _, _, .numLit n, _, _ => ⟨.num n, rfl, trivial⟩
  | _, _, .boolLit b, _, _ => ⟨.bool b, rfl, trivial⟩
  | _, _, .strLit s, _, _ => ⟨.str s, rfl, trivial⟩
  | _, _, .unitLit, _, _ => ⟨.unit, rfl, trivial⟩
  | _, _, .var x τ hLook, _, hEnv => by
    obtain ⟨v, hV, hVT⟩ := hEnv x τ hLook
    exact ⟨v, by simp only [evalExpr, evalExprWith, hV], hVT⟩
  | _, _, .neg inner hI, hPure, hEnv => by
    simp only [isPureAndTrapFree] at hPure
    obtain ⟨v, hEv, hVT⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hI hPure hEnv
    cases v with
    | num n => exact ⟨.num (-n), by simp only [evalExpr, evalExprWith] at hEv ⊢; simp only [hEv], trivial⟩
    | _ => cases hVT
  | _, _, .notOp inner hI, hPure, hEnv => by
    simp only [isPureAndTrapFree] at hPure
    obtain ⟨v, hEv, hVT⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hI hPure hEnv
    cases v with
    | bool b => exact ⟨.bool (!b), by simp only [evalExpr, evalExprWith] at hEv ⊢; simp only [hEv], trivial⟩
    | _ => cases hVT
  | _, _, .addOp l r hL hR, hPure, hEnv => by
    simp only [isPureAndTrapFree, Bool.and_eq_true] at hPure
    obtain ⟨vl, hEL, hVTL⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hL hPure.1 hEnv
    obtain ⟨vr, hER, hVTR⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hR hPure.2 hEnv
    cases vl with
    | num a =>
      cases vr with
      | num b => exact ⟨.num (a + b), by simp only [evalExpr, evalExprWith] at hEL hER ⊢; simp only [hEL, hER], trivial⟩
      | _ => cases hVTR
    | _ => cases hVTL
  | _, _, .subOp l r hL hR, hPure, hEnv => by
    simp only [isPureAndTrapFree, Bool.and_eq_true] at hPure
    obtain ⟨vl, hEL, hVTL⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hL hPure.1 hEnv
    obtain ⟨vr, hER, hVTR⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hR hPure.2 hEnv
    cases vl with
    | num a =>
      cases vr with
      | num b => exact ⟨.num (a - b), by simp only [evalExpr, evalExprWith] at hEL hER ⊢; simp only [hEL, hER], trivial⟩
      | _ => cases hVTR
    | _ => cases hVTL
  | _, _, .mulOp l r hL hR, hPure, hEnv => by
    simp only [isPureAndTrapFree, Bool.and_eq_true] at hPure
    obtain ⟨vl, hEL, hVTL⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hL hPure.1 hEnv
    obtain ⟨vr, hER, hVTR⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hR hPure.2 hEnv
    cases vl with
    | num a =>
      cases vr with
      | num b => exact ⟨.num (a * b), by simp only [evalExpr, evalExprWith] at hEL hER ⊢; simp only [hEL, hER], trivial⟩
      | _ => cases hVTR
    | _ => cases hVTL
  | _, _, .eqOp l r hL hR, hPure, hEnv => by
    simp only [isPureAndTrapFree, Bool.and_eq_true] at hPure
    obtain ⟨vl, hEL, hVTL⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hL hPure.1 hEnv
    obtain ⟨vr, hER, hVTR⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hR hPure.2 hEnv
    cases vl with
    | num a =>
      cases vr with
      | num b => exact ⟨.bool (a == b), by simp only [evalExpr, evalExprWith] at hEL hER ⊢; simp only [hEL, hER], trivial⟩
      | _ => cases hVTR
    | _ => cases hVTL
  | _, _, .ltOp l r hL hR, hPure, hEnv => by
    simp only [isPureAndTrapFree, Bool.and_eq_true] at hPure
    obtain ⟨vl, hEL, hVTL⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hL hPure.1 hEnv
    obtain ⟨vr, hER, hVTR⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hR hPure.2 hEnv
    cases vl with
    | num a =>
      cases vr with
      | num b => exact ⟨.bool (decide (a < b)), by simp only [evalExpr, evalExprWith] at hEL hER ⊢; simp only [hEL, hER], trivial⟩
      | _ => cases hVTR
    | _ => cases hVTL
  | _, _, .andOp l r hL hR, hPure, hEnv => by
    simp only [isPureAndTrapFree, Bool.and_eq_true] at hPure
    obtain ⟨vl, hEL, hVTL⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hL hPure.1 hEnv
    cases vl with
    | bool b1 =>
      cases b1 with
      | false => exact ⟨.bool false, by simp only [evalExpr, evalExprWith] at hEL ⊢; simp only [hEL], trivial⟩
      | true =>
        obtain ⟨vr, hER, hVTR⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hR hPure.2 hEnv
        cases vr with
        | bool b2 => exact ⟨.bool b2, by simp only [evalExpr, evalExprWith] at hEL hER ⊢; simp only [hEL, hER], trivial⟩
        | _ => cases hVTR
    | _ => cases hVTL
  | _, _, .orOp l r hL hR, hPure, hEnv => by
    simp only [isPureAndTrapFree, Bool.and_eq_true] at hPure
    obtain ⟨vl, hEL, hVTL⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hL hPure.1 hEnv
    cases vl with
    | bool b1 =>
      cases b1 with
      | true => exact ⟨.bool true, by simp only [evalExpr, evalExprWith] at hEL ⊢; simp only [hEL], trivial⟩
      | false =>
        obtain ⟨vr, hER, hVTR⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hR hPure.2 hEnv
        cases vr with
        | bool b2 => exact ⟨.bool b2, by simp only [evalExpr, evalExprWith] at hEL hER ⊢; simp only [hEL, hER], trivial⟩
        | _ => cases hVTR
    | _ => cases hVTL
  | _, _, .ternary c t e _ hC hT hE, hPure, hEnv => by
    simp only [isPureAndTrapFree, Bool.and_eq_true] at hPure
    obtain ⟨vc, hEC, hVTC⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hC hPure.1.1 hEnv
    cases vc with
    | bool bc =>
      cases bc with
      | true =>
        obtain ⟨vt, hET, hVTT⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hT hPure.1.2 hEnv
        exact ⟨vt, by simp only [evalExpr, evalExprWith] at hEC hET ⊢; simp only [hEC, hET], hVTT⟩
      | false =>
        obtain ⟨ve, hEE, hVTE⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hE hPure.2 hEnv
        exact ⟨ve, by simp only [evalExpr, evalExprWith] at hEC hEE ⊢; simp only [hEC, hEE], hVTE⟩
    | _ => cases hVTC
  | _, _, .strLen s hS, hPure, hEnv => by
    simp only [isPureAndTrapFree] at hPure
    obtain ⟨vs, hES, hVTS⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hS hPure hEnv
    cases vs with
    | str sv => exact ⟨.num (Int.ofNat sv.length), by simp only [evalExpr, evalExprWith] at hES ⊢; simp only [hES], trivial⟩
    | _ => cases hVTS
  | _, _, .arrayLen a hA, hPure, hEnv => by
    simp only [isPureAndTrapFree] at hPure
    obtain ⟨va, hEA, hVTA⟩ := typed_pure_expr_total_and_trace_preserving fuel tr hA hPure hEnv
    cases va with
    | arr elems => exact ⟨.num (Int.ofNat elems.length), by simp only [evalExpr, evalExprWith] at hEA ⊢; simp only [hEA], trivial⟩
    | _ => cases hVTA
  | _, _, .arrayGet _ _ _ _, hPure, _ => by simp [isPureAndTrapFree] at hPure
  | _, _, .call _ _ _ _ _, hPure, _ => by simp [isPureAndTrapFree] at hPure

def mirFreeVarsIn (params : List VarId) : MirExpr → Prop
  | .numLit _ | .boolLit _ | .strLit _ | .unitLit => True
  | .var x => x ∈ params
  | .unary _ e => mirFreeVarsIn params e
  | .binary _ l r => mirFreeVarsIn params l ∧ mirFreeVarsIn params r
  | .ternary c t e => mirFreeVarsIn params c ∧ mirFreeVarsIn params t ∧ mirFreeVarsIn params e
  | .strLen s => mirFreeVarsIn params s
  | .arrayLen a => mirFreeVarsIn params a
  | .arrayGet a i => mirFreeVarsIn params a ∧ mirFreeVarsIn params i
  | .call _ _ => False

theorem lookup_zip_evalArgsWith
    {hook : CallHook} {ρ : ValEnv} {tr : Trace}
    (x : VarId) :
    ∀ (params : List VarId) (args : List MirExpr) (vs : List MirVal),
      params.length = args.length →
      allPureAndTrapFree args = true →
      evalArgsWith hook ρ tr args = .ok vs tr →
      x ∈ params →
      ∃ argE argV,
        lookupAssoc x (List.zip params args) = some argE ∧
        lookupAssoc x (List.zip params vs) = some argV ∧
        (∀ trAny, evalExprWith hook ρ trAny argE = .ok argV trAny) := by
  intro params
  induction params with
  | nil => intro _ _ _ _ _ hMem; nomatch hMem
  | cons p ps ih =>
    intro args vs hLen hPure hEv hMem
    cases args with
    | nil => cases hLen
    | cons a as_ =>
      simp only [allPureAndTrapFree, Bool.and_eq_true] at hPure
      simp only [evalArgsWith] at hEv
      cases hEA : evalExprWith hook ρ tr a with
      | trap _ | typeErr | outOfFuel => rw [hEA] at hEv; cases hEv
      | ok va tr1 =>
        simp only [hEA] at hEv
        obtain ⟨hTr1Eq, hAnyA⟩ := (pure_eval_props hook ρ a hPure.1).2 tr tr1 va hEA
        rw [hTr1Eq] at hEv
        cases hEAs : evalArgsWith hook ρ tr as_ with
        | trap _ | typeErr | outOfFuel => simp only [hEAs] at hEv; cases hEv
        | ok vas tr2 =>
          simp only [hEAs] at hEv
          injection hEv with hVsEq hTr2Eq
          subst hVsEq
          by_cases hPX : p = x
          · subst hPX
            exact ⟨a, va,
                   by simp [List.zip, List.zipWith, lookupAssoc, beq_self_nat],
                   by simp [List.zip, List.zipWith, lookupAssoc, beq_self_nat],
                   hAnyA⟩
          · cases hMem with
            | head => exact False.elim (hPX rfl)
            | tail _ hTail =>
              rw [hTr2Eq] at hEAs
              obtain ⟨argE, argV, hLA, hLV, hAny⟩ :=
                ih as_ vas (Nat.succ.inj hLen) hPure.2 hEAs hTail
              exact ⟨argE, argV,
                     by simp [List.zip, List.zipWith, lookupAssoc, beq_false_of_ne hPX]; exact hLA,
                     by simp [List.zip, List.zipWith, lookupAssoc, beq_false_of_ne hPX]; exact hLV,
                     hAny⟩

/-- **Theorem 2C (`substVars_eval_sound` — Simultaneous Substitution Soundness):**
    Evaluating `substVars (zip params args) body` in `(ρ, tr)` at ANY `fuelCaller` produces the
    EXACT same `EvalRes` as evaluating `body` in `(zip params argVals, tr)` at ANY `fuelCallee`,
    handling zero-use args, duplicated args, and caller/callee parameter-name collisions! -/
theorem substVars_eval_aux
    (hook : CallHook) (ρ : ValEnv) (params : List VarId) (args : List MirExpr) (argVals : List MirVal)
    (hLookup : ∀ x, x ∈ params →
      ∃ argE argV,
        lookupAssoc x (List.zip params args) = some argE ∧
        lookupAssoc x (List.zip params argVals) = some argV ∧
        (∀ trAny, evalExprWith hook ρ trAny argE = .ok argV trAny)) :
    ∀ (body : MirExpr) (tr : Trace),
      isPureAndTrapFree body = true →
      mirFreeVarsIn params body →
      evalExprWith hook ρ tr (substVars (List.zip params args) body) =
      evalExprWith hook (List.zip params argVals) tr body
  | .numLit _,  _, _, _ => rfl
  | .boolLit _, _, _, _ => rfl
  | .strLit _,  _, _, _ => rfl
  | .unitLit,   _, _, _ => rfl
  | .var x, tr, _, hClosed => by
    obtain ⟨argE, argV, hLA, hLV, hAny⟩ := hLookup x hClosed
    simp [substVars, evalExprWith, hLA, hLV, hAny tr]
  | .unary op inner, tr, hBodyPure, hClosed => by
    simp only [isPureAndTrapFree] at hBodyPure
    simp only [mirFreeVarsIn] at hClosed
    simp [substVars, evalExprWith, substVars_eval_aux hook ρ params args argVals hLookup inner tr hBodyPure hClosed]
  | .binary op l r, tr, hBodyPure, hClosed => by
    simp only [isPureAndTrapFree, Bool.and_eq_true] at hBodyPure
    simp only [mirFreeVarsIn] at hClosed
    have hL := substVars_eval_aux hook ρ params args argVals hLookup l tr hBodyPure.1 hClosed.1
    cases op with
    | andOp =>
      simp only [substVars, evalExprWith, hL]
      cases evalExprWith hook (List.zip params argVals) tr l with
      | ok vl tr1 =>
        cases vl with
        | bool bl =>
          cases bl with
          | false => rfl
          | true => dsimp only; rw [substVars_eval_aux hook ρ params args argVals hLookup r tr1 hBodyPure.2 hClosed.2]
        | _ => rfl
      | trap _ | typeErr | outOfFuel => rfl
    | orOp =>
      simp only [substVars, evalExprWith, hL]
      cases evalExprWith hook (List.zip params argVals) tr l with
      | ok vl tr1 =>
        cases vl with
        | bool bl =>
          cases bl with
          | true => rfl
          | false => dsimp only; rw [substVars_eval_aux hook ρ params args argVals hLookup r tr1 hBodyPure.2 hClosed.2]
        | _ => rfl
      | trap _ | typeErr | outOfFuel => rfl
    | addOp | subOp | mulOp | eqOp | ltOp =>
      simp only [substVars, evalExprWith, hL]
      cases evalExprWith hook (List.zip params argVals) tr l with
      | ok vl tr1 =>
        dsimp only; rw [substVars_eval_aux hook ρ params args argVals hLookup r tr1 hBodyPure.2 hClosed.2]
      | trap _ | typeErr | outOfFuel => rfl
  | .ternary c t e, tr, hBodyPure, hClosed => by
    simp only [isPureAndTrapFree, Bool.and_eq_true] at hBodyPure
    simp only [mirFreeVarsIn] at hClosed
    simp only [substVars, evalExprWith,
               substVars_eval_aux hook ρ params args argVals hLookup c tr hBodyPure.1.1 hClosed.1]
    cases evalExprWith hook (List.zip params argVals) tr c with
    | ok vc tr1 =>
      cases vc with
      | bool bc =>
        cases bc with
        | true  => exact substVars_eval_aux hook ρ params args argVals hLookup t tr1 hBodyPure.1.2 hClosed.2.1
        | false => exact substVars_eval_aux hook ρ params args argVals hLookup e tr1 hBodyPure.2 hClosed.2.2
      | _ => rfl
    | trap _ | typeErr | outOfFuel => rfl
  | .strLen s, tr, hBodyPure, hClosed => by
    simp only [isPureAndTrapFree] at hBodyPure
    simp only [mirFreeVarsIn] at hClosed
    simp [substVars, evalExprWith, substVars_eval_aux hook ρ params args argVals hLookup s tr hBodyPure hClosed]
  | .arrayLen a, tr, hBodyPure, hClosed => by
    simp only [isPureAndTrapFree] at hBodyPure
    simp only [mirFreeVarsIn] at hClosed
    simp [substVars, evalExprWith, substVars_eval_aux hook ρ params args argVals hLookup a tr hBodyPure hClosed]
  | .arrayGet _ _, _, hBodyPure, _ => by simp [isPureAndTrapFree] at hBodyPure
  | .call _ _, _, hBodyPure, _ => by simp [isPureAndTrapFree] at hBodyPure

theorem substVars_eval_sound
    (fns : FnTable) (fuelCaller fuelCallee : Nat)
    (ρ : ValEnv) (tr : Trace)
    (params : List VarId) (args : List MirExpr) (argVals : List MirVal)
    (body : MirExpr)
    (hLen      : params.length = args.length)
    (hArgsPure : allPureAndTrapFree args = true)
    (hArgsEval : evalArgs fns fuelCaller ρ tr args = .ok argVals tr)
    (hBodyPure : isPureAndTrapFree body = true)
    (hClosed   : mirFreeVarsIn params body) :
    evalExpr fns fuelCaller ρ tr (substVars (List.zip params args) body) =
    evalExpr fns fuelCallee (List.zip params argVals) tr body := by
  simp only [evalExpr]
  rw [pure_eval_hook_indep (evalCallFuel fns fuelCallee) (evalCallFuel fns fuelCaller)
        (List.zip params argVals) body tr hBodyPure]
  exact substVars_eval_aux (evalCallFuel fns fuelCaller) ρ params args argVals
    (fun x hx => lookup_zip_evalArgsWith x params args argVals hLen hArgsPure hArgsEval hx)
    body tr hBodyPure hClosed

structure InlineSpec where
  params   : List VarId
  bodyExpr : MirExpr

abbrev InlineTable := List (FnId × InlineSpec)

def lookupInline (fid : FnId) : InlineTable → Option InlineSpec
  | [] => none
  | (k, s) :: rest => if k == fid then some s else lookupInline fid rest

mutual
  def inlineInExpr (itbl : InlineTable) : MirExpr → MirExpr
    | .numLit n      => .numLit n
    | .boolLit b     => .boolLit b
    | .strLit s      => .strLit s
    | .unitLit       => .unitLit
    | .var x         => .var x
    | .unary op e    => .unary op (inlineInExpr itbl e)
    | .binary op l r => .binary op (inlineInExpr itbl l) (inlineInExpr itbl r)
    | .ternary c t e => .ternary (inlineInExpr itbl c) (inlineInExpr itbl t) (inlineInExpr itbl e)
    | .strLen s      => .strLen (inlineInExpr itbl s)
    | .arrayLen a    => .arrayLen (inlineInExpr itbl a)
    | .arrayGet a i  => .arrayGet (inlineInExpr itbl a) (inlineInExpr itbl i)
    | .call fid args =>
      let newArgs := inlineInArgs itbl args
      match lookupInline fid itbl with
      | some spec =>
        if spec.params.length == newArgs.length && allPureAndTrapFree newArgs then
          substVars (List.zip spec.params newArgs) spec.bodyExpr
        else
          .call fid newArgs
      | none => .call fid newArgs

  def inlineInArgs (itbl : InlineTable) : List MirExpr → List MirExpr
    | [] => []
    | e :: rest => inlineInExpr itbl e :: inlineInArgs itbl rest
end

def inlineInStmt (itbl : InlineTable) : MirStmt → MirStmt
  | .skip          => .skip
  | .letBind x ini => .letBind x (inlineInExpr itbl ini)
  | .assign x rhs  => .assign x (inlineInExpr itbl rhs)
  | .print e       => .print (inlineInExpr itbl e)
  | .exprS e       => .exprS (inlineInExpr itbl e)
  | .seq s1 s2     => .seq (inlineInStmt itbl s1) (inlineInStmt itbl s2)
  | .ifS c t e     => .ifS (inlineInExpr itbl c) (inlineInStmt itbl t) (inlineInStmt itbl e)
  | .ret e         => .ret (inlineInExpr itbl e)

def ValidInlineTable (fns : FnTable) (itbl : InlineTable) : Prop :=
  ∀ fid spec, lookupInline fid itbl = some spec →
    ∃ fdef,
      lookupFn fid fns = some fdef ∧
      fdef.params = spec.params ∧
      fdef.body = .ret spec.bodyExpr ∧
      isPureAndTrapFree spec.bodyExpr = true ∧
      mirFreeVarsIn spec.params spec.bodyExpr

theorem evalArgsWith_pure_props (hook : CallHook) (ρ : ValEnv) :
    ∀ (args : List MirExpr),
      allPureAndTrapFree args = true →
      (∀ t0 tt, evalArgsWith hook ρ t0 args ≠ .trap tt) ∧
      (∀ t0 t1 vs, evalArgsWith hook ρ t0 args = .ok vs t1 →
        t1 = t0 ∧ args.length = vs.length) := by
  intro args hP
  induction args with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro _ _ h; cases h
    · intro _ _ _ hOk; injection hOk with hVs ht; subst hVs; exact ⟨ht.symm, rfl⟩
  | cons a rest ih =>
    simp only [allPureAndTrapFree, Bool.and_eq_true] at hP
    obtain ⟨hNTA, hOKA⟩ := pure_eval_props hook ρ a hP.1
    obtain ⟨hNTRest, hOKRest⟩ := ih hP.2
    refine ⟨?_, ?_⟩
    · intro t0 tt hT; simp only [evalArgsWith] at hT
      cases hEA : evalExprWith hook ρ t0 a with
      | trap t2 => exact hNTA t0 t2 hEA
      | typeErr | outOfFuel => simp only [hEA] at hT; cases hT
      | ok va ta =>
        simp only [hEA] at hT
        cases hER : evalArgsWith hook ρ ta rest with
        | trap t3 => exact hNTRest ta t3 hER
        | typeErr | outOfFuel | ok _ _ => simp only [hER] at hT; cases hT
    · intro t0 t1 vs hOk; simp only [evalArgsWith] at hOk
      cases hEA : evalExprWith hook ρ t0 a with
      | trap _ | typeErr | outOfFuel => simp only [hEA] at hOk; cases hOk
      | ok va ta =>
        simp only [hEA] at hOk
        obtain ⟨hta, _⟩ := hOKA t0 ta va hEA
        rw [hta] at hOk
        cases hER : evalArgsWith hook ρ t0 rest with
        | trap _ | typeErr | outOfFuel => simp only [hER] at hOk; cases hOk
        | ok vrest trest =>
          simp only [hER] at hOk
          obtain ⟨htrest, hLen⟩ := hOKRest t0 trest vrest hER
          injection hOk with hVs htFinal
          subst hVs
          exact ⟨htFinal.symm.trans htrest, by simp [hLen]⟩

-- Theorem 2D (`inlineInExpr_sound` & `inlineInArgs_sound`):
-- Recursive expression inlining preserves exact `EvalRes` (value, stdout `Trace`, and OOB `trap`s)
-- across nested pure calls `f(g(x))`, conditionals, short-circuit ops, and non-inlined calls!
mutual
  theorem inlineInExpr_sound
      {fns : FnTable} {itbl : InlineTable}
      (hValid : ValidInlineTable fns itbl)
      (fuel : Nat) (ρ : ValEnv) (tr : Trace) :
      ∀ (e : MirExpr),
        evalExpr fns fuel ρ tr e ≠ .outOfFuel →
        evalExpr fns fuel ρ tr e ≠ .typeErr →
        evalExpr fns fuel ρ tr (inlineInExpr itbl e) = evalExpr fns fuel ρ tr e
    | .numLit _,  _, _ => rfl
    | .boolLit _, _, _ => rfl
    | .strLit _,  _, _ => rfl
    | .unitLit,   _, _ => rfl
    | .var _,     _, _ => rfl
    | .unary op inner, hNoFuel, hNoTy => by
      have hIF : evalExpr fns fuel ρ tr inner ≠ .outOfFuel := by
        intro h; simp only [evalExpr, evalExprWith] at h hNoFuel; simp [h] at hNoFuel
      have hIT : evalExpr fns fuel ρ tr inner ≠ .typeErr := by
        intro h; simp only [evalExpr, evalExprWith] at h hNoTy; simp [h] at hNoTy
      have ih := inlineInExpr_sound hValid fuel ρ tr inner hIF hIT
      simp only [inlineInExpr, evalExpr, evalExprWith] at ih ⊢
      rw [ih]
    | .binary op l r, hNoFuel, hNoTy => by
      have hLF : evalExpr fns fuel ρ tr l ≠ .outOfFuel := by
        intro h; simp only [evalExpr] at h; cases op <;> simp [evalExpr, evalExprWith, h] at hNoFuel
      have hLT : evalExpr fns fuel ρ tr l ≠ .typeErr := by
        intro h; simp only [evalExpr] at h; cases op <;> simp [evalExpr, evalExprWith, h] at hNoTy
      have ihL := inlineInExpr_sound hValid fuel ρ tr l hLF hLT
      cases op with
      | andOp =>
        simp only [inlineInExpr, evalExpr, evalExprWith] at ihL ⊢
        rw [ihL]
        cases hEL : evalExprWith (evalCallFuel fns fuel) ρ tr l with
        | trap _ => rfl
        | outOfFuel => exact False.elim (hLF hEL)
        | typeErr => exact False.elim (hLT hEL)
        | ok vl tr1 =>
          cases vl with
          | bool bl =>
            cases bl with
            | false => rfl
            | true =>
              have hRF : evalExpr fns fuel ρ tr1 r ≠ .outOfFuel := by
                intro h; simp only [evalExpr] at h; simp [evalExpr, evalExprWith, hEL, h] at hNoFuel
              have hRT : evalExpr fns fuel ρ tr1 r ≠ .typeErr := by
                intro h; simp only [evalExpr] at h; simp [evalExpr, evalExprWith, hEL, h] at hNoTy
              have ihR := inlineInExpr_sound hValid fuel ρ tr1 r hRF hRT
              simp only [evalExpr] at ihR; dsimp only; rw [ihR]
          | _ => simp [evalExpr, evalExprWith, hEL] at hNoTy
      | orOp =>
        simp only [inlineInExpr, evalExpr, evalExprWith] at ihL ⊢
        rw [ihL]
        cases hEL : evalExprWith (evalCallFuel fns fuel) ρ tr l with
        | trap _ => rfl
        | outOfFuel => exact False.elim (hLF hEL)
        | typeErr => exact False.elim (hLT hEL)
        | ok vl tr1 =>
          cases vl with
          | bool bl =>
            cases bl with
            | true => rfl
            | false =>
              have hRF : evalExpr fns fuel ρ tr1 r ≠ .outOfFuel := by
                intro h; simp only [evalExpr] at h; simp [evalExpr, evalExprWith, hEL, h] at hNoFuel
              have hRT : evalExpr fns fuel ρ tr1 r ≠ .typeErr := by
                intro h; simp only [evalExpr] at h; simp [evalExpr, evalExprWith, hEL, h] at hNoTy
              have ihR := inlineInExpr_sound hValid fuel ρ tr1 r hRF hRT
              simp only [evalExpr] at ihR; dsimp only; rw [ihR]
          | _ => simp [evalExpr, evalExprWith, hEL] at hNoTy
      | addOp | subOp | mulOp | eqOp | ltOp =>
        simp only [inlineInExpr, evalExpr, evalExprWith] at ihL ⊢
        rw [ihL]
        cases hEL : evalExprWith (evalCallFuel fns fuel) ρ tr l with
        | trap _ => rfl
        | outOfFuel => exact False.elim (hLF hEL)
        | typeErr => exact False.elim (hLT hEL)
        | ok vl tr1 =>
          have hRF : evalExpr fns fuel ρ tr1 r ≠ .outOfFuel := by
            intro h; simp only [evalExpr] at h; simp [evalExpr, evalExprWith, hEL, h] at hNoFuel
          have hRT : evalExpr fns fuel ρ tr1 r ≠ .typeErr := by
            intro h; simp only [evalExpr] at h; simp [evalExpr, evalExprWith, hEL, h] at hNoTy
          have ihR := inlineInExpr_sound hValid fuel ρ tr1 r hRF hRT
          simp only [evalExpr] at ihR; dsimp only; rw [ihR]
    | .ternary c t e, hNoFuel, hNoTy => by
      have hCF : evalExpr fns fuel ρ tr c ≠ .outOfFuel := by
        intro h; simp [evalExpr, evalExprWith, h] at hNoFuel
      have hCT : evalExpr fns fuel ρ tr c ≠ .typeErr := by
        intro h; simp [evalExpr, evalExprWith, h] at hNoTy
      have ihC := inlineInExpr_sound hValid fuel ρ tr c hCF hCT
      simp only [inlineInExpr, evalExpr, evalExprWith] at ihC ⊢
      rw [ihC]
      cases hEC : evalExprWith (evalCallFuel fns fuel) ρ tr c with
      | trap _ => rfl
      | outOfFuel => exact False.elim (hCF hEC)
      | typeErr => exact False.elim (hCT hEC)
      | ok vc tr1 =>
        cases vc with
        | bool bc =>
          cases bc with
          | true =>
            have hTF : evalExpr fns fuel ρ tr1 t ≠ .outOfFuel := by
              intro h; simp [evalExpr, evalExprWith, hEC, h] at hNoFuel
            have hTT : evalExpr fns fuel ρ tr1 t ≠ .typeErr := by
              intro h; simp [evalExpr, evalExprWith, hEC, h] at hNoTy
            exact inlineInExpr_sound hValid fuel ρ tr1 t hTF hTT
          | false =>
            have hEF : evalExpr fns fuel ρ tr1 e ≠ .outOfFuel := by
              intro h; simp [evalExpr, evalExprWith, hEC, h] at hNoFuel
            have hET : evalExpr fns fuel ρ tr1 e ≠ .typeErr := by
              intro h; simp [evalExpr, evalExprWith, hEC, h] at hNoTy
            exact inlineInExpr_sound hValid fuel ρ tr1 e hEF hET
        | _ => simp [evalExpr, evalExprWith, hEC] at hNoTy
    | .strLen s, hNoFuel, hNoTy => by
      have hSF : evalExpr fns fuel ρ tr s ≠ .outOfFuel := by
        intro h; simp [evalExpr, evalExprWith, h] at hNoFuel
      have hST : evalExpr fns fuel ρ tr s ≠ .typeErr := by
        intro h; simp [evalExpr, evalExprWith, h] at hNoTy
      have ihS := inlineInExpr_sound hValid fuel ρ tr s hSF hST
      simp only [inlineInExpr, evalExpr, evalExprWith] at ihS ⊢; rw [ihS]
    | .arrayLen a, hNoFuel, hNoTy => by
      have hAF : evalExpr fns fuel ρ tr a ≠ .outOfFuel := by
        intro h; simp [evalExpr, evalExprWith, h] at hNoFuel
      have hAT : evalExpr fns fuel ρ tr a ≠ .typeErr := by
        intro h; simp [evalExpr, evalExprWith, h] at hNoTy
      have ihA := inlineInExpr_sound hValid fuel ρ tr a hAF hAT
      simp only [inlineInExpr, evalExpr, evalExprWith] at ihA ⊢; rw [ihA]
    | .arrayGet a idx, hNoFuel, hNoTy => by
      have hAF : evalExpr fns fuel ρ tr a ≠ .outOfFuel := by
        intro h; simp [evalExpr, evalExprWith, h] at hNoFuel
      have hAT : evalExpr fns fuel ρ tr a ≠ .typeErr := by
        intro h; simp [evalExpr, evalExprWith, h] at hNoTy
      have ihA := inlineInExpr_sound hValid fuel ρ tr a hAF hAT
      simp only [inlineInExpr, evalExpr, evalExprWith] at ihA ⊢
      rw [ihA]
      cases hEA : evalExprWith (evalCallFuel fns fuel) ρ tr a with
      | trap _ => rfl
      | outOfFuel => exact False.elim (hAF hEA)
      | typeErr => exact False.elim (hAT hEA)
      | ok va tr1 =>
        cases va with
        | arr elems =>
          have hIF : evalExpr fns fuel ρ tr1 idx ≠ .outOfFuel := by
            intro h; simp [evalExpr, evalExprWith, hEA] at hNoFuel
            cases hEIdx : evalExprWith (evalCallFuel fns fuel) ρ tr1 idx <;> simp_all [evalExpr]
          have hIT : evalExpr fns fuel ρ tr1 idx ≠ .typeErr := by
            intro h; simp [evalExpr, evalExprWith, hEA] at hNoTy
            cases hEIdx : evalExprWith (evalCallFuel fns fuel) ρ tr1 idx <;> simp_all [evalExpr]
          have ihI := inlineInExpr_sound hValid fuel ρ tr1 idx hIF hIT
          simp [evalExpr] at ihI ⊢; simp [ihI]
        | _ => simp [evalExpr, evalExprWith, hEA] at hNoTy
    | .call fid args, hNoFuel, hNoTy => by
      have hArgsF : evalArgs fns fuel ρ tr args ≠ .outOfFuel := by
        intro h; simp [evalExpr, evalExprWith, evalArgs] at h hNoFuel; rw [h] at hNoFuel; exact hNoFuel rfl
      have hArgsT : evalArgs fns fuel ρ tr args ≠ .typeErr := by
        intro h; simp [evalExpr, evalExprWith, evalArgs] at h hNoTy; rw [h] at hNoTy; exact hNoTy rfl
      have ihArgs := inlineInArgs_sound hValid fuel ρ tr args hArgsF hArgsT
      cases hLook : lookupInline fid itbl with
      | none =>
        simp only [inlineInExpr, hLook, evalExpr, evalExprWith, evalArgs] at ihArgs ⊢
        rw [ihArgs]
      | some spec =>
        cases hCond : (spec.params.length == (inlineInArgs itbl args).length &&
                       allPureAndTrapFree (inlineInArgs itbl args)) with
        | false =>
          simp only [inlineInExpr, hLook, hCond, Bool.false_eq_true, ↓reduceIte,
                     evalExpr, evalExprWith, evalArgs] at ihArgs ⊢
          rw [ihArgs]
        | true =>
          simp only [inlineInExpr, hLook, hCond, ↓reduceIte]
          simp only [Bool.and_eq_true] at hCond
          have hParamLen : spec.params.length = (inlineInArgs itbl args).length :=
            LawfulBEq.eq_of_beq hCond.1
          have hNewPure : allPureAndTrapFree (inlineInArgs itbl args) = true := hCond.2
          obtain ⟨fdef, hFn, hParamsEq, hBodyEq, hBodyPure, hClosed⟩ := hValid fid spec hLook
          obtain ⟨hNoTrapNew, hOkNewProps⟩ :=
            evalArgsWith_pure_props (evalCallFuel fns fuel) ρ (inlineInArgs itbl args) hNewPure
          cases hEAOrig : evalArgsWith (evalCallFuel fns fuel) ρ tr args with
          | outOfFuel => exact False.elim (hArgsF hEAOrig)
          | typeErr => exact False.elim (hArgsT hEAOrig)
          | trap trTrap =>
            simp only [evalArgs] at ihArgs
            rw [hEAOrig] at ihArgs
            exact False.elim (hNoTrapNew tr trTrap ihArgs)
          | ok argVals tr1 =>
            have hEANew : evalArgsWith (evalCallFuel fns fuel) ρ tr (inlineInArgs itbl args) = .ok argVals tr1 := by
              simp only [evalArgs] at ihArgs; rw [ihArgs, hEAOrig]
            obtain ⟨hTrEq, hNewArgLen⟩ := hOkNewProps tr tr1 argVals hEANew
            rw [hTrEq] at hEAOrig hEANew
            cases fuel with
            | zero =>
              have hZero : evalExpr fns 0 ρ tr (.call fid args) = .outOfFuel := by
                simp only [evalExpr, evalExprWith, hEAOrig]
                rfl
              exact False.elim (hNoFuel hZero)
            | succ fuel' =>
              have hSubst := substVars_eval_sound fns (fuel' + 1) fuel' ρ tr
                spec.params (inlineInArgs itbl args) argVals spec.bodyExpr
                hParamLen hNewPure hEANew hBodyPure hClosed
              rw [hSubst]
              have hValLen : spec.params.length = argVals.length := by
                rw [hParamLen, hNewArgLen]
              have hBeqLen : (spec.params.length == argVals.length) = true := by
                rw [hValLen]; exact beq_self_nat _
              simp only [evalExpr, evalExprWith, hEAOrig]
              simp only [evalCallFuel, hFn, hParamsEq, hBeqLen, ↓reduceIte, hBodyEq, evalStmtWith]
              cases evalExprWith (evalCallFuel fns fuel') (List.zip spec.params argVals) tr spec.bodyExpr <;> rfl

  theorem inlineInArgs_sound
      {fns : FnTable} {itbl : InlineTable}
      (hValid : ValidInlineTable fns itbl)
      (fuel : Nat) (ρ : ValEnv) (tr : Trace) :
      ∀ (args : List MirExpr),
        evalArgs fns fuel ρ tr args ≠ .outOfFuel →
        evalArgs fns fuel ρ tr args ≠ .typeErr →
        evalArgs fns fuel ρ tr (inlineInArgs itbl args) = evalArgs fns fuel ρ tr args
    | [], _, _ => rfl
    | e :: rest, hNoFuel, hNoTy => by
      have hEF : evalExpr fns fuel ρ tr e ≠ .outOfFuel := by
        intro h; simp [evalArgs, evalArgsWith, evalExpr] at h hNoFuel; rw [h] at hNoFuel; exact hNoFuel rfl
      have hET : evalExpr fns fuel ρ tr e ≠ .typeErr := by
        intro h; simp [evalArgs, evalArgsWith, evalExpr] at h hNoTy; rw [h] at hNoTy; exact hNoTy rfl
      have ihE := inlineInExpr_sound hValid fuel ρ tr e hEF hET
      simp only [inlineInArgs, evalArgs, evalArgsWith, evalExpr] at ihE ⊢
      rw [ihE]
      cases hEE : evalExprWith (evalCallFuel fns fuel) ρ tr e with
      | trap _ => rfl
      | outOfFuel => exact False.elim (hEF hEE)
      | typeErr => exact False.elim (hET hEE)
      | ok ve tr1 =>
        have hRF : evalArgs fns fuel ρ tr1 rest ≠ .outOfFuel := by
          intro h; simp [evalArgs, evalArgsWith, hEE] at h hNoFuel
          cases hER : evalArgsWith (evalCallFuel fns fuel) ρ tr1 rest <;> simp_all
        have hRT : evalArgs fns fuel ρ tr1 rest ≠ .typeErr := by
          intro h; simp [evalArgs, evalArgsWith, hEE] at h hNoTy
          cases hER : evalArgsWith (evalCallFuel fns fuel) ρ tr1 rest <;> simp_all
        have ihR := inlineInArgs_sound hValid fuel ρ tr1 rest hRF hRT
        simp only [evalArgs] at ihR; dsimp only; rw [ihR]
end

/-- **Theorem 2E (`inlineInStmt_sound` — Statement-Level `inline_small_functions` Soundness):** -/
theorem inlineInStmt_sound
    {fns : FnTable} {itbl : InlineTable}
    (hValid : ValidInlineTable fns itbl)
    (fuel : Nat) :
    ∀ (s : MirStmt) (ρ : ValEnv) (tr : Trace),
      evalStmt fns fuel ρ tr s ≠ .outOfFuel →
      evalStmt fns fuel ρ tr s ≠ .typeErr →
      evalStmt fns fuel ρ tr (inlineInStmt itbl s) = evalStmt fns fuel ρ tr s
  | .skip, _, _, _, _ => rfl
  | .letBind x ini, ρ, tr, hNoFuel, hNoTy => by
    have hEF : evalExpr fns fuel ρ tr ini ≠ .outOfFuel := by
      intro h; simp [evalStmt, evalStmtWith, evalExpr] at h hNoFuel; rw [h] at hNoFuel; exact hNoFuel rfl
    have hET : evalExpr fns fuel ρ tr ini ≠ .typeErr := by
      intro h; simp [evalStmt, evalStmtWith, evalExpr] at h hNoTy; rw [h] at hNoTy; exact hNoTy rfl
    have ih := inlineInExpr_sound hValid fuel ρ tr ini hEF hET
    simp only [inlineInStmt, evalStmt, evalStmtWith, evalExpr] at ih ⊢; rw [ih]
  | .assign x rhs, ρ, tr, hNoFuel, hNoTy => by
    have hEF : evalExpr fns fuel ρ tr rhs ≠ .outOfFuel := by
      intro h; simp [evalStmt, evalStmtWith, evalExpr] at h hNoFuel; rw [h] at hNoFuel; exact hNoFuel rfl
    have hET : evalExpr fns fuel ρ tr rhs ≠ .typeErr := by
      intro h; simp [evalStmt, evalStmtWith, evalExpr] at h hNoTy; rw [h] at hNoTy; exact hNoTy rfl
    have ih := inlineInExpr_sound hValid fuel ρ tr rhs hEF hET
    simp only [inlineInStmt, evalStmt, evalStmtWith, evalExpr] at ih ⊢; rw [ih]
  | .print e, ρ, tr, hNoFuel, hNoTy => by
    have hEF : evalExpr fns fuel ρ tr e ≠ .outOfFuel := by
      intro h; simp [evalStmt, evalStmtWith, evalExpr] at h hNoFuel; rw [h] at hNoFuel; exact hNoFuel rfl
    have hET : evalExpr fns fuel ρ tr e ≠ .typeErr := by
      intro h; simp [evalStmt, evalStmtWith, evalExpr] at h hNoTy; rw [h] at hNoTy; exact hNoTy rfl
    have ih := inlineInExpr_sound hValid fuel ρ tr e hEF hET
    simp only [inlineInStmt, evalStmt, evalStmtWith, evalExpr] at ih ⊢; rw [ih]
  | .exprS e, ρ, tr, hNoFuel, hNoTy => by
    have hEF : evalExpr fns fuel ρ tr e ≠ .outOfFuel := by
      intro h; simp [evalStmt, evalStmtWith, evalExpr] at h hNoFuel; rw [h] at hNoFuel; exact hNoFuel rfl
    have hET : evalExpr fns fuel ρ tr e ≠ .typeErr := by
      intro h; simp [evalStmt, evalStmtWith, evalExpr] at h hNoTy; rw [h] at hNoTy; exact hNoTy rfl
    have ih := inlineInExpr_sound hValid fuel ρ tr e hEF hET
    simp only [inlineInStmt, evalStmt, evalStmtWith, evalExpr] at ih ⊢; rw [ih]
  | .seq s1 s2, ρ, tr, hNoFuel, hNoTy => by
    have hS1F : evalStmt fns fuel ρ tr s1 ≠ .outOfFuel := by
      intro h; simp [evalStmt, evalStmtWith] at h hNoFuel; rw [h] at hNoFuel; exact hNoFuel rfl
    have hS1T : evalStmt fns fuel ρ tr s1 ≠ .typeErr := by
      intro h; simp [evalStmt, evalStmtWith] at h hNoTy; rw [h] at hNoTy; exact hNoTy rfl
    have ih1 := inlineInStmt_sound hValid fuel s1 ρ tr hS1F hS1T
    simp only [inlineInStmt, evalStmt, evalStmtWith] at ih1 ⊢; rw [ih1]
    cases hES1 : evalStmtWith (evalCallFuel fns fuel) ρ tr s1 with
    | trap _ => rfl
    | outOfFuel => exact False.elim (hS1F hES1)
    | typeErr => exact False.elim (hS1T hES1)
    | ok out1 tr1 =>
      cases out1 with
      | retV _ => rfl
      | next ρ1 =>
        have hS2F : evalStmt fns fuel ρ1 tr1 s2 ≠ .outOfFuel := by
          intro h; simp [evalStmt, evalStmtWith, hES1] at hNoFuel; exact hNoFuel h
        have hS2T : evalStmt fns fuel ρ1 tr1 s2 ≠ .typeErr := by
          intro h; simp [evalStmt, evalStmtWith, hES1] at hNoTy; exact hNoTy h
        exact inlineInStmt_sound hValid fuel s2 ρ1 tr1 hS2F hS2T
  | .ifS c t e, ρ, tr, hNoFuel, hNoTy => by
    have hCF : evalExpr fns fuel ρ tr c ≠ .outOfFuel := by
      intro h; simp [evalStmt, evalStmtWith, evalExpr] at h hNoFuel; rw [h] at hNoFuel; exact hNoFuel rfl
    have hCT : evalExpr fns fuel ρ tr c ≠ .typeErr := by
      intro h; simp [evalStmt, evalStmtWith, evalExpr] at h hNoTy; rw [h] at hNoTy; exact hNoTy rfl
    have ihC := inlineInExpr_sound hValid fuel ρ tr c hCF hCT
    simp only [inlineInStmt, evalStmt, evalStmtWith, evalExpr] at ihC ⊢; rw [ihC]
    cases hEC : evalExprWith (evalCallFuel fns fuel) ρ tr c with
    | trap _ => rfl
    | outOfFuel => exact False.elim (hCF hEC)
    | typeErr => exact False.elim (hCT hEC)
    | ok vc tr1 =>
      cases vc with
      | bool bc =>
        cases bc with
        | true =>
          have hTF : evalStmt fns fuel ρ tr1 t ≠ .outOfFuel := by
            intro h; simp [evalStmt, evalStmtWith, hEC] at hNoFuel; exact hNoFuel h
          have hTT : evalStmt fns fuel ρ tr1 t ≠ .typeErr := by
            intro h; simp [evalStmt, evalStmtWith, hEC] at hNoTy; exact hNoTy h
          exact inlineInStmt_sound hValid fuel t ρ tr1 hTF hTT
        | false =>
          have hEF : evalStmt fns fuel ρ tr1 e ≠ .outOfFuel := by
            intro h; simp [evalStmt, evalStmtWith, hEC] at hNoFuel; exact hNoFuel h
          have hET : evalStmt fns fuel ρ tr1 e ≠ .typeErr := by
            intro h; simp [evalStmt, evalStmtWith, hEC] at hNoTy; exact hNoTy h
          exact inlineInStmt_sound hValid fuel e ρ tr1 hEF hET
      | _ => simp [evalStmt, evalStmtWith, hEC] at hNoTy
  | .ret e, ρ, tr, hNoFuel, hNoTy => by
    have hEF : evalExpr fns fuel ρ tr e ≠ .outOfFuel := by
      intro h; simp [evalStmt, evalStmtWith, evalExpr] at h hNoFuel; rw [h] at hNoFuel; exact hNoFuel rfl
    have hET : evalExpr fns fuel ρ tr e ≠ .typeErr := by
      intro h; simp [evalStmt, evalStmtWith, evalExpr] at h hNoTy; rw [h] at hNoTy; exact hNoTy rfl
    have ih := inlineInExpr_sound hValid fuel ρ tr e hEF hET
    simp only [inlineInStmt, evalStmt, evalStmtWith, evalExpr] at ih ⊢; rw [ih]

/-- **Theorem 2F (`impure_arg_guard_necessary`):**
    Proves `allPureAndTrapFree` on arguments is necessary: `zero(arr[99])` traps before & after
    guarded `inlineInExpr`, whereas blind substitution to `0` would erase the OOB trap. -/
theorem impure_arg_guard_necessary :
    ∃ (fns : FnTable) (itbl : InlineTable) (ρ : ValEnv) (callE : MirExpr),
      ValidInlineTable fns itbl ∧
      evalExpr fns 2 ρ [] (inlineInExpr itbl callE) = .trap [] ∧
      evalExpr fns 2 ρ [] (.numLit 0) = .ok (.num 0) [] ∧
      evalExpr fns 2 ρ [] (inlineInExpr itbl callE) ≠ evalExpr fns 2 ρ [] (.numLit 0) := by
  let zeroFn : FnDef := { params := [0], paramTys := [.numTy], retTy := .numTy, body := .ret (.numLit 0) }
  let fns : FnTable := [(1, zeroFn)]
  let itbl : InlineTable := [(1, { params := [0], bodyExpr := .numLit 0 })]
  let ρ : ValEnv := [(10, .arr [5, 6])]
  let callE : MirExpr := .call 1 [.arrayGet (.var 10) (.numLit 99)]
  refine ⟨fns, itbl, ρ, callE, ?_, rfl, rfl, by decide⟩
  intro fid spec hLook
  simp only [itbl, lookupInline] at hLook
  cases hEq : (1 == fid) with
  | false => rw [hEq] at hLook; cases hLook
  | true =>
    rw [hEq] at hLook; injection hLook with hSpec; subst hSpec
    have hFid : 1 = fid := LawfulBEq.eq_of_beq hEq; subst hFid
    exact ⟨zeroFn, rfl, rfl, rfl, rfl, trivial⟩

/-! ## Part 3: Explicit `∃` Non-Vacuity Witness Theorems for Every Main Theorem -/

theorem nonvacuous_allocFreshCell_sim :
    ∃ (dom : List VarId) (lex : LexEnv Int) (cenv : CellEnv) (h : CellHeap Int),
      dom.length = 2 ∧
      EnvHeapSim dom lex cenv h ∧
      h.read 0 = some 10 ∧
      h.read 1 = some 25 := by
  have h1 := (allocFreshCell_sim 0 (10 : Int) (by decide) empty_envHeapSim).1
  have h2 := (allocFreshCell_sim 1 (25 : Int) (by decide) h1).1
  exact ⟨[1, 0], [(1, 25), (0, 10)], [(1, 1), (0, 0)],
         ((CellHeap.empty.alloc 10).1.alloc 25).1, rfl, h2, rfl, rfl⟩

theorem nonvacuous_closureConvert_stmt_sim :
    ∃ (lex lex' : LexEnv Int) (cenv : CellEnv) (h h' : CellHeap Int) (s : CloStmt),
      EnvHeapSim [0] lex cenv h ∧
      stmtVarsIn [0] s ∧
      evalLexStmt lex s = some lex' ∧
      evalCellStmt (projectCellEnv [0] cenv) h s = some h' ∧
      lookupAssoc 0 lex = some 10 ∧
      lookupAssoc 0 lex' = some 20 ∧
      h'.read 0 = some 20 := by
  have hInit := (allocFreshCell_sim 0 (10 : Int) (by decide) empty_envHeapSim).1
  let s : CloStmt :=
    .seq (.assign 0 (.add (.var 0) (.lit 3)))
         (.ifPos (.var 0) (.assign 0 (.add (.var 0) (.lit 7))) .skip)
  have hClosed : stmtVarsIn [0] s := ⟨⟨List.Mem.head _, List.Mem.head _, trivial⟩,
    List.Mem.head _, ⟨List.Mem.head _, List.Mem.head _, trivial⟩, trivial⟩
  obtain ⟨lex', h', hL, hC, _, hSim', _⟩ :=
    closureConvert_stmt_sim s (fun _ hx => hx) hClosed hInit
  have hEqL : evalLexStmt [(0, 10)] s = some [(0, 20)] := rfl
  rw [hEqL] at hL; injection hL with hLexEq; subst hLexEq
  obtain ⟨v', hLR', hCR'⟩ :=
    closureConvert_expr_sim (.var 0) (fun _ hx => hx) (List.Mem.head _) hSim'
  have hv' : v' = 20 := by
    simp [evalLexExpr, lookupAssoc] at hLR'
    exact hLR'.symm
  subst hv'
  refine ⟨[(0, 10)], [(0, 20)], [(0, 0)], (CellHeap.empty.alloc 10).1, h', s,
          hInit, hClosed, rfl, hC, rfl, rfl, ?_⟩
  simpa [evalCellExpr, projectCellEnv, lookupAssoc, beq_self_nat] using hCR'

theorem nonvacuous_nested_closure_mutated_param_sim :
    ∃ (v1 v2 : Int) (lex2 : LexEnv Int) (envWithP : CellEnv) (h3 : CellHeap Int),
      v1 = 111 ∧
      v2 = 123 ∧
      v1 ≠ v2 ∧
      EnvHeapSim [1, 0] lex2 envWithP h3 := by
  have hSim0 := (allocFreshCell_sim 0 (100 : Int) (by decide) empty_envHeapSim).1
  let innerBody : CloStmt :=
    .seq (.assign 1 (.add (.var 1) (.lit 1)))
         (.assign 0 (.add (.var 0) (.var 1)))
  let innerRet : CloExpr := .var 0
  have hIn1 : (1 : VarId) ∈ ([1, 0] : List VarId) := by decide
  have hIn0 : (0 : VarId) ∈ ([1, 0] : List VarId) := by decide
  have hBodyVars : stmtVarsIn [1, 0] innerBody :=
    ⟨⟨hIn1, hIn1, trivial⟩, ⟨hIn0, hIn0, hIn1⟩⟩
  obtain ⟨v1, v2, lex1, lex2, _, h3, hC1, hC2, _, _, hSimFinal⟩ :=
    nested_closure_mutated_param_sim 1 10 innerBody innerRet
      (fun _ hx => hx) (by decide) (fun _ hx => hx) hBodyVars hIn0 hSim0
  have hCalc1 : runLexClosureCall [(1, 10), (0, 100)] innerBody innerRet =
      some (111, [(1, 11), (0, 111)]) := rfl
  rw [hCalc1] at hC1; injection hC1 with hPair1
  have hv1 : v1 = 111 := (congrArg Prod.fst hPair1).symm
  have hlex1 : lex1 = [(1, 11), (0, 111)] := (congrArg Prod.snd hPair1).symm
  subst hv1 hlex1
  have hCalc2 : runLexClosureCall [(1, 11), (0, 111)] innerBody innerRet =
      some (123, [(1, 12), (0, 123)]) := rfl
  rw [hCalc2] at hC2; injection hC2 with hPair2
  have hv2 : v2 = 123 := (congrArg Prod.fst hPair2).symm
  subst hv2
  exact ⟨111, 123, lex2, (1, 1) :: projectCellEnv [0] [(0, 0)], h3,
         rfl, rfl, by decide, hSimFinal⟩

theorem nonvacuous_distinct_closure_instances_isolated :
    ∃ (h0 h' : CellHeap Int) (cenvA cenvB : CellEnv),
      cenvA ≠ cenvB ∧
      evalCellStmt (projectCellEnv [0] cenvA) h0
        (.seq (.assign 0 (.add (.var 0) (.lit 5))) (.assign 0 (.add (.var 0) (.lit 5)))) = some h' ∧
      evalCellExpr (projectCellEnv [0] cenvA) h' (.var 0) = some 20 ∧
      evalCellExpr (projectCellEnv [0] cenvB) h' (.var 0) = some 500 := by
  let a1 := CellHeap.empty.alloc (10 : Int)
  let a2 := a1.1.alloc (500 : Int)
  let h0 := a2.1
  let cenvA : CellEnv := [(0, 0)]
  let cenvB : CellEnv := [(0, 1)]
  have hSimA : EnvHeapSim [0] [(0, 10)] cenvA h0 :=
    EnvHeapSim.mk
      (fun x hx => by
        cases hx with
        | head => exact ⟨0, 10, rfl, by decide, rfl, rfl⟩
        | tail _ hNil => nomatch hNil)
      (fun x y _ _ hx hy hNe => by
        cases hx with
        | head => cases hy with | head => exact False.elim (hNe rfl) | tail _ hN => nomatch hN
        | tail _ hN => nomatch hN)
  have hSimB : EnvHeapSim [0] [(0, 500)] cenvB h0 :=
    EnvHeapSim.mk
      (fun x hx => by
        cases hx with
        | head => exact ⟨1, 500, rfl, by decide, rfl, rfl⟩
        | tail _ hNil => nomatch hNil)
      (fun x y _ _ hx hy hNe => by
        cases hx with
        | head => cases hy with | head => exact False.elim (hNe rfl) | tail _ hN => nomatch hN
        | tail _ hN => nomatch hN)
  let sA : CloStmt := .seq (.assign 0 (.add (.var 0) (.lit 5))) (.assign 0 (.add (.var 0) (.lit 5)))
  have hClA : stmtVarsIn [0] sA :=
    ⟨⟨List.Mem.head _, List.Mem.head _, trivial⟩, ⟨List.Mem.head _, List.Mem.head _, trivial⟩⟩
  obtain ⟨_, h', _, hCA, _, _, hIsoB⟩ :=
    distinct_closure_instances_isolated (boundary := 1) sA (.var 0)
      (fun _ hx => hx) (fun _ hx => hx)
      (fun x cid hx hEq => by
        cases hx with
        | head =>
          simp only [cenvA, lookupAssoc, beq_self_nat, ↓reduceIte] at hEq
          injection hEq with hCid; subst hCid; exact Nat.zero_lt_one
        | tail _ hN => nomatch hN)
      (fun x cid hx hEq => by
        cases hx with
        | head =>
          simp only [cenvB, lookupAssoc, beq_self_nat, ↓reduceIte] at hEq
          injection hEq with hCid; subst hCid; exact Nat.le_refl 1
        | tail _ hN => nomatch hN)
      hClA (List.Mem.head _) hSimA hSimB
  refine ⟨h0, h', cenvA, cenvB, by decide, hCA, ?_, ?_⟩
  · have hCheck : evalCellExpr (projectCellEnv [0] cenvA)
        ((evalCellStmt (projectCellEnv [0] cenvA) h0 sA).getD CellHeap.empty) (.var 0) = some 20 := rfl
    rw [hCA] at hCheck
    exact hCheck
  · rw [hIsoB]; rfl

theorem nonvacuous_typed_pure_expr_total :
    ∃ (Γ : TyEnv) (ρ : ValEnv) (e : MirExpr),
      WellTypedExpr [] Γ e .numTy ∧
      isPureAndTrapFree e = true ∧
      EnvTyped Γ ρ ∧
      evalExpr [] 0 ρ [.num 7] e = .ok (.num 5) [.num 7] := by
  let Γ : TyEnv := [(0, .strTy), (1, .arrTy)]
  let ρ : ValEnv := [(0, .str "abc"), (1, .arr [10, 20])]
  let e : MirExpr := .binary .addOp (.strLen (.var 0)) (.arrayLen (.var 1))
  have hWT : WellTypedExpr [] Γ e .numTy :=
    .addOp _ _ (.strLen _ (.var 0 .strTy rfl)) (.arrayLen _ (.var 1 .arrTy rfl))
  have hEnv : EnvTyped Γ ρ := by
    intro x τ hLook
    simp only [Γ, lookupAssoc] at hLook
    cases h0 : (0 == x) with
    | true =>
      rw [h0] at hLook; injection hLook with hT; subst hT
      have hx : 0 = x := LawfulBEq.eq_of_beq h0; subst hx
      exact ⟨.str "abc", rfl, trivial⟩
    | false =>
      rw [h0] at hLook
      cases h1 : (1 == x) with
      | true =>
        rw [h1] at hLook; injection hLook with hT; subst hT
        have hx : 1 = x := LawfulBEq.eq_of_beq h1; subst hx
        exact ⟨.arr [10, 20], rfl, trivial⟩
      | false => rw [h1] at hLook; cases hLook
  exact ⟨Γ, ρ, e, hWT, rfl, hEnv, rfl⟩

theorem nonvacuous_substVars_eval_sound :
    ∃ (params : List VarId) (args : List MirExpr) (ρ : ValEnv) (body : MirExpr),
      isPureAndTrapFree body = true ∧
      allPureAndTrapFree args = true ∧
      mirFreeVarsIn params body ∧
      evalExpr [] 1 ρ [] (substVars (List.zip params args) body) = .ok (.num 5) [] ∧
      evalExpr [] 0 [(0, .num 9), (1, .num 4)] [] body = .ok (.num 5) [] := by
  exact ⟨[0, 1], [.var 1, .var 0], [(0, .num 4), (1, .num 9)],
         .binary .subOp (.var 0) (.var 1),
         rfl, rfl, ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩, rfl, rfl⟩

theorem nonvacuous_inlineInStmt_sound :
    ∃ (fns : FnTable) (itbl : InlineTable) (s : MirStmt),
      ValidInlineTable fns itbl ∧
      evalStmt fns 4 [(0, .num 3)] [] s = .ok (.retV (.num 21)) [.num 21] ∧
      evalStmt fns 4 [(0, .num 3)] [] (inlineInStmt itbl s) = .ok (.retV (.num 21)) [.num 21] ∧
      inlineInStmt itbl s =
        .seq (.letBind 1 (.binary .addOp
                (.binary .mulOp (.binary .addOp (.var 0) (.numLit 1))
                                (.binary .addOp (.var 0) (.numLit 1)))
                (.numLit 5)))
             (.seq (.print (.var 1)) (.ret (.var 1))) := by
  let incFn : FnDef :=
    { params := [10], paramTys := [.numTy], retTy := .numTy
    , body := .ret (.binary .addOp (.var 10) (.numLit 1)) }
  let sqFn : FnDef :=
    { params := [20], paramTys := [.numTy], retTy := .numTy
    , body := .ret (.binary .mulOp (.var 20) (.var 20)) }
  let fiveFn : FnDef :=
    { params := [30], paramTys := [.numTy], retTy := .numTy
    , body := .ret (.numLit 5) }
  let fns : FnTable := [(1, incFn), (2, sqFn), (3, fiveFn)]
  let itbl : InlineTable :=
    [ (1, { params := [10], bodyExpr := .binary .addOp (.var 10) (.numLit 1) })
    , (2, { params := [20], bodyExpr := .binary .mulOp (.var 20) (.var 20) })
    , (3, { params := [30], bodyExpr := .numLit 5 }) ]
  let s : MirStmt :=
    .seq (.letBind 1 (.binary .addOp (.call 2 [.call 1 [.var 0]]) (.call 3 [.var 0])))
         (.seq (.print (.var 1)) (.ret (.var 1)))
  have hValid : ValidInlineTable fns itbl := by
    intro fid spec hLook
    simp only [itbl, lookupInline] at hLook
    cases h1 : (1 == fid) with
    | true =>
      rw [h1] at hLook; injection hLook with hs; subst hs
      have hf : 1 = fid := LawfulBEq.eq_of_beq h1; subst hf
      exact ⟨incFn, rfl, rfl, rfl, rfl, ⟨List.Mem.head _, trivial⟩⟩
    | false =>
      rw [h1] at hLook
      cases h2 : (2 == fid) with
      | true =>
        rw [h2] at hLook; injection hLook with hs; subst hs
        have hf : 2 = fid := LawfulBEq.eq_of_beq h2; subst hf
        exact ⟨sqFn, rfl, rfl, rfl, rfl, ⟨List.Mem.head _, List.Mem.head _⟩⟩
      | false =>
        rw [h2] at hLook
        cases h3 : (3 == fid) with
        | true =>
          rw [h3] at hLook; injection hLook with hs; subst hs
          have hf : 3 = fid := LawfulBEq.eq_of_beq h3; subst hf
          exact ⟨fiveFn, rfl, rfl, rfl, rfl, trivial⟩
        | false => rw [h3] at hLook; cases hLook
  exact ⟨fns, itbl, s, hValid, rfl, rfl, rfl⟩

end FableP1TeamA

#print axioms FableP1TeamA.allocFreshCell_sim
#print axioms FableP1TeamA.closureConvert_expr_sim
#print axioms FableP1TeamA.closureConvert_stmt_sim
#print axioms FableP1TeamA.nested_closure_mutated_param_sim
#print axioms FableP1TeamA.distinct_closure_instances_isolated
#print axioms FableP1TeamA.typed_pure_expr_total_and_trace_preserving
#print axioms FableP1TeamA.substVars_eval_sound
#print axioms FableP1TeamA.inlineInExpr_sound
#print axioms FableP1TeamA.inlineInStmt_sound
#print axioms FableP1TeamA.impure_arg_guard_necessary
#print axioms FableP1TeamA.nonvacuous_allocFreshCell_sim
#print axioms FableP1TeamA.nonvacuous_closureConvert_stmt_sim
#print axioms FableP1TeamA.nonvacuous_nested_closure_mutated_param_sim
#print axioms FableP1TeamA.nonvacuous_distinct_closure_instances_isolated
#print axioms FableP1TeamA.nonvacuous_typed_pure_expr_total
#print axioms FableP1TeamA.nonvacuous_substVars_eval_sound
#print axioms FableP1TeamA.nonvacuous_inlineInStmt_sound
