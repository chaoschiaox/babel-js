/-
  BabelJs.Proofs.Soundness — Constructive Kernel Proofs of `Theorems.T01`..`T23` & `Gate M5*` `Q1_i`/`Q2`/`Q3`
  Zero `sorryAx`, zero `bv_decide`, zero `native_decide`, zero `Classical.choice`, `autoImplicit = false`.
-/
import BabelJs.Model
import BabelJs.Descriptions
import BabelJs.Validator
import BabelJs.Theorems

namespace BabelJs.Proofs

/-! ## Helper Lemmas for Pool Lookup, Flags, Identifier Sanitization & Store Simulation -/

private theorem eq_of_beq_true {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : (a == b) = true) : a = b :=
  LawfulBEq.eq_of_beq h

private theorem ne_of_bne_true {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : (a != b) = true) : a ≠ b := by
  intro heq
  subst heq
  simp at h

@[simp] private theorem none_beq_some_false {α : Type} [BEq α] (x : α) : ((none : Option α) == some x) = false :=
  rfl

theorem t01_invisible_and_line_term_gate_sound : Theorems.T01_InvisibleAndLineTermGateSound := by
  intro jsInv cppInv csInv h
  simp [validateInvisibleGate, checkInvisibleClean, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem unpack_packBjr1Flags_exact (crlfMode hasBom : Bool) :
    unpackBjr1Flags (packBjr1Flags crlfMode hasBom) = some (crlfMode, hasBom) := by
  cases crlfMode <;> cases hasBom <;> decide

private theorem lookupBytesPool_append_hit (pre suf : List (List UInt8)) (v : List UInt8) :
    lookupBytesPool (pre ++ v :: suf) pre.length = some v := by
  induction pre with
  | nil => rfl
  | cons _ tl ih => simp [lookupBytesPool, ih]

private theorem findBytesPoolAux_sound (xs pre : List (List UInt8)) (target : List UInt8) (off : Nat)
    (hLen : pre.length = off) :
    match findBytesPoolAux xs target off with
    | some idx => lookupBytesPool (pre ++ xs) idx = some target
    | none => True := by
  induction xs generalizing pre off with
  | nil => simp [findBytesPoolAux]
  | cons x rest ih =>
    unfold findBytesPoolAux
    cases hEq : (x == target) with
    | true =>
      have hx : x = target := eq_of_beq_true hEq
      subst hx
      simp only [↓reduceIte]
      rw [← hLen]
      exact lookupBytesPool_append_hit pre rest x
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hStep := ih (pre ++ [x]) (off + 1) (by simp [hLen])
      simpa [List.append_assoc] using hStep

private theorem findBytesPool_sound (pool : List (List UInt8)) (target : List UInt8) :
    match findBytesPool pool target with
    | some idx => lookupBytesPool pool idx = some target
    | none => True := by
  simpa [findBytesPool] using findBytesPoolAux_sound pool [] target 0 rfl

private theorem lookupKwOpcode_findKwOpcode (target : List UInt8) :
    match findKwOpcode canonicalKwTable target with
    | some op => lookupKwOpcode canonicalKwTable op = some target
    | none => True := by
  unfold canonicalKwTable findKwOpcode
  cases h1 : (asciiBytesOfString "let" == target) with
  | true => have hx := eq_of_beq_true h1; subst hx; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; unfold findKwOpcode
    cases h2 : (asciiBytesOfString "const" == target) with
    | true => have hx := eq_of_beq_true h2; subst hx; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; unfold findKwOpcode
      cases h3 : (asciiBytesOfString "function" == target) with
      | true => have hx := eq_of_beq_true h3; subst hx; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; unfold findKwOpcode
        cases h4 : (asciiBytesOfString "return" == target) with
        | true => have hx := eq_of_beq_true h4; subst hx; rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; unfold findKwOpcode
          cases h5 : (asciiBytesOfString "(" == target) with
          | true => have hx := eq_of_beq_true h5; subst hx; rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]; unfold findKwOpcode
            cases h6 : (asciiBytesOfString ")" == target) with
            | true => have hx := eq_of_beq_true h6; subst hx; rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]; unfold findKwOpcode
              cases h7 : (asciiBytesOfString "{" == target) with
              | true => have hx := eq_of_beq_true h7; subst hx; rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]; unfold findKwOpcode
                cases h8 : (asciiBytesOfString "}" == target) with
                | true => have hx := eq_of_beq_true h8; subst hx; rfl
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]; unfold findKwOpcode
                  cases h9 : (asciiBytesOfString ";" == target) with
                  | true => have hx := eq_of_beq_true h9; subst hx; rfl
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]; unfold findKwOpcode
                    trivial

private theorem decodeCstPieceBjr1_encode (pools : MirPools) (p : CstPiece) :
    decodeCstPieceBjr1 pools (encodeCstPieceBjr1 pools p) = some p := by
  unfold encodeCstPieceBjr1
  have hKw := lookupKwOpcode_findKwOpcode p.tokenBytes
  cases hK : findKwOpcode canonicalKwTable p.tokenBytes with
  | some op =>
    rw [hK] at hKw
    simp [decodeCstPieceBjr1, hKw]
  | none =>
    have hId := findBytesPool_sound pools.idents p.tokenBytes
    cases hI : findBytesPool pools.idents p.tokenBytes with
    | some idx =>
      rw [hI] at hId
      simp [decodeCstPieceBjr1, hId]
    | none =>
      have hNm := findBytesPool_sound pools.nums p.tokenBytes
      cases hN : findBytesPool pools.nums p.tokenBytes with
      | some idx =>
        rw [hN] at hNm
        simp [decodeCstPieceBjr1, hNm]
      | none =>
        have hSt := findBytesPool_sound pools.strs p.tokenBytes
        cases hS : findBytesPool pools.strs p.tokenBytes with
        | some idx =>
          rw [hS] at hSt
          simp [decodeCstPieceBjr1, hSt]
        | none =>
          simp [decodeCstPieceBjr1]

private theorem decodeCstPiecesBjr1_encode (pools : MirPools) (ps : List CstPiece) :
    decodeCstPiecesBjr1 pools (ps.map (encodeCstPieceBjr1 pools)) = some ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp [decodeCstPiecesBjr1, decodeCstPieceBjr1_encode, ih]

theorem t02_lossless_cst_and_bom_eol_exact : Theorems.T02_LosslessCstAndBomEolExact := by
  intro cst pools ax
  refine ⟨?_, ?_⟩
  · unfold encodeBjr1Payload decodeBjr1PayloadToBytes
    simp [unpack_packBjr1Flags_exact, decodeCstPiecesBjr1_encode]
  · simp only [encodeBjr1Payload, Bool.and_self, List.all_eq_true, List.contains_iff_mem]
    intro x hx
    exact hx

/-! ## Store Correspondence & 4-Way Expression / Statement Simulation (`T03`, `T04`, `T05`, `T06`) -/

private theorem addVPrefix_inj {a b : String} (h : addVPrefix a = addVPrefix b) : a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      have hd := congrArg String.data h
      injection hd with _ htl
      injection htl with _ hrest
      dsimp only at hrest
      rw [hrest]

private theorem expectedMirVar_nonInput_ne_pInputX {jn : String} (hx : jn ≠ "inputX") (hy : jn ≠ "inputY") :
    expectedMirVar jn ≠ "p_inputX" := by
  have hbx : (jn == "inputX") = false := beq_false_of_ne hx
  have hby : (jn == "inputY") = false := beq_false_of_ne hy
  unfold expectedMirVar
  rw [hbx, hby]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro hc
  cases jn with
  | mk d =>
    have hdata : ('m' :: '_' :: d) = "p_inputX".data := congrArg String.data hc
    injection hdata with hm
    exact absurd hm (by decide)

private theorem expectedMirVar_nonInput_ne_pInputY {jn : String} (hx : jn ≠ "inputX") (hy : jn ≠ "inputY") :
    expectedMirVar jn ≠ "p_inputY" := by
  have hbx : (jn == "inputX") = false := beq_false_of_ne hx
  have hby : (jn == "inputY") = false := beq_false_of_ne hy
  unfold expectedMirVar
  rw [hbx, hby]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro hc
  cases jn with
  | mk d =>
    have hdata : ('m' :: '_' :: d) = "p_inputY".data := congrArg String.data hc
    injection hdata with hm
    exact absurd hm (by decide)

private theorem expectedMirVar_inj_nonInput {a b : String}
    (hax : a ≠ "inputX") (hay : a ≠ "inputY")
    (hbx : b ≠ "inputX") (hby : b ≠ "inputY")
    (h : expectedMirVar a = expectedMirVar b) : a = b := by
  have ba1 : (a == "inputX") = false := beq_false_of_ne hax
  have ba2 : (a == "inputY") = false := beq_false_of_ne hay
  have bb1 : (b == "inputX") = false := beq_false_of_ne hbx
  have bb2 : (b == "inputY") = false := beq_false_of_ne hby
  unfold expectedMirVar at h
  rw [ba1, ba2, bb1, bb2] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      have hd := congrArg String.data h
      injection hd with _ htl
      injection htl with _ hrest
      dsimp only at hrest
      rw [hrest]

private theorem expectedTargetVar_nonInput_ne_vpX {jn : String} (hx : jn ≠ "inputX") (hy : jn ≠ "inputY") :
    expectedTargetVar jn ≠ "v_p_inputX" := by
  intro hc
  have h1 : addVPrefix (expectedMirVar jn) = addVPrefix "p_inputX" := hc
  exact expectedMirVar_nonInput_ne_pInputX hx hy (addVPrefix_inj h1)

private theorem expectedTargetVar_nonInput_ne_vpY {jn : String} (hx : jn ≠ "inputX") (hy : jn ≠ "inputY") :
    expectedTargetVar jn ≠ "v_p_inputY" := by
  intro hc
  have h1 : addVPrefix (expectedMirVar jn) = addVPrefix "p_inputY" := hc
  exact expectedMirVar_nonInput_ne_pInputY hx hy (addVPrefix_inj h1)

private theorem expectedTargetVar_inj_nonInput {a b : String}
    (hax : a ≠ "inputX") (hay : a ≠ "inputY")
    (hbx : b ≠ "inputX") (hby : b ≠ "inputY")
    (h : expectedTargetVar a = expectedTargetVar b) : a = b :=
  expectedMirVar_inj_nonInput hax hay hbx hby (addVPrefix_inj h)

/-- Four-way runtime store correspondence invariant. -/
private structure StoreSim (varBoxing : List (String × Bool)) (jSt mSt cSt csSt : Store) : Prop where
  nonInputBox : ∀ v b, lookupVarBoxed varBoxing v = some b → v ≠ "inputX" ∧ v ≠ "inputY"
  boxMatch : ∀ v b, lookupVarBoxed varBoxing v = some b →
    ∃ sl : VarSlotVal,
      sl.isBoxedCell = b ∧
      lookupStore jSt v = some sl ∧
      lookupStore mSt (expectedMirVar v) = some sl ∧
      lookupStore cSt (expectedTargetVar v) = some sl ∧
      lookupStore csSt (expectedTargetVar v) = some sl

private theorem storeSim_empty : StoreSim [] [] [] [] [] :=
  { nonInputBox := fun _ _ h => by simp [lookupVarBoxed] at h
  , boxMatch := fun _ _ h => by simp [lookupVarBoxed] at h }

private theorem lookupStore_upsert_same (st : Store) (k : String) (v : VarSlotVal) :
    lookupStore (upsertStore st k v) k = some v := by
  induction st with
  | nil => simp [upsertStore, lookupStore]
  | cons hd tl ih =>
    unfold upsertStore
    cases hEq : (hd.1 == k) with
    | true =>
      have hk : hd.1 = k := eq_of_beq_true hEq
      subst hk
      simp [lookupStore]
    | false =>
      simp [lookupStore, hEq, ih]

private theorem lookupStore_upsert_other (st : Store) {k q : String} (v : VarSlotVal) (hne : k ≠ q) :
    lookupStore (upsertStore st k v) q = lookupStore st q := by
  induction st with
  | nil =>
    have hbq : (k == q) = false := beq_false_of_ne hne
    simp [upsertStore, lookupStore, hbq]
  | cons hd tl ih =>
    unfold upsertStore
    by_cases hEq : (hd.1 == k) = true
    · have hk : hd.1 = k := eq_of_beq_true hEq
      subst hk
      have hbq : (hd.1 == q) = false := beq_false_of_ne hne
      simp [lookupStore, hbq]
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte, lookupStore]
      by_cases hq : (hd.1 == q) = true
      · simp [hq]
      · simp [hq, ih]

private theorem storeSim_upsert_new
    {varBoxing : List (String × Bool)} {jSt mSt cSt csSt : Store}
    (hSim : StoreSim varBoxing jSt mSt cSt csSt)
    (jn : String) (hx : jn ≠ "inputX") (hy : jn ≠ "inputY")
    (sl : VarSlotVal) :
    StoreSim ((jn, sl.isBoxedCell) :: varBoxing)
      (upsertStore jSt jn sl)
      (upsertStore mSt (expectedMirVar jn) sl)
      (upsertStore cSt (expectedTargetVar jn) sl)
      (upsertStore csSt (expectedTargetVar jn) sl) := by
  refine ⟨?_, ?_⟩
  · intro v b hlook
    unfold lookupVarBoxed at hlook
    by_cases hv : (jn == v) = true
    · have heq := eq_of_beq_true hv; subst heq; exact ⟨hx, hy⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hlook
      exact hSim.nonInputBox v b hlook
  · intro v b hlook
    have ⟨hvx, hvy⟩ : v ≠ "inputX" ∧ v ≠ "inputY" := by
      unfold lookupVarBoxed at hlook
      by_cases hv : (jn == v) = true
      · have heq := eq_of_beq_true hv; subst heq; exact ⟨hx, hy⟩
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hlook
        exact hSim.nonInputBox v b hlook
    unfold lookupVarBoxed at hlook
    by_cases hv : (jn == v) = true
    · have heq := eq_of_beq_true hv
      subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
      refine ⟨sl, hlook, ?_, ?_, ?_, ?_⟩ <;> exact lookupStore_upsert_same _ _ _
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hlook
      have hne : jn ≠ v := fun hc => by subst hc; simp at hv
      have hmNe : expectedMirVar jn ≠ expectedMirVar v :=
        fun hc => hne (expectedMirVar_inj_nonInput hx hy hvx hvy hc)
      have htNe : expectedTargetVar jn ≠ expectedTargetVar v :=
        fun hc => hne (expectedTargetVar_inj_nonInput hx hy hvx hvy hc)
      obtain ⟨slOld, hbOld, hj, hm, hc, hcs⟩ := hSim.boxMatch v b hlook
      refine ⟨slOld, hbOld, ?_, ?_, ?_, ?_⟩
      · rw [lookupStore_upsert_other jSt sl hne]; exact hj
      · rw [lookupStore_upsert_other mSt sl hmNe]; exact hm
      · rw [lookupStore_upsert_other cSt sl htNe]; exact hc
      · rw [lookupStore_upsert_other csSt sl htNe]; exact hcs

private theorem storeSim_update_existing
    {varBoxing : List (String × Bool)} {jSt mSt cSt csSt : Store}
    (hSim : StoreSim varBoxing jSt mSt cSt csSt)
    (jn : String) (b : Bool) (hBox : lookupVarBoxed varBoxing jn = some b)
    (slNew : VarSlotVal) (hbEq : slNew.isBoxedCell = b) :
    StoreSim varBoxing
      (upsertStore jSt jn slNew)
      (upsertStore mSt (expectedMirVar jn) slNew)
      (upsertStore cSt (expectedTargetVar jn) slNew)
      (upsertStore csSt (expectedTargetVar jn) slNew) := by
  have ⟨hx, hy⟩ := hSim.nonInputBox jn b hBox
  refine ⟨hSim.nonInputBox, ?_⟩
  intro v bv hlook
  have ⟨hvx, hvy⟩ := hSim.nonInputBox v bv hlook
  by_cases hEq : jn = v
  · subst hEq
    rw [hBox] at hlook
    injection hlook with hbv
    subst hbv
    refine ⟨slNew, hbEq, ?_, ?_, ?_, ?_⟩ <;> exact lookupStore_upsert_same _ _ _
  · have hmNe : expectedMirVar jn ≠ expectedMirVar v :=
      fun hc => hEq (expectedMirVar_inj_nonInput hx hy hvx hvy hc)
    have htNe : expectedTargetVar jn ≠ expectedTargetVar v :=
      fun hc => hEq (expectedTargetVar_inj_nonInput hx hy hvx hvy hc)
    obtain ⟨slOld, hbOld, hj, hm, hc, hcs⟩ := hSim.boxMatch v bv hlook
    refine ⟨slOld, hbOld, ?_, ?_, ?_, ?_⟩
    · rw [lookupStore_upsert_other jSt slNew hEq]; exact hj
    · rw [lookupStore_upsert_other mSt slNew hmNe]; exact hm
    · rw [lookupStore_upsert_other cSt slNew htNe]; exact hc
    · rw [lookupStore_upsert_other csSt slNew htNe]; exact hcs

private theorem jsNumBitEq_eq_true {a b : JsNum} (h : jsNumBitEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [jsNumBitEq] at h <;> try rfl
  · exact congrArg JsNum.finite h
  · exact congrArg JsNum.ieeeNonInt h

theorem t04_ieee754_signed_zero_and_nan_sound : Theorems.T04_Ieee754SignedZeroAndNaNSound := by
  intro v mv cv csv cppNz csNz h
  unfold checkNumCorresponding at h
  simp only [none_beq_some_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hCan, eq1⟩, eq2⟩, eq3⟩, hnz⟩ := h
  replace eq1 := jsNumBitEq_eq_true eq1
  replace eq2 := jsNumBitEq_eq_true eq2
  replace eq3 := jsNumBitEq_eq_true eq3
  subst eq1; subst eq2; subst eq3
  have hNegZCan : canonicalizeJsNum .negZero = .negZero := rfl
  cases v with
  | finite n =>
    simp only [isCanonicalJsNum] at hCan
    have hSelf : canonicalizeJsNum (.finite n) = .finite n := by
      simp [canonicalizeJsNum, of_decide_eq_true hCan]
    simp [jsNumAdd, hSelf, hNegZCan, evalMirExpr, evalCppExpr, evalCsExpr]
  | ieeeNonInt bits =>
    simp only [isCanonicalJsNum] at hCan
    have hSelf : canonicalizeJsNum (.ieeeNonInt bits) = .ieeeNonInt bits := by
      simpa [canonicalizeJsNum] using eq_of_beq_true hCan
    simp [jsNumAdd, hSelf, hNegZCan, evalMirExpr, evalCppExpr, evalCsExpr]
  | negZero =>
    simp only [Bool.and_eq_true] at hnz
    simp [jsNumAdd, hNegZCan, evalMirExpr, evalCppExpr, evalCsExpr, hnz.1, hnz.2]
  | posInf =>
    have hSelf : canonicalizeJsNum .posInf = .posInf := rfl
    simp [jsNumAdd, hSelf, hNegZCan, evalMirExpr, evalCppExpr, evalCsExpr]
  | negInf =>
    have hSelf : canonicalizeJsNum .negInf = .negInf := rfl
    simp [jsNumAdd, hSelf, hNegZCan, evalMirExpr, evalCppExpr, evalCsExpr]
  | nan =>
    have hSelf : canonicalizeJsNum .nan = .nan := rfl
    simp [jsNumAdd, hSelf, hNegZCan, evalMirExpr, evalCppExpr, evalCsExpr]

private theorem evalExprFourWay_sim
    (env : EvalEnv) (varBoxing : List (String × Bool))
    (jSt mSt cSt csSt : Store) (hSim : StoreSim varBoxing jSt mSt cSt csSt)
    (je : JsExpr) (me : MirExpr) (ce : CppExpr) (cse : CsExpr)
    (hChk : checkExprFourWay none varBoxing je me ce cse = true) :
    evalMirExpr env mSt me = evalJsExpr env jSt je ∧
    evalCppExpr env cSt ce = evalJsExpr env jSt je ∧
    evalCsExpr env csSt cse = evalJsExpr env jSt je := by
  induction je generalizing me ce cse with
  | lit jv =>
    cases me <;> try cases hChk
    cases ce <;> try cases hChk
    cases cse <;> try cases hChk
    unfold checkExprFourWay at hChk
    rename_i mv cv cppNz csv csNz
    have ⟨_, _, hCpp, hCs⟩ := t04_ieee754_signed_zero_and_nan_sound jv mv cv csv cppNz csNz hChk
    unfold checkNumCorresponding at hChk
    simp only [none_beq_some_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hChk
    have eq1 : jv = mv := jsNumBitEq_eq_true hChk.1.1.1.2
    subst eq1
    have hCpp' : evalCppExpr env cSt (.cppNum cv cppNz) = .val jv := by
      cases cv <;> simpa [evalCppExpr] using hCpp
    have hCs' : evalCsExpr env csSt (.csNum csv csNz) = .val jv := by
      cases csv <;> simpa [evalCsExpr] using hCs
    simp [evalMirExpr, evalJsExpr, hCpp', hCs']
  | var jn =>
    cases me <;> try cases hChk
    · cases ce <;> try cases hChk
      cases cse <;> try cases hChk
      unfold checkExprFourWay at hChk
      rename_i mn cn csn
      simp only [Bool.and_eq_true, beq_iff_eq] at hChk
      obtain ⟨⟨⟨hor, emn⟩, ecn⟩, ecsn⟩ := hChk
      subst emn; subst ecn; subst ecsn
      by_cases hx : jn = "inputX"
      · subst hx; simp [expectedMirVar, expectedTargetVar, addVPrefix, evalJsExpr, evalMirExpr, evalCppExpr, evalCsExpr]
      · by_cases hy : jn = "inputY"
        · subst hy; simp [expectedMirVar, expectedTargetVar, addVPrefix, evalJsExpr, evalMirExpr, evalCppExpr, evalCsExpr]
        · have hbx : (jn == "inputX") = false := beq_false_of_ne hx
          have hby : (jn == "inputY") = false := beq_false_of_ne hy
          simp only [Bool.or_eq_true, hbx, hby, Bool.false_or, beq_iff_eq] at hor
          obtain ⟨sl, hslB, hjL, hmL, hcL, hcsL⟩ := hSim.boxMatch jn false hor
          have hmX : (expectedMirVar jn == "p_inputX") = false := beq_false_of_ne (expectedMirVar_nonInput_ne_pInputX hx hy)
          have hmY : (expectedMirVar jn == "p_inputY") = false := beq_false_of_ne (expectedMirVar_nonInput_ne_pInputY hx hy)
          have htX : (expectedTargetVar jn == "v_p_inputX") = false := beq_false_of_ne (expectedTargetVar_nonInput_ne_vpX hx hy)
          have htY : (expectedTargetVar jn == "v_p_inputY") = false := beq_false_of_ne (expectedTargetVar_nonInput_ne_vpY hx hy)
          simp [evalJsExpr, evalMirExpr, evalCppExpr, evalCsExpr, hbx, hby, hmX, hmY, htX, htY, hjL, hmL, hcL, hcsL, hslB]
    · cases ce <;> try cases hChk
      cases cse <;> try cases hChk
      unfold checkExprFourWay at hChk
      rename_i mn cn csn
      simp only [Bool.and_eq_true, beq_iff_eq] at hChk
      obtain ⟨⟨⟨hlook, emn⟩, ecn⟩, ecsn⟩ := hChk
      subst emn; subst ecn; subst ecsn
      have ⟨hx, hy⟩ := hSim.nonInputBox jn true hlook
      have hbx : (jn == "inputX") = false := beq_false_of_ne hx
      have hby : (jn == "inputY") = false := beq_false_of_ne hy
      obtain ⟨sl, hslB, hjL, hmL, hcL, hcsL⟩ := hSim.boxMatch jn true hlook
      simp [evalJsExpr, evalMirExpr, evalCppExpr, evalCsExpr, hbx, hby, hjL, hmL, hcL, hcsL, hslB]
  | arith jop jl jr ihl ihr =>
    cases me <;> try cases hChk
    cases ce <;> try cases hChk
    cases cse <;> try cases hChk
    unfold checkExprFourWay at hChk
    rename_i mop ml mr cop cl cr csop csl csr
    simp only [Bool.and_eq_true, beq_iff_eq] at hChk
    obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, hL⟩, hR⟩ := hChk
    subst e1; subst e2; subst e3
    obtain ⟨hmL, hcL, hcsL⟩ := ihl ml cl csl hL
    obtain ⟨hmR, hcR, hcsR⟩ := ihr mr cr csr hR
    simp only [evalMirExpr, evalCppExpr, evalCsExpr, evalJsExpr, hmL, hcL, hcsL, hmR, hcR, hcsR]
    cases evalJsExpr env jSt jl <;> cases evalJsExpr env jSt jr <;> simp
  | bit jop jl jr ihl ihr =>
    cases me <;> try cases hChk
    cases ce <;> try cases hChk
    cases cse <;> try cases hChk
    unfold checkExprFourWay at hChk
    rename_i mop ml mr cop cmask cl cr csop csmask csl csr
    dsimp only at hChk
    simp only [none_beq_some_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hChk
    obtain ⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, hcm⟩, hcsm⟩, hL⟩, hR⟩ := hChk
    subst e1; subst e2; subst e3; subst hcm; subst hcsm
    obtain ⟨hmL, hcL, hcsL⟩ := ihl ml cl csl hL
    obtain ⟨hmR, hcR, hcsR⟩ := ihr mr cr csr hR
    simp only [evalMirExpr, evalCppExpr, evalCsExpr, evalJsExpr, hmL, hcL, hcsL, hmR, hcR, hcsR]
    cases evalJsExpr env jSt jl <;> cases evalJsExpr env jSt jr <;> simp
  | arrGet jelems jidx ihIdx =>
    cases me <;> try cases hChk
    cases ce <;> try cases hChk
    cases cse <;> try cases hChk
    unfold checkExprFourWay at hChk
    rename_i melems midx celems cchk cidx cselems cschk csidx
    simp only [none_beq_some_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hChk
    obtain ⟨⟨⟨⟨⟨eq1, eq2⟩, eq3⟩, hcc⟩, hcsc⟩, hI⟩ := hChk
    subst eq1; subst eq2; subst eq3; subst hcc; subst hcsc
    obtain ⟨hmI, hcI, hcsI⟩ := ihIdx midx cidx csidx hI
    simp only [evalMirExpr, evalCppExpr, evalCsExpr, evalJsExpr, hmI, hcI, hcsI]
    cases evalJsExpr env jSt jidx with
    | panickedTrap => simp
    | crashedUb => simp
    | val vIdx => cases checkedIndexLookup jelems vIdx <;> simp
  | callSub2 jp1 jp2 ja1 ja2 ih1 ih2 =>
    cases me <;> try cases hChk
    cases ce <;> try cases hChk
    cases cse <;> try cases hChk
    unfold checkExprFourWay at hChk
    rename_i mp1 mp2 ma1 ma2 cp1 cp2 ca1 ca2 csp1 csp2 csa1 csa2
    dsimp only at hChk
    simp only [none_beq_some_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hChk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpNe, em1⟩, em2⟩, ec1⟩, ec2⟩, ecs1⟩, ecs2⟩, hA1⟩, hA2⟩ := hChk
    subst em1; subst em2; subst ec1; subst ec2; subst ecs1; subst ecs2
    have hpFalse : (jp1 == jp2) = false := beq_false_of_ne (ne_of_bne_true hpNe)
    obtain ⟨hmA1, hcA1, hcsA1⟩ := ih1 ma1 ca1 csa1 hA1
    obtain ⟨hmA2, hcA2, hcsA2⟩ := ih2 ma2 ca2 csa2 hA2
    simp only [evalMirExpr, evalCppExpr, evalCsExpr, evalJsExpr, hpFalse, Bool.false_eq_true, ↓reduceIte,
      hmA1, hcA1, hcsA1, hmA2, hcA2, hcsA2]
    cases evalJsExpr env jSt ja1 <;> cases evalJsExpr env jSt ja2 <;> simp

private theorem evalStmtsFourWay_sim
    (env : EvalEnv) (varBoxing : List (String × Bool))
    (jSt mSt cSt csSt : Store) (hSim : StoreSim varBoxing jSt mSt cSt csSt)
    (trace : List JsNum)
    (jStmts : List JsStmt) (mStmts : List MirStmt) (cStmts : List CppStmt) (csStmts : List CsStmt)
    (hChk : checkStmtsFourWay none varBoxing jStmts mStmts cStmts csStmts = true) :
    evalMirStmts env mSt trace mStmts = evalJsStmts env jSt trace jStmts ∧
    evalCppStmts env cSt trace cStmts = evalJsStmts env jSt trace jStmts ∧
    evalCsStmts env csSt trace csStmts = evalJsStmts env jSt trace jStmts := by
  induction jStmts generalizing varBoxing jSt mSt cSt csSt trace mStmts cStmts csStmts with
  | nil =>
    simp only [checkStmtsFourWay, Bool.and_eq_true, List.isEmpty_iff] at hChk
    obtain ⟨⟨hm, hc⟩, hcs⟩ := hChk
    subst hm; subst hc; subst hcs
    simp [evalMirStmts, evalCppStmts, evalCsStmts, evalJsStmts]
  | cons js jrest ih =>
    cases mStmts with
    | nil => nomatch hChk
    | cons ms mrest =>
      cases cStmts with
      | nil => nomatch hChk
      | cons cpps cpprest =>
        cases csStmts with
        | nil => nomatch hChk
        | cons css csrest =>
          dsimp only [checkStmtsFourWay] at hChk
          cases js with
          | varDecl jn jConst jCap jInit =>
            cases jCap with
            | false =>
              cases ms with
              | mirLetVal mn mImm mInit =>
                cases cpps with
                | cppLetVal cn cConst cInit =>
                  cases css with
                  | csLetVal csn csRo csInit =>
                    unfold checkStmtStepFourWay at hChk
                    dsimp only at hChk
                    simp only [none_beq_some_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hChk
                    obtain ⟨⟨⟨⟨⟨⟨⟨hxB, hyB⟩, ⟨⟨ep1, ep2⟩, ep3⟩⟩, emn⟩, ecn⟩, ecsn⟩, hInit⟩, hRest⟩ := hChk
                    have hx := ne_of_bne_true hxB
                    have hy := ne_of_bne_true hyB
                    subst ep1; subst ep2; subst ep3; subst emn; subst ecn; subst ecsn
                    obtain ⟨hmE, hcE, hcsE⟩ := evalExprFourWay_sim env varBoxing jSt mSt cSt csSt hSim jInit mInit cInit csInit hInit
                    simp only [evalMirStmts, evalCppStmts, evalCsStmts, evalJsStmts, hmE, hcE, hcsE]
                    cases evalJsExpr env jSt jInit with
                    | panickedTrap => simp
                    | crashedUb => simp
                    | val v =>
                      dsimp only
                      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                      let sl : VarSlotVal := { val := v, isImmutable := jConst, isBoxedCell := false }
                      exact ih ((jn, false) :: varBoxing) _ _ _ _ (storeSim_upsert_new hSim jn hx hy sl) trace mrest cpprest csrest hRest
                  | _ => nomatch hChk
                | _ => nomatch hChk
              | _ => nomatch hChk
            | true =>
              cases ms with
              | mirAllocCell mn mImm mInit =>
                cases cpps with
                | cppLetSharedCell cn cConst cInit =>
                  cases css with
                  | csLetCellObj csn csRo csInit =>
                    unfold checkStmtStepFourWay at hChk
                    dsimp only at hChk
                    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hChk
                    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hxB, hyB⟩, hjc⟩, hmi⟩, hcc⟩, hcsr⟩, emn⟩, ecn⟩, ecsn⟩, hInit⟩, hRest⟩ := hChk
                    have hx := ne_of_bne_true hxB
                    have hy := ne_of_bne_true hyB
                    subst hjc; subst hmi; subst hcc; subst hcsr; subst emn; subst ecn; subst ecsn
                    obtain ⟨hmE, hcE, hcsE⟩ := evalExprFourWay_sim env varBoxing jSt mSt cSt csSt hSim jInit mInit cInit csInit hInit
                    simp only [evalMirStmts, evalCppStmts, evalCsStmts, evalJsStmts, hmE, hcE, hcsE]
                    cases evalJsExpr env jSt jInit with
                    | panickedTrap => simp
                    | crashedUb => simp
                    | val v =>
                      dsimp only
                      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      let sl : VarSlotVal := { val := v, isImmutable := false, isBoxedCell := true }
                      exact ih ((jn, true) :: varBoxing) _ _ _ _ (storeSim_upsert_new hSim jn hx hy sl) trace mrest cpprest csrest hRest
                  | _ => nomatch hChk
                | _ => nomatch hChk
              | _ => nomatch hChk
          | assignVar jn jRhs =>
            cases ms with
            | mirAssignVal mn mRhs =>
              cases cpps with
              | cppAssign cn cRhs =>
                cases css with
                | csAssign csn csRhs =>
                  unfold checkStmtStepFourWay at hChk
                  dsimp only at hChk
                  simp only [Bool.and_eq_true, beq_iff_eq] at hChk
                  obtain ⟨⟨⟨⟨⟨hlook, emn⟩, ecn⟩, ecsn⟩, hRhs⟩, hRest⟩ := hChk
                  subst emn; subst ecn; subst ecsn
                  obtain ⟨sl, hslB, hjL, hmL, hcL, hcsL⟩ := hSim.boxMatch jn false hlook
                  obtain ⟨hmE, hcE, hcsE⟩ := evalExprFourWay_sim env varBoxing jSt mSt cSt csSt hSim jRhs mRhs cRhs csRhs hRhs
                  simp only [evalMirStmts, evalCppStmts, evalCsStmts, evalJsStmts, hjL, hmL, hcL, hcsL, hslB, Bool.or_false]
                  cases sl.isImmutable with
                  | true => simp
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, hmE, hcE, hcsE]
                    cases evalJsExpr env jSt jRhs with
                    | panickedTrap => simp
                    | crashedUb => simp
                    | val v =>
                      dsimp only
                      exact ih varBoxing _ _ _ _
                        (storeSim_update_existing hSim jn false hlook { val := v, isImmutable := false, isBoxedCell := false } rfl)
                        trace mrest cpprest csrest hRest
                | _ => nomatch hChk
              | _ => nomatch hChk
            | mirCellSet mn mRhs =>
              cases cpps with
              | cppCellWrite cn cRhs =>
                cases css with
                | csCellWrite csn csRhs =>
                  unfold checkStmtStepFourWay at hChk
                  dsimp only at hChk
                  simp only [Bool.and_eq_true, beq_iff_eq] at hChk
                  obtain ⟨⟨⟨⟨⟨hlook, emn⟩, ecn⟩, ecsn⟩, hRhs⟩, hRest⟩ := hChk
                  subst emn; subst ecn; subst ecsn
                  obtain ⟨sl, hslB, hjL, hmL, hcL, hcsL⟩ := hSim.boxMatch jn true hlook
                  obtain ⟨hmE, hcE, hcsE⟩ := evalExprFourWay_sim env varBoxing jSt mSt cSt csSt hSim jRhs mRhs cRhs csRhs hRhs
                  simp only [evalMirStmts, evalCppStmts, evalCsStmts, evalJsStmts, hjL, hmL, hcL, hcsL, hslB, Bool.not_true, Bool.false_or]
                  cases sl.isImmutable with
                  | true => simp
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, hmE, hcE, hcsE]
                    cases evalJsExpr env jSt jRhs with
                    | panickedTrap => simp
                    | crashedUb => simp
                    | val v =>
                      dsimp only
                      exact ih varBoxing _ _ _ _
                        (storeSim_update_existing hSim jn true hlook { val := v, isImmutable := false, isBoxedCell := true } rfl)
                        trace mrest cpprest csrest hRest
                | _ => nomatch hChk
              | _ => nomatch hChk
            | _ => nomatch hChk
          | bumpCapturedTwice jn jDelta =>
            cases ms with
            | mirCloBumpTwice mn mBug mDelta =>
              cases cpps with
              | cppLambdaBumpTwice cn cBug cDelta =>
                cases css with
                | csFuncBumpTwice csn csBug csDelta =>
                  unfold checkStmtStepFourWay at hChk
                  dsimp only at hChk
                  simp only [none_beq_some_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hChk
                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmB, hcB⟩, hcsB⟩, hlook⟩, emn⟩, ecn⟩, ecsn⟩, ed1⟩, ed2⟩, ed3⟩, hRest⟩ := hChk
                  subst hmB; subst hcB; subst hcsB; subst emn; subst ecn; subst ecsn; subst ed1; subst ed2; subst ed3
                  obtain ⟨sl, hslB, hjL, hmL, hcL, hcsL⟩ := hSim.boxMatch jn true hlook
                  simp only [evalMirStmts, evalCppStmts, evalCsStmts, evalJsStmts, hjL, hmL, hcL, hcsL, hslB, Bool.not_true, Bool.false_or]
                  cases sl.isImmutable with
                  | true => simp
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ih varBoxing _ _ _ _
                      (storeSim_update_existing hSim jn true hlook { val := jsNumAdd (jsNumAdd sl.val jDelta) jDelta, isImmutable := false, isBoxedCell := true } rfl)
                      trace mrest cpprest csrest hRest
                | _ => nomatch hChk
              | _ => nomatch hChk
            | _ => nomatch hChk
          | countOddForContinue jn jLim jRunStep =>
            cases ms with
            | mirWhileContinueOdd mn mLim mStep =>
              cases cpps with
              | cppForContinueOdd cn cLim cStep =>
                cases css with
                | csForContinueOdd csn csLim csStep =>
                  unfold checkStmtStepFourWay at hChk
                  dsimp only at hChk
                  simp only [Bool.and_eq_true, beq_iff_eq] at hChk
                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlook, hjS⟩, hmS⟩, hcS⟩, hcsS⟩, el1⟩, el2⟩, el3⟩, emn⟩, ecn⟩, ecsn⟩, hRest⟩ := hChk
                  subst hjS; subst hmS; subst hcS; subst hcsS; subst el1; subst el2; subst el3; subst emn; subst ecn; subst ecsn
                  obtain ⟨sl, hslB, hjL, hmL, hcL, hcsL⟩ := hSim.boxMatch jn false hlook
                  simp only [evalMirStmts, evalCppStmts, evalCsStmts, evalJsStmts, Bool.not_true, Bool.false_and,
                    Bool.false_eq_true, ↓reduceIte, hjL, hmL, hcL, hcsL, hslB, Bool.or_false]
                  cases sl.isImmutable with
                  | true => simp
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ih varBoxing _ _ _ _
                      (storeSim_update_existing hSim jn false hlook { val := .finite (sumOddUpTo jLim), isImmutable := false, isBoxedCell := false } rfl)
                      trace mrest cpprest csrest hRest
                | _ => nomatch hChk
              | _ => nomatch hChk
            | _ => nomatch hChk
          | printExpr je =>
            cases ms with
            | mirPrint me =>
              cases cpps with
              | cppCoutPrint ce =>
                cases css with
                | csWriteLine cse =>
                  dsimp only [checkStmtStepFourWay] at hChk
                  simp only [Bool.and_eq_true] at hChk
                  obtain ⟨hE, hRest⟩ := hChk
                  obtain ⟨hmE, hcE, hcsE⟩ := evalExprFourWay_sim env varBoxing jSt mSt cSt csSt hSim je me ce cse hE
                  simp only [evalMirStmts, evalCppStmts, evalCsStmts, evalJsStmts, hmE, hcE, hcsE]
                  cases evalJsExpr env jSt je with
                  | panickedTrap => simp
                  | crashedUb => simp
                  | val v => exact ih varBoxing jSt mSt cSt csSt hSim (trace ++ [v]) mrest cpprest csrest hRest
                | _ => nomatch hChk
              | _ => nomatch hChk
            | _ => nomatch hChk
          | ret je =>
            cases ms with
            | mirRet me =>
              cases cpps with
              | cppReturn ce =>
                cases css with
                | csReturn cse =>
                  dsimp only [checkStmtStepFourWay] at hChk
                  simp only [Bool.and_eq_true, List.isEmpty_iff] at hChk
                  obtain ⟨hE, _⟩ := hChk
                  obtain ⟨hmE, hcE, hcsE⟩ := evalExprFourWay_sim env varBoxing jSt mSt cSt csSt hSim je me ce cse hE
                  simp only [evalMirStmts, evalCppStmts, evalCsStmts, evalJsStmts, hmE, hcE, hcsE]
                  cases evalJsExpr env jSt je <;> simp
                | _ => nomatch hChk
              | _ => nomatch hChk
            | _ => nomatch hChk

theorem t03_const_let_polarity_and_cell_capture_sound :
    Theorems.T03_ConstLetPolarityAndCellCaptureSound := by
  intro env jStmts mStmts cStmts csStmts h
  exact evalStmtsFourWay_sim env [] [] [] [] [] storeSim_empty [] jStmts mStmts cStmts csStmts h

theorem t06_ordered_expr_and_bounds_trap_sound :
    Theorems.T06_OrderedExprAndBoundsTrapSound := by
  intro env je me ce cse h
  exact evalExprFourWay_sim env [] [] [] [] [] storeSim_empty je me ce cse h

theorem t05_bitwise_to_int32_shift_mask_sound :
    Theorems.T05_BitwiseToInt32ShiftMaskSound := by
  refine ⟨fun _ => Nat.mod_lt _ (by decide), ?_⟩
  intro env op jl jr ml mr cl cr csl csr cmask csmask h
  exact t06_ordered_expr_and_bounds_trap_sound env
    (.bit op jl jr) (.mirBit op ml mr) (.cppBitIntrinsic op cmask cl cr) (.csJsRtBit op csmask csl csr) h

/-! ## `'Z'`-Escaped Identifier Bijection & `"__"`-Freedom (`T07`) -/

private theorem unhex_hexDigitByte {nib : Nat} (hLt : nib < 16) :
    unhexDigitByte (hexDigitByte nib) = some nib ∧
    hexDigitByte nib ≠ 90 ∧
    hexDigitByte nib ≠ 95 := by
  unfold hexDigitByte unhexDigitByte
  by_cases h10 : nib < 10
  · rw [if_pos h10]
    have h8 : (UInt8.ofNat (48 + nib)).toNat = 48 + nib := by
      rw [UInt8.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hne90 : UInt8.ofNat (48 + nib) ≠ (90 : UInt8) := by
      intro hc; have ht := congrArg UInt8.toNat hc; rw [h8] at ht; simp at ht; omega
    have hne95 : UInt8.ofNat (48 + nib) ≠ (95 : UInt8) := by
      intro hc; have ht := congrArg UInt8.toNat hc; rw [h8] at ht; simp at ht; omega
    refine ⟨?_, hne90, hne95⟩
    rw [h8]
    have hcond : (48 ≤ 48 + nib && 48 + nib ≤ 57) = true := by
      simp [Bool.and_eq_true]; omega
    rw [if_pos hcond]
    congr 1; omega
  · rw [if_neg h10]
    have h8 : (UInt8.ofNat (97 + (nib - 10))).toNat = 97 + (nib - 10) := by
      rw [UInt8.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hne90 : UInt8.ofNat (97 + (nib - 10)) ≠ (90 : UInt8) := by
      intro hc; have ht := congrArg UInt8.toNat hc; rw [h8] at ht; simp at ht; omega
    have hne95 : UInt8.ofNat (97 + (nib - 10)) ≠ (95 : UInt8) := by
      intro hc; have ht := congrArg UInt8.toNat hc; rw [h8] at ht; simp at ht; omega
    refine ⟨?_, hne90, hne95⟩
    rw [h8]
    have hc1 : ¬((48 ≤ 97 + (nib - 10) && 97 + (nib - 10) ≤ 57) = true) := by
      simp [Bool.and_eq_true]; omega
    have hc2 : (97 ≤ 97 + (nib - 10) && 97 + (nib - 10) ≤ 102) = true := by
      simp [Bool.and_eq_true]; omega
    rw [if_neg hc1, if_pos hc2]
    congr 1; omega

private def noAdjUnderscore (prevU : Bool) : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    if b == 95 then
      if prevU then false else noAdjUnderscore true rest
    else
      noAdjUnderscore false rest

private theorem noAdj_iff_noDouble :
    ∀ (xs : List UInt8),
      (noAdjUnderscore false xs = !containsDoubleUnderscore xs) ∧
      (containsDoubleUnderscore (95 :: xs) = !noAdjUnderscore true xs)
  | [] => by decide
  | x :: rest => by
    obtain ⟨ihF, ihT⟩ := noAdj_iff_noDouble rest
    constructor
    · unfold noAdjUnderscore
      cases hx : (x == 95) with
      | true =>
        have heq := eq_of_beq_true hx; subst heq
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [ihT, Bool.not_not]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases rest with
        | nil => simp [containsDoubleUnderscore, noAdjUnderscore]
        | cons y ys =>
          dsimp only [containsDoubleUnderscore]
          rw [hx]
          simp only [Bool.false_and, Bool.false_or]
          exact ihF
    · cases hx : (x == 95) with
      | true =>
        have heq := eq_of_beq_true hx; subst heq
        simp [containsDoubleUnderscore, noAdjUnderscore]
      | false =>
        cases rest with
        | nil => simp [containsDoubleUnderscore, noAdjUnderscore, hx]
        | cons y ys =>
          change ((95 == 95 && x == 95) || ((x == 95 && y == 95) || containsDoubleUnderscore (y :: ys))) =
            !(if x == 95 then false else noAdjUnderscore false (y :: ys))
          rw [hx]
          simp only [Bool.and_false, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          rw [ihF, Bool.not_not]

private theorem sanitizeStepZ_noAdj (prevU : Bool) (b : UInt8) (tail : List UInt8) :
    noAdjUnderscore prevU ((sanitizeStepZ prevU b).1 ++ tail) =
      noAdjUnderscore (sanitizeStepZ prevU b).2 tail := by
  unfold sanitizeStepZ
  by_cases hZ : (b == 90) = true
  · simp [hZ, noAdjUnderscore]
  · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
    by_cases hU : (b == 95) = true
    · simp only [hU, ↓reduceIte]
      cases prevU <;> simp [noAdjUnderscore]
    · simp only [hU, Bool.false_eq_true, ↓reduceIte]
      by_cases hP : isIdentPassByte b = true
      · simp [hP, noAdjUnderscore, hU]
      · have hbLt : b.toNat < 256 := b.toBitVec.isLt
        have ⟨_, _, hHiNe95⟩ := unhex_hexDigitByte (show b.toNat / 16 < 16 by omega)
        have ⟨_, _, hLoNe95⟩ := unhex_hexDigitByte (show b.toNat % 16 < 16 by omega)
        have hHiB : (hexDigitByte (b.toNat / 16) == 95) = false := beq_false_of_ne hHiNe95
        have hLoB : (hexDigitByte (b.toNat % 16) == 95) = false := beq_false_of_ne hLoNe95
        simp [hP, noAdjUnderscore, hHiB, hLoB]

private theorem sanitizeLoopZ_noAdj (raw : List UInt8) (prevU : Bool) :
    noAdjUnderscore prevU (sanitizeLoopZ prevU raw) = true := by
  induction raw generalizing prevU with
  | nil => rfl
  | cons b rest ih =>
    simp only [sanitizeLoopZ, sanitizeStepZ_noAdj]
    exact ih (sanitizeStepZ prevU b).2

private theorem unsanitizeLoopZ_step (prevU : Bool) (b : UInt8) (tail decTail : List UInt8)
    (hTail : unsanitizeLoopZ tail = some decTail) :
    unsanitizeLoopZ ((sanitizeStepZ prevU b).1 ++ tail) = some (b :: decTail) := by
  unfold sanitizeStepZ unsanitizeLoopZ at *
  by_cases hZ : (b == 90) = true
  · have hb : b = 90 := eq_of_beq_true hZ
    subst hb
    simp [unsanitizeStepZ, hTail]
  · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
    by_cases hU : (b == 95) = true
    · have hb : b = 95 := eq_of_beq_true hU
      subst hb
      cases prevU
      · simp [unsanitizeStepZ, hTail]
      · have hu5 : unhexDigitByte 53 = some 5 := by decide
        have huf : unhexDigitByte 102 = some 15 := by decide
        simp [unsanitizeStepZ, hu5, huf, hTail]
    · simp only [hU, Bool.false_eq_true, ↓reduceIte]
      by_cases hP : isIdentPassByte b = true
      · simp [hP, unsanitizeStepZ, hZ, hTail]
      · have hbLt : b.toNat < 256 := b.toBitVec.isLt
        have ⟨hHiDec, hHiNe90, _⟩ := unhex_hexDigitByte (show b.toNat / 16 < 16 by omega)
        have ⟨hLoDec, _, _⟩ := unhex_hexDigitByte (show b.toNat % 16 < 16 by omega)
        have hHiBeq : (hexDigitByte (b.toNat / 16) == 90) = false := beq_false_of_ne hHiNe90
        have hRecomb : (b.toNat / 16) * 16 + b.toNat % 16 = b.toNat := by omega
        have hOf : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
        simp [hP, unsanitizeStepZ, hHiBeq, hHiDec, hLoDec, hTail, hRecomb, hOf]

private theorem unsanitizeLoopZ_left_inv (raw : List UInt8) (prevU : Bool) :
    unsanitizeLoopZ (sanitizeLoopZ prevU raw) = some raw := by
  induction raw generalizing prevU with
  | nil => rfl
  | cons b rest ih =>
    simp only [sanitizeLoopZ]
    exact unsanitizeLoopZ_step prevU b _ rest (ih (sanitizeStepZ prevU b).2)

theorem t07_zescaped_ident_bijection_and_no_double_underscore :
    Theorems.T07_ZEscapedIdentBijectionAndNoDoubleUnderscore := by
  intro raw
  have hNo95 : containsDoubleUnderscore (95 :: sanitizeIdentZ raw) = false := by
    rw [(noAdj_iff_noDouble (sanitizeIdentZ raw)).2]
    unfold sanitizeIdentZ
    rw [sanitizeLoopZ_noAdj raw true]
    rfl
  have hNoRaw : containsDoubleUnderscore (sanitizeIdentZ raw) = false := by
    cases h : sanitizeIdentZ raw with
    | nil => rfl
    | cons a rest =>
      rw [h] at hNo95
      change ((95 == 95 && a == 95) || containsDoubleUnderscore (a :: rest)) = false at hNo95
      rw [Bool.or_eq_false_iff] at hNo95
      exact hNo95.2
  have hInv : unsanitizeIdentZ (sanitizeIdentZ raw) = some raw := by
    have hLoop : unsanitizeLoopZ (sanitizeIdentZ raw) = some raw := unsanitizeLoopZ_left_inv raw true
    unfold unsanitizeIdentZ
    rw [hNoRaw, hLoop]
    simp
  refine ⟨?_, hInv, hNo95⟩
  simp [validateIdentSanitizedZ, hInv, hNo95]

/-! ## String Escaping (`T08`) -/

private theorem takeUntilNul_no_nul : ∀ (s : List StrScalar), s.contains .nulByte = false → takeUntilNul s = s
  | [], _ => rfl
  | c :: rest, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff] at h
    have hc : c ≠ .nulByte := fun heq => by subst heq; simp at h
    cases c with
    | nulByte => exact False.elim (hc rfl)
    | asciiPrintable _ | ctrlByte _ | unicodeLineSep2028 =>
      simp [takeUntilNul, takeUntilNul_no_nul rest h.2]

private theorem evalCppStr_emitCppStrSafe (s : List StrScalar) :
    evalCppStrConstructor (emitCppStrSafe s) = s := by
  unfold emitCppStrSafe
  cases hNul : s.contains .nulByte with
  | true => simp [evalCppStrConstructor]
  | false => simp [evalCppStrConstructor, takeUntilNul_no_nul s hNul]

private theorem roslynDecode_emitCsStrSafe : ∀ (s : List StrScalar),
    roslynDecodeCsStr (emitCsStrSafe s) = some s
  | [] => rfl
  | sc :: rest => by
    unfold emitCsStrSafe
    simp only [List.map]
    have ih := roslynDecode_emitCsStrSafe rest
    unfold emitCsStrSafe at ih
    cases hEsc : csNeedsUnicodeHexEscape sc with
    | false => simp [roslynDecodeCsStr, hEsc, ih]
    | true => simp [roslynDecodeCsStr, ih]

theorem t08_string_escaping_nul_and_line_sep_exact :
    Theorems.T08_StringEscapingNulAndLineSepExact := by
  intro jsStrs cppStrs csStrs hGate
  simp only [validateStringLiteralsGate, Bool.and_eq_true, beq_iff_eq] at hGate
  obtain ⟨hCppEq, hCsEq⟩ := hGate
  subst hCppEq; subst hCsEq
  induction jsStrs with
  | nil => simp
  | cons s rest ih =>
    simp [evalCppStr_emitCppStrSafe, roslynDecode_emitCsStrSafe, ih.1, ih.2]

/-! ## Outline Floor, Master `VerifierDoor`, Round-Trip, Codecs & Fallback (`T09`..`T20`) -/

theorem t09_non_vacuous_progress_and_outline_floor :
    Theorems.T09_NonVacuousProgressAndOutlineFloor := by
  intro b h
  simp only [verifyConversionBundle, none_beq_some_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  have hout := h.1.1.1.1.1.1.1.1.1.1.2
  simp only [validateOutlineFloorGate, none_beq_some_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hout
  obtain ⟨⟨⟨⟨hnonEmpty, hcMain⟩, hcsMain⟩, hFns⟩, hRecs⟩ := hout
  have hNeNil : b.jsUnit.declaredFns ≠ [] := by
    intro hnil; rw [hnil] at hnonEmpty; simp at hnonEmpty
  refine ⟨hNeNil, hcMain, hcsMain, ?_, ?_⟩
  · intro f hf
    have hboth := hFns f hf
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hboth
    exact hboth
  · intro r hr
    have hrboth := hRecs r hr
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hrboth
    exact hrboth

theorem t10_verifier_door_four_way_refinement_sound :
    Theorems.T10_VerifierDoorFourWayRefinementSound := by
  intro b h
  have ⟨_, hcMain, hcsMain, _, _⟩ := t09_non_vacuous_progress_and_outline_floor b h
  have hOrig := h
  simp only [verifyConversionBundle, none_beq_some_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  have hStmts := h.1.1.1.1.2
  have hFour : FourWaySemanticallyEqual b.jsUnit b.mirUnit b.cppUnit b.csUnit := by
    intro env
    obtain ⟨hmEq, hcEq, hcsEq⟩ := t03_const_let_polarity_and_cell_capture_sound env
      b.jsUnit.stmts b.mirUnit.stmts b.cppUnit.stmts b.csUnit.stmts hStmts
    simp [evalMirUnit, evalCpp20Unit, evalCSharp13Unit, evalJsUnit, hcMain, hcsMain, hmEq, hcEq, hcsEq]
  refine ⟨hFour, ?_⟩
  intro env
  obtain ⟨hmEq, hcEq, hcsEq⟩ := hFour env
  simp [hmEq, hcEq, hcsEq]

private theorem stripVPrefix_addVPrefix (s : String) : stripVPrefix (addVPrefix s) = some s := by
  cases s; rfl

private theorem decompileCppExpr_emit (e : MirExpr) :
    decompileCppExprToMir (emitMirExprToCpp e) = some e := by
  induction e with
  | mirLit v => cases v <;> rfl
  | mirVar slot => simp [emitMirExprToCpp, decompileCppExprToMir, stripVPrefix_addVPrefix]
  | mirCellGet slot => simp [emitMirExprToCpp, decompileCppExprToMir, stripVPrefix_addVPrefix]
  | mirArith op l r ihl ihr => simp [emitMirExprToCpp, decompileCppExprToMir, ihl, ihr, Bind.bind, Option.bind]
  | mirBit op l r ihl ihr => simp [emitMirExprToCpp, decompileCppExprToMir, ihl, ihr, Bind.bind, Option.bind]
  | mirArrGetChecked elems idx ih => simp [emitMirExprToCpp, decompileCppExprToMir, ih, Bind.bind, Option.bind]
  | mirCallSub2 p1 p2 a1 a2 ih1 ih2 => simp [emitMirExprToCpp, decompileCppExprToMir, ih1, ih2, Bind.bind, Option.bind]

private theorem decompileCppStmts_emit (ms : List MirStmt) :
    decompileCppStmtsToMir (emitMirStmtsToCpp ms) = some ms := by
  induction ms with
  | nil => rfl
  | cons s rest ih =>
    cases s <;>
      simp [emitMirStmtsToCpp, decompileCppStmtsToMir, ih, stripVPrefix_addVPrefix,
        decompileCppExpr_emit, Bind.bind, Option.bind]

private theorem decompileCsExpr_emit (e : MirExpr) :
    decompileCsExprToMir (emitMirExprToCs e) = some e := by
  induction e with
  | mirLit v => cases v <;> rfl
  | mirVar slot => simp [emitMirExprToCs, decompileCsExprToMir, stripVPrefix_addVPrefix]
  | mirCellGet slot => simp [emitMirExprToCs, decompileCsExprToMir, stripVPrefix_addVPrefix]
  | mirArith op l r ihl ihr => simp [emitMirExprToCs, decompileCsExprToMir, ihl, ihr, Bind.bind, Option.bind]
  | mirBit op l r ihl ihr => simp [emitMirExprToCs, decompileCsExprToMir, ihl, ihr, Bind.bind, Option.bind]
  | mirArrGetChecked elems idx ih => simp [emitMirExprToCs, decompileCsExprToMir, ih, Bind.bind, Option.bind]
  | mirCallSub2 p1 p2 a1 a2 ih1 ih2 => simp [emitMirExprToCs, decompileCsExprToMir, ih1, ih2, Bind.bind, Option.bind]

private theorem decompileCsStmts_emit (ms : List MirStmt) :
    decompileCsStmtsToMir (emitMirStmtsToCs ms) = some ms := by
  induction ms with
  | nil => rfl
  | cons s rest ih =>
    cases s <;>
      simp [emitMirStmtsToCs, decompileCsStmtsToMir, ih, stripVPrefix_addVPrefix,
        decompileCsExpr_emit, Bind.bind, Option.bind]

private theorem decodeCompactU32_encode (n : UInt32) (rem : List UInt8) :
    decodeCompactU32 (encodeCompactU32 n ++ rem) false = some (n, rem) := by
  by_cases hlt : n.toNat < 255
  · have h8 : (UInt8.ofNat n.toNat).toNat = n.toNat := by
      rw [UInt8.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))
    have hof : UInt32.ofNat n.toNat = n := UInt32.ofNat_toNat
    unfold encodeCompactU32
    rw [if_pos hlt]
    simp only [List.singleton_append]
    unfold decodeCompactU32
    dsimp only
    rw [h8, if_pos hlt, hof]
  · have h255 : ¬((255 : UInt8).toNat < 255) := by decide
    have hv_bound : n.toNat < 4294967296 := n.toBitVec.isLt
    have hb0 : (UInt8.ofNat (n.toNat % 256)).toNat = n.toNat % 256 := by
      rw [UInt8.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    have hb1 : (UInt8.ofNat ((n.toNat / 256) % 256)).toNat = (n.toNat / 256) % 256 := by
      rw [UInt8.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    have hb2 : (UInt8.ofNat ((n.toNat / 65536) % 256)).toNat = (n.toNat / 65536) % 256 := by
      rw [UInt8.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    have hb3 : (UInt8.ofNat ((n.toNat / 16777216) % 256)).toNat = (n.toNat / 16777216) % 256 := by
      rw [UInt8.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    have hrecomb :
        n.toNat % 256 +
        ((n.toNat / 256) % 256) * 256 +
        ((n.toNat / 65536) % 256) * 65536 +
        ((n.toNat / 16777216) % 256) * 16777216 = n.toNat := by
      omega
    have hof : UInt32.ofNat n.toNat = n := UInt32.ofNat_toNat
    unfold encodeCompactU32
    rw [if_neg hlt]
    simp only [List.cons_append, List.nil_append]
    unfold decodeCompactU32
    dsimp only
    rw [if_neg h255, hb0, hb1, hb2, hb3, hrecomb]
    simp [hlt, hof]

private theorem validateCompactVarintFrames_single (n : UInt32) :
    validateCompactVarintFrames none [encodeCompactU32 n] = true := by
  have h := decodeCompactU32_encode n []
  rw [List.append_nil] at h
  simp [validateCompactVarintFrames, h]

private theorem decEq_self_beq_true {α : Type} [DecidableEq α] (x : α) :
    (x == x) = true := by
  show decide (x = x) = true
  exact decide_eq_true rfl

theorem t11_byte_identical_js_cpp_js_and_js_cs_js_roundtrip :
    Theorems.T11_ByteIdenticalJsCppJsAndJsCsJsRoundtrip := by
  intro parseJsBytes js hParse
  have hDecCpp : decompileCppStmtsToMir (compileCppUnit js).stmts = some (compileMirUnit js).stmts :=
    decompileCppStmts_emit (lowerJsStmtsToMir [] js.stmts)
  have hDecCs : decompileCsStmtsToMir (compileCsUnit js).stmts = some (compileMirUnit js).stmts :=
    decompileCsStmts_emit (lowerJsStmtsToMir [] js.stmts)
  have hValFr := validateCompactVarintFrames_single (UInt32.ofNat js.cst.pieces.length)
  have hBjr := (t02_lossless_cst_and_bom_eol_exact js.cst
    (compileMirUnit js).pools
    (compileMirUnit js).requiredAxioms).1
  have hSelfCpp : ∀ (u : Cpp20Unit), (u == u) = true := decEq_self_beq_true
  have hSelfCs : ∀ (u : CSharp13Unit), (u == u) = true := decEq_self_beq_true
  dsimp only [compileJsToTargets]
  refine ⟨hDecCpp, hDecCs, ?_, ?_⟩
  · unfold reverseCppChecked
    rw [hDecCpp]
    have hFoot : (compileCppUnit js).footerOpt =
        some { targetLang := "cpp20", optTier := "verified-opt", sealValid := true,
               payload := encodeBjr1Payload js.cst (compileMirUnit js).pools (compileMirUnit js).requiredAxioms } := rfl
    rw [hFoot]
    dsimp only
    have hFr : (encodeBjr1Payload js.cst (compileMirUnit js).pools (compileMirUnit js).requiredAxioms).varintFrames =
        [encodeCompactU32 (UInt32.ofNat js.cst.pieces.length)] := rfl
    rw [hFr, hValFr]
    have hCond : (("cpp20" != "cpp20" || !true || !true) : Bool) = false := rfl
    rw [hCond, if_neg Bool.false_ne_true]
    have hPoolsEq : buildPoolsFromTargetOutline (compileCppUnit js).liveFnSymbols
        ((compileCppUnit js).liveRecStructs.map Prod.fst) (compileMirUnit js).stmts =
        (compileMirUnit js).pools := rfl
    rw [hPoolsEq, hBjr]
    dsimp only
    have hRaw : renderLosslessCst js.cst = js.rawBytes := rfl
    rw [hRaw, hParse]
    dsimp only [Option.map]
    rw [if_pos (hSelfCpp (stripLiveFooterCpp (compileCppUnit js)))]
  · unfold reverseCsChecked
    rw [hDecCs]
    have hFoot : (compileCsUnit js).footerOpt =
        some { targetLang := "csharp13", optTier := "verified-opt", sealValid := true,
               payload := encodeBjr1Payload js.cst (compileMirUnit js).pools (compileMirUnit js).requiredAxioms } := rfl
    rw [hFoot]
    dsimp only
    have hFr : (encodeBjr1Payload js.cst (compileMirUnit js).pools (compileMirUnit js).requiredAxioms).varintFrames =
        [encodeCompactU32 (UInt32.ofNat js.cst.pieces.length)] := rfl
    rw [hFr, hValFr]
    have hCond : (("csharp13" != "csharp13" || !true || !true) : Bool) = false := rfl
    rw [hCond, if_neg Bool.false_ne_true]
    have hPoolsEq : buildPoolsFromTargetOutline (compileCsUnit js).liveFnSymbols
        ((compileCsUnit js).liveRecClasses.map Prod.fst) (compileMirUnit js).stmts =
        (compileMirUnit js).pools := rfl
    rw [hPoolsEq, hBjr]
    dsimp only
    have hRaw : renderLosslessCst js.cst = js.rawBytes := rfl
    rw [hRaw, hParse]
    dsimp only [Option.map]
    rw [if_pos (hSelfCs (stripLiveFooterCs (compileCsUnit js)))]

private theorem eq_of_dec_beq_gen {α : Type} [DecidableEq α] (a b : α) (h : (a == b) = true) : a = b :=
  of_decide_eq_true h

theorem t12_cross_target_diamond_commutes_and_idempotent :
    Theorems.T12_CrossTargetDiamondCommutesAndIdempotent := by
  intro b h
  simp only [verifyConversionBundle, none_beq_some_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  have h1 := h.1.1.1.2.1
  have h2 := h.1.1.1.2.2
  have h3 := eq_of_beq_true h.1.1.2
  have h4 := eq_of_beq_true h.1.2
  have h5 := h.2
  clear h
  generalize stripLiveFooterCpp b.cppUnit = c1, stripLiveFooterCpp b.reemittedCppLive = c2 at h1 ⊢
  generalize stripLiveFooterCs b.csUnit = cs1, stripLiveFooterCs b.reemittedCsLive = cs2 at h2 ⊢
  generalize b.crossTargetCppFromCs = x1, b.cppUnit = x2 at h5 ⊢
  exact ⟨h3.symm, h4.symm, eq_of_dec_beq_gen _ _ h1, eq_of_dec_beq_gen _ _ h2, eq_of_dec_beq_gen _ _ h5⟩

theorem t13_live_target_tamper_and_shadow_desync_refused :
    Theorems.T13_LiveTargetTamperAndShadowDesyncRefused := by
  constructor
  · intro reemitCpp cpp recBytes h
    unfold reverseCppChecked at h
    cases hf : cpp.footerOpt with
    | none => rw [hf] at h; nomatch h
    | some footer =>
      cases hd : decompileCppStmtsToMir cpp.stmts with
      | none => rw [hf, hd] at h; nomatch h
      | some mStmts =>
        rw [hf, hd] at h
        dsimp only at h
        split at h
        · nomatch h
        · cases hpay : decodeBjr1PayloadToBytes
              (buildPoolsFromTargetOutline cpp.liveFnSymbols (cpp.liveRecStructs.map Prod.fst) mStmts)
              footer.payload with
          | none => rw [hpay] at h; nomatch h
          | some jsBytes =>
            rw [hpay] at h
            dsimp only at h
            cases hre : reemitCpp jsBytes with
            | none => rw [hre] at h; nomatch h
            | some reCpp =>
              rw [hre] at h
              dsimp only at h
              split at h
              · next hLiveBeq =>
                injection h with hBytesEq
                subst hBytesEq
                refine ⟨reCpp, hre, ?_⟩
                generalize stripLiveFooterCpp reCpp = rc1, stripLiveFooterCpp cpp = rc2 at hLiveBeq ⊢
                exact eq_of_dec_beq_gen _ _ hLiveBeq
              · nomatch h
  · intro reemitCs cs recBytes h
    unfold reverseCsChecked at h
    cases hf : cs.footerOpt with
    | none => rw [hf] at h; nomatch h
    | some footer =>
      cases hd : decompileCsStmtsToMir cs.stmts with
      | none => rw [hf, hd] at h; nomatch h
      | some mStmts =>
        rw [hf, hd] at h
        dsimp only at h
        split at h
        · nomatch h
        · cases hpay : decodeBjr1PayloadToBytes
              (buildPoolsFromTargetOutline cs.liveFnSymbols (cs.liveRecClasses.map Prod.fst) mStmts)
              footer.payload with
          | none => rw [hpay] at h; nomatch h
          | some jsBytes =>
            rw [hpay] at h
            dsimp only at h
            cases hre : reemitCs jsBytes with
            | none => rw [hre] at h; nomatch h
            | some reCs =>
              rw [hre] at h
              dsimp only at h
              split at h
              · next hLiveBeq =>
                injection h with hBytesEq
                subst hBytesEq
                refine ⟨reCs, hre, ?_⟩
                generalize stripLiveFooterCs reCs = rcs1, stripLiveFooterCs cs = rcs2 at hLiveBeq ⊢
                exact eq_of_dec_beq_gen _ _ hLiveBeq
              · nomatch h

theorem t14_compact_varint_canonical_sound :
    Theorems.T14_CompactVarintCanonicalSound := by
  constructor
  · intro n rem
    exact ⟨validateCompactVarintFrames_single n, decodeCompactU32_encode n rem⟩
  · intro b0 b1 b2 b3 rem hsmall
    have h255 : ¬((255 : UInt8).toNat < 255) := by decide
    have hNone : ∀ tail, decodeCompactU32 (255 :: b0 :: b1 :: b2 :: b3 :: tail) false = none := by
      intro tail
      unfold decodeCompactU32
      dsimp only
      rw [if_neg h255]
      simp [hsmall]
    refine ⟨?_, hNone rem⟩
    simp [validateCompactVarintFrames, hNone []]

private theorem verifyClaimsAux_append_root_false
    (ign : Bool) (orig : String) (pre suf tbl : List (Nat × String)) :
    verifyClaimsAux ign tbl (pre ++ [(fnv64OffsetBasis, orig)] ++ suf) = false := by
  have hBasisSelf : (fnv64OffsetBasis == fnv64OffsetBasis) = true := beq_self_eq_true fnv64OffsetBasis
  induction pre generalizing tbl with
  | nil =>
    simp only [List.nil_append, List.singleton_append]
    unfold verifyClaimsAux claimOriginSlot
    rw [if_pos hBasisSelf]
  | cons hd tl ih =>
    simp only [List.cons_append]
    unfold verifyClaimsAux
    cases claimOriginSlot tbl hd.1 hd.2 ign with
    | none => rfl
    | some tbl' => exact ih tbl'

theorem t15_claims_origin_collision_and_root_refusal_sound :
    Theorems.T15_ClaimsOriginCollisionAndRootRefusalSound := by
  have hBasisSelf : (fnv64OffsetBasis == fnv64OffsetBasis) = true := beq_self_eq_true fnv64OffsetBasis
  have hNoneEq : (none == some VerifierFault.VF11DisableItemIdCollisionRefusal) = false := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro pre suf orig vfOpt
    unfold verifyItemClaimsTable
    exact verifyClaimsAux_append_root_false _ orig pre suf []
  · intro tbl outTbl iid orig ign hSome
    by_cases hEq : iid = fnv64OffsetBasis
    · subst hEq
      unfold claimOriginSlot at hSome
      rw [if_pos hBasisSelf] at hSome
      nomatch hSome
    · have hb : ¬((iid == fnv64OffsetBasis) = true) := by
        rw [beq_iff_eq]; exact hEq
      have hIdSelf : (iid == iid) = true := beq_self_eq_true iid
      have hOrigSelf : (orig == orig) = true := decEq_self_beq_true orig
      unfold claimOriginSlot at hSome
      rw [if_neg hb] at hSome
      cases hLook : lookupOrigin tbl iid with
      | none =>
        rw [hLook] at hSome
        injection hSome with hOut
        subst hOut
        refine ⟨hEq, ?_, ?_⟩
        · unfold claimOriginSlot lookupOrigin
          rw [if_neg hb, if_pos hIdSelf]
          simp [hOrigSelf]
        · intro k
          dsimp only [Option.isNone]
          rw [Bool.and_true]
          rfl
      | some existing =>
        rw [hLook] at hSome
        dsimp only at hSome
        by_cases hCond : (ign || existing == orig) = true
        · rw [if_pos hCond] at hSome
          injection hSome with hOut
          subst hOut
          refine ⟨hEq, ?_, ?_⟩
          · unfold claimOriginSlot
            rw [if_neg hb, hLook]
            dsimp only
            rw [if_pos hCond]
          · intro k
            dsimp only [Option.isNone]
            rw [Bool.and_false, if_neg Bool.false_ne_true]
        · rw [if_neg hCond] at hSome
          nomatch hSome
  · intro iid originA originB hne
    by_cases hbasis : iid = fnv64OffsetBasis
    · subst hbasis
      constructor
      · unfold verifyItemClaimsTable verifyClaimsAux claimOriginSlot
        rw [if_pos hBasisSelf]
      · unfold claimOriginSlot
        rw [if_pos hBasisSelf]
    · have hb : ¬((iid == fnv64OffsetBasis) = true) := by
        rw [beq_iff_eq]; exact hbasis
      have hbeq : ¬((originA == originB) = true) := by
        rw [beq_iff_eq]; exact hne
      have hIdSelf : (iid == iid) = true := beq_self_eq_true iid
      have hStep1 : claimOriginSlot [] iid originA false = some [(iid, originA)] := by
        unfold claimOriginSlot lookupOrigin
        rw [if_neg hb]
      have hStep2 : claimOriginSlot [(iid, originA)] iid originB false = none := by
        unfold claimOriginSlot lookupOrigin
        rw [if_neg hb, if_pos hIdSelf]
        dsimp only
        rw [Bool.false_or, if_neg hbeq]
      constructor
      · unfold verifyItemClaimsTable
        rw [hNoneEq]
        unfold verifyClaimsAux
        rw [hStep1]
        dsimp only
        unfold verifyClaimsAux
        rw [hStep2]
      · rw [hStep1]
        dsimp only
        exact hStep2

theorem t16_verdict_axioms_needs_no_more_sound :
    Theorems.T16_VerdictAxiomsNeedsNoMoreSound := by
  intro b h
  simp only [verifyConversionBundle, none_beq_some_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  have hReqEq : b.mirUnit.requiredAxioms = computeRequiredAxioms b.mirUnit.stmts :=
    eq_of_beq_true h.1.1.1.1.1.1.2
  have hFootCpp := h.1.1.1.1.1.1.1.1.2
  have hFootCs := h.1.1.1.1.1.1.1.2
  clear h
  generalize b.cppUnit.footerOpt = optCpp at hFootCpp ⊢
  generalize b.csUnit.footerOpt = optCs at hFootCs ⊢
  cases optCpp with
  | none => unfold validateFooterEnvelope validateFooterEnvelopeWithTier at hFootCpp; exact False.elim (Bool.false_ne_true hFootCpp)
  | some fc =>
    cases optCs with
    | none => unfold validateFooterEnvelope validateFooterEnvelopeWithTier at hFootCs; exact False.elim (Bool.false_ne_true hFootCs)
    | some fcs =>
      unfold validateFooterEnvelope validateFooterEnvelopeWithTier at hFootCpp hFootCs
      dsimp only at hFootCpp hFootCs
      simp only [none_beq_some_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        List.all_eq_true, List.contains_iff_mem] at hFootCpp hFootCs
      have hSealCpp : fc.sealValid = true := hFootCpp.1.2.1.1.1
      have hSorted : isStrictlySortedUniqueStrings fc.payload.declaredAxioms = true := hFootCpp.1.2.1.1.2
      have hDeclCpp : fc.payload.declaredAxioms = computeRequiredAxioms b.mirUnit.stmts :=
        eq_of_beq_true hFootCpp.1.2.1.2
      have hAllow := hFootCpp.1.2.2
      have hSealCs : fcs.sealValid = true := hFootCs.1.2.1.1.1
      have hDeclCs : fcs.payload.declaredAxioms = computeRequiredAxioms b.mirUnit.stmts :=
        eq_of_beq_true hFootCs.1.2.1.2
      rw [hDeclCpp] at hSorted
      refine ⟨hReqEq, ?_, ⟨fc, fcs, rfl, rfl, hSealCpp, hSealCs, ?_, ?_⟩, ?_⟩
      · rw [hReqEq]; exact hSorted
      · rw [hReqEq]; exact hDeclCpp
      · rw [hReqEq]; exact hDeclCs
      · intro ax hmem
        rw [hReqEq] at hmem
        exact hAllow ax hmem

theorem t17_target_paste_back_authoring_sound :
    Theorems.T17_TargetPasteBackAuthoringSound := by
  intro pb env h
  unfold verifyPasteBackBundle at h
  simp only [none_beq_some_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  have hcMain : pb.authoredCpp.hasEntryMain = true := h.1.1.1.1.1.1.2
  have hcsMain : pb.authoredCs.hasEntryMain = true := h.1.1.1.1.1.2
  have hDecCpp := eq_of_beq_true h.1.1.1.2
  have hDecCs := eq_of_beq_true h.1.1.2
  have hStmts := h.1.2
  have hReCppRaw := h.2.1.1.2
  have hReCsRaw := h.2.1.2
  have hReJsRaw := h.2.2
  clear h
  have ⟨_, hcEq, hcsEq⟩ := t03_const_let_polarity_and_cell_capture_sound env
    pb.decompiledJs.stmts
    (compileJsToTargets pb.decompiledJs).1.stmts
    pb.authoredCpp.stmts
    pb.authoredCs.stmts
    hStmts
  have hReCpp : pb.reemittedCpp = pb.authoredCpp := by
    generalize pb.reemittedCpp = rc1, pb.authoredCpp = rc2 at hReCppRaw ⊢
    exact eq_of_dec_beq_gen _ _ hReCppRaw
  have hReCs : pb.reemittedCs = pb.authoredCs := by
    generalize pb.reemittedCs = rcs1, pb.authoredCs = rcs2 at hReCsRaw ⊢
    exact eq_of_dec_beq_gen _ _ hReCsRaw
  have hReJs : pb.recompiledJs = pb.decompiledJs := by
    generalize pb.recompiledJs = rj1, pb.decompiledJs = rj2 at hReJsRaw ⊢
    exact eq_of_dec_beq_gen _ _ hReJsRaw
  refine ⟨hReCpp, hReCs, hReJs, ?_, ?_, ?_⟩
  · rw [hDecCpp, hDecCs]
  · simp [evalCpp20Unit, evalJsUnit, hcMain, hcEq]
  · simp [evalCSharp13Unit, evalJsUnit, hcsMain, hcsEq]

theorem t18_untrusted_advice_fallback_pipeline_sound :
    Theorems.T18_UntrustedAdviceFallbackPipelineSound := by
  intro advice js env
  unfold runVerifiedPipeline
  dsimp only
  by_cases hcond : ((advice js).jsUnit == js && verifyConversionBundle none (advice js)) = true
  · rw [if_pos hcond]
    dsimp only [evalMirPipeline, evalCppPipeline, evalCsPipeline]
    rw [Bool.and_eq_true] at hcond
    obtain ⟨hjsBeq, hver⟩ := hcond
    have hjsEq : (advice js).jsUnit = js := by
      generalize (advice js).jsUnit = j1 at hjsBeq ⊢
      exact eq_of_dec_beq_gen _ _ hjsBeq
    have ⟨hFour, _⟩ := t10_verifier_door_four_way_refinement_sound (advice js) hver
    obtain ⟨hmEq, hcEq, hcsEq⟩ := hFour env
    rw [hjsEq] at hmEq hcEq hcsEq
    exact ⟨hmEq, hcEq, hcsEq⟩
  · rw [if_neg hcond]
    exact ⟨rfl, rfl, rfl⟩

theorem t19_control_corpus_non_vacuous_acceptance :
    Theorems.T19_ControlCorpusNonVacuousAcceptance := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem t20_many_to_one_folded_programs_distinct_bytes_roundtrip :
    Theorems.T20_ManyToOneFoldedProgramsDistinctBytesRoundtrip := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem outline_mains_of_valid (j : JsUnit) (c : Cpp20Unit) (cs : CSharp13Unit)
    (h : validateOutlineFloorGate none j c cs = true) :
    c.hasEntryMain = true ∧ cs.hasEntryMain = true := by
  unfold validateOutlineFloorGate at h
  simp only [none_beq_some_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.2, h.1.1.2⟩

theorem t21_symmetric_target_origin_cpp_and_cs_byte_identical_roundtrip :
    Theorems.T21_SymmetricTargetOriginCppAndCsByteIdenticalRoundtrip := by
  intro tb env hPair
  unfold verifyTargetOriginPair at hPair
  simp only [checkFpContractOff, none_beq_some_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hPair
  have hFp : tb.origCpp.hasFpContractOffPragma = true := hPair.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hOutCpp := hPair.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hStmtsCpp := hPair.1.1.1.1.1.2
  have hStmtsCs := hPair.1.1.1.1.2
  have hLiveLocks := hPair.1.1.1.2
  have hRecCppRaw := hPair.1.2
  have hRecCsRaw := hPair.2
  clear hPair
  have ⟨hcMain, hcsMain⟩ := outline_mains_of_valid tb.jsFromCpp.liveJs tb.origCpp.unit tb.origCs.unit hOutCpp
  clear hOutCpp
  have ⟨_, hcEq, _⟩ := t03_const_let_polarity_and_cell_capture_sound env
    tb.jsFromCpp.liveJs.stmts
    (lowerJsStmtsToMir [] tb.jsFromCpp.liveJs.stmts)
    tb.origCpp.unit.stmts
    tb.origCs.unit.stmts
    hStmtsCpp
  have ⟨_, _, hcsEq⟩ := t03_const_let_polarity_and_cell_capture_sound env
    tb.jsFromCs.liveJs.stmts
    (lowerJsStmtsToMir [] tb.jsFromCs.liveJs.stmts)
    tb.origCpp.unit.stmts
    tb.origCs.unit.stmts
    hStmtsCs
  have hRecCpp : tb.recoveredCppBytes = tb.origCpp.rawBytes :=
    (eq_of_beq_true hRecCppRaw).symm
  have hRecCs : tb.recoveredCsBytes = tb.origCs.rawBytes :=
    (eq_of_beq_true hRecCsRaw).symm
  have hLiveCpp : tb.jsFromCpp.liveJs = tb.reemittedJsFromCppLive := by
    have hb := hLiveLocks.1
    generalize tb.jsFromCpp.liveJs = j1, tb.reemittedJsFromCppLive = j2 at hb ⊢
    exact eq_of_dec_beq_gen _ _ hb
  have hLiveCs : tb.jsFromCs.liveJs = tb.reemittedJsFromCsLive := by
    have hb := hLiveLocks.2
    generalize tb.jsFromCs.liveJs = j1, tb.reemittedJsFromCsLive = j2 at hb ⊢
    exact eq_of_dec_beq_gen _ _ hb
  refine ⟨hRecCpp, hRecCs, hLiveCpp, hLiveCs, ?_, ?_, ?_⟩
  · rw [hFp]; rfl
  · simp [evalCpp20Unit, evalJsUnit, hcMain, hcEq]
  · simp [evalCSharp13Unit, evalJsUnit, hcsMain, hcsEq]

theorem t22_target_origin_live_js_tamper_refused :
    Theorems.T22_TargetOriginLiveJsTamperRefused := by
  intro isCs reemitJs art recBytes hRev
  unfold reverseJsToTargetChecked at hRev
  by_cases hBad : (art.originFooter.targetLang != (if isCs then "origin-csharp13" else "origin-cpp20") ||
      art.originFooter.optTier != "paste-back" ||
      !art.originFooter.sealValid ||
      !validateCompactVarintFrames none art.originFooter.payload.varintFrames) = true
  · rw [if_pos hBad] at hRev
    cases hRev
  · rw [if_neg hBad] at hRev
    dsimp only at hRev
    have hTgt : art.originFooter.targetLang = (if isCs then "origin-csharp13" else "origin-cpp20") := by
      revert hBad
      simp only [Bool.or_eq_true, bne_iff_ne, not_or]
      intro h
      exact Decidable.of_not_not h.1.1.1
    cases hDec : decodeBjr1PayloadToBytes (buildTargetOriginPoolsFromLiveJs art.liveJs) art.originFooter.payload with
    | none => rw [hDec] at hRev; cases hRev
    | some tb =>
      rw [hDec] at hRev
      dsimp only at hRev
      cases hOr : reemitJs tb with
      | none => rw [hOr] at hRev; cases hRev
      | some reJs =>
        rw [hOr] at hRev
        dsimp only at hRev
        by_cases hEq : (reJs == art.liveJs) = true
        · rw [if_pos hEq] at hRev
          injection hRev with hBytes
          subst hBytes
          have hJsEq : reJs = art.liveJs := by
            generalize art.liveJs = aj at hEq ⊢
            exact eq_of_dec_beq_gen _ _ hEq
          subst hJsEq
          exact ⟨hTgt, rfl, hOr⟩
        · rw [if_neg hEq] at hRev
          cases hRev

theorem t23_target_origin_put_get_exact_bytes :
    Theorems.T23_TargetOriginPutGetExactBytes := by
  intro decompCppBytes decompCsBytes cppOrig csOrig liveJs hCpp hCs
  have hSelfJs : ∀ (u : JsUnit), (u == u) = true := decEq_self_beq_true
  let pools := buildTargetOriginPoolsFromLiveJs liveJs
  let reqAx := computeRequiredAxioms (lowerJsStmtsToMir [] liveJs.stmts)
  have hValCpp := validateCompactVarintFrames_single (UInt32.ofNat cppOrig.cst.pieces.length)
  have hValCs := validateCompactVarintFrames_single (UInt32.ofNat csOrig.cst.pieces.length)
  have hBjrCpp := (t02_lossless_cst_and_bom_eol_exact cppOrig.cst pools reqAx).1
  have hBjrCs := (t02_lossless_cst_and_bom_eol_exact csOrig.cst pools reqAx).1
  refine ⟨?_, ?_⟩
  · unfold reverseJsToTargetChecked convertCppOriginToJs
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hFr : (encodeBjr1Payload cppOrig.cst pools reqAx).varintFrames =
        [encodeCompactU32 (UInt32.ofNat cppOrig.cst.pieces.length)] := rfl
    rw [hFr, hValCpp]
    have hCond : (("origin-cpp20" != "origin-cpp20" || "paste-back" != "paste-back" || !true || !true) : Bool) = false := rfl
    rw [hCond, if_neg Bool.false_ne_true]
    change (match decodeBjr1PayloadToBytes pools (encodeBjr1Payload cppOrig.cst pools reqAx) with
      | none => none
      | some targetBytes =>
        match decompCppBytes targetBytes with
        | none => none
        | some reJs => if reJs == liveJs then some targetBytes else none) = some cppOrig.rawBytes
    rw [hBjrCpp]
    dsimp only
    have hRaw : renderLosslessCst cppOrig.cst = cppOrig.rawBytes := rfl
    rw [hRaw, hCpp]
    dsimp only
    rw [if_pos (hSelfJs liveJs)]
  · unfold reverseJsToTargetChecked convertCsOriginToJs
    simp only [↓reduceIte]
    have hFr : (encodeBjr1Payload csOrig.cst pools reqAx).varintFrames =
        [encodeCompactU32 (UInt32.ofNat csOrig.cst.pieces.length)] := rfl
    rw [hFr, hValCs]
    have hCond : (("origin-csharp13" != "origin-csharp13" || "paste-back" != "paste-back" || !true || !true) : Bool) = false := rfl
    rw [hCond, if_neg Bool.false_ne_true]
    change (match decodeBjr1PayloadToBytes pools (encodeBjr1Payload csOrig.cst pools reqAx) with
      | none => none
      | some targetBytes =>
        match decompCsBytes targetBytes with
        | none => none
        | some reJs => if reJs == liveJs then some targetBytes else none) = some csOrig.rawBytes
    rw [hBjrCs]
    dsimp only
    have hRaw : renderLosslessCst csOrig.cst = csOrig.rawBytes := rfl
    rw [hRaw, hCs]
    dsimp only
    rw [if_pos (hSelfJs liveJs)]

/-! ## Gate M5*: Constructive Kernel `Q1_i` + `Q2` + `Q3` Non-Vacuity & Premise-Necessity Proofs -/

theorem q2_t01_sat :
    ∃ (jsInv cppInv csInv : List InvisibleFinding),
      validateInvisibleGate none jsInv cppInv csInv = true :=
  ⟨[], [], [], by decide⟩

theorem q3_t01_disc :
    ∃ (jsInv cppInv csInv : List InvisibleFinding),
      ¬(jsInv = [] ∧ cppInv = [] ∧ csInv = []) :=
  ⟨[{ kind := .bidiControl, inLiveCode := true, lineNo := 1 }], [], [], by decide⟩

theorem q2_t03_sat :
    ∃ (_env : EvalEnv) (jStmts : List JsStmt) (mStmts : List MirStmt)
      (cStmts : List CppStmt) (csStmts : List CsStmt),
      checkStmtsFourWay none [] jStmts mStmts cStmts csStmts = true :=
  ⟨{ inputX := .finite 0, inputY := .finite 0 }, [], [], [], [], by decide⟩

theorem q3_t03_disc :
    ∃ (env : EvalEnv) (jStmts : List JsStmt) (mStmts : List MirStmt)
      (cStmts : List CppStmt) (csStmts : List CsStmt),
      ¬(evalMirStmts env [] [] mStmts = evalJsStmts env [] [] jStmts ∧
        evalCppStmts env [] [] cStmts = evalJsStmts env [] [] jStmts ∧
        evalCsStmts env [] [] csStmts = evalJsStmts env [] [] jStmts) :=
  ⟨{ inputX := .finite 0, inputY := .finite 0 }, [.ret (.lit (.finite 1))], [.mirRet (.mirLit (.finite 2))], [], [], by decide⟩

theorem q2_t04_sat :
    ∃ (v mv cv csv : JsNum) (cppNz csNz : Bool),
      checkNumCorresponding none v mv cv csv cppNz csNz = true :=
  ⟨.negZero, .negZero, .negZero, .negZero, true, true, by decide⟩

theorem q3_t04_disc :
    ∃ (v mv cv csv : JsNum) (cppNz csNz : Bool),
      ¬(jsNumAdd v .negZero = v ∧
        evalMirExpr { inputX := .finite 0, inputY := .finite 0 } [] (.mirLit mv) = .val v ∧
        evalCppExpr { inputX := .finite 0, inputY := .finite 0 } [] (.cppNum cv cppNz) = .val v ∧
        evalCsExpr { inputX := .finite 0, inputY := .finite 0 } [] (.csNum csv csNz) = .val v) :=
  ⟨.negZero, .finite 0, .negZero, .negZero, true, true, by decide⟩

theorem q2_t05_sat :
    ∃ (_env : EvalEnv) (op : BitOp) (jl jr : JsExpr) (ml mr : MirExpr)
      (cl cr : CppExpr) (csl csr : CsExpr) (cmask csmask : Bool),
      checkExprFourWay none []
        (.bit op jl jr) (.mirBit op ml mr)
        (.cppBitIntrinsic op cmask cl cr) (.csJsRtBit op csmask csl csr) = true :=
  ⟨{ inputX := .finite 0, inputY := .finite 0 }, .shl,
   .lit (.finite 1), .lit (.finite 2), .mirLit (.finite 1), .mirLit (.finite 2),
   .cppNum (.finite 1) false, .cppNum (.finite 2) false,
   .csNum (.finite 1) false, .csNum (.finite 2) false, true, true, by decide⟩

theorem q3_t05_disc :
    ∃ (env : EvalEnv) (op : BitOp) (jl jr : JsExpr) (ml mr : MirExpr)
      (cl cr : CppExpr) (csl csr : CsExpr) (cmask csmask : Bool),
      ¬(evalMirExpr env [] (.mirBit op ml mr) = evalJsExpr env [] (.bit op jl jr) ∧
        evalCppExpr env [] (.cppBitIntrinsic op cmask cl cr) = evalJsExpr env [] (.bit op jl jr) ∧
        evalCsExpr env [] (.csJsRtBit op csmask csl csr) = evalJsExpr env [] (.bit op jl jr)) :=
  ⟨{ inputX := .finite 0, inputY := .finite 0 }, .shl,
   .lit (.finite 1), .lit (.finite 32), .mirLit (.finite 1), .mirLit (.finite 32),
   .cppNum (.finite 1) false, .cppNum (.finite 32) false,
   .csNum (.finite 1) false, .csNum (.finite 32) false, false, true, by decide⟩

theorem q2_t06_sat :
    ∃ (_env : EvalEnv) (je : JsExpr) (me : MirExpr) (ce : CppExpr) (cse : CsExpr),
      checkExprFourWay none [] je me ce cse = true :=
  ⟨{ inputX := .finite 0, inputY := .finite 0 },
   .lit (.finite 42), .mirLit (.finite 42), .cppNum (.finite 42) false, .csNum (.finite 42) false, by decide⟩

theorem q3_t06_disc :
    ∃ (env : EvalEnv) (je : JsExpr) (me : MirExpr) (ce : CppExpr) (cse : CsExpr),
      ¬(evalMirExpr env [] me = evalJsExpr env [] je ∧
        evalCppExpr env [] ce = evalJsExpr env [] je ∧
        evalCsExpr env [] cse = evalJsExpr env [] je) :=
  ⟨{ inputX := .finite 0, inputY := .finite 0 },
   .lit (.finite 42), .mirLit (.finite 0), .cppNum (.finite 0) false, .csNum (.finite 0) false, by decide⟩

theorem q2_t08_sat :
    ∃ (jsStrs : List (List StrScalar)) (cppStrs : List CppStrConstructor) (csStrs : List (List CsStrToken)),
      validateStringLiteralsGate jsStrs cppStrs csStrs = true :=
  ⟨[], [], [], by decide⟩

theorem q3_t08_disc :
    ∃ (jsStrs : List (List StrScalar)) (cppStrs : List CppStrConstructor) (csStrs : List (List CsStrToken)),
      ¬(cppStrs.map evalCppStrConstructor = jsStrs ∧
        csStrs.map roslynDecodeCsStr = jsStrs.map some) :=
  ⟨[[.nulByte]], [.cstrNullTerminated [.nulByte]], [], by decide⟩

theorem q2_t09_sat :
    ∃ (b : ConversionBundle), verifyConversionBundle none b = true :=
  ⟨sampleControlBundle, by decide⟩

theorem q3_t09_disc :
    ∃ (b : ConversionBundle),
      ¬(b.jsUnit.declaredFns ≠ [] ∧
        b.cppUnit.hasEntryMain = true ∧
        b.csUnit.hasEntryMain = true ∧
        (∀ (f : String), f ∈ b.jsUnit.declaredFns →
          expectedFnSymbol f ∈ b.cppUnit.liveFnSymbols ∧
          expectedFnSymbol f ∈ b.csUnit.liveFnSymbols) ∧
        (∀ (r : String × List String), r ∈ b.jsUnit.declaredRecs →
          (expectedRecSymbol r.1, r.2) ∈ b.cppUnit.liveRecStructs ∧
          (expectedRecSymbol r.1, r.2) ∈ b.csUnit.liveRecClasses)) :=
  ⟨{ sampleControlBundle with jsUnit := { sampleControlBundle.jsUnit with declaredFns := [] } },
   fun h => h.1 rfl⟩

theorem q2_t10_sat :
    ∃ (b : ConversionBundle), verifyConversionBundle none b = true :=
  ⟨sampleControlBundle, by decide⟩

theorem q3_t10_disc :
    ∃ (b : ConversionBundle),
      ¬((∀ (env : EvalEnv),
          evalMirUnit env b.mirUnit = evalJsUnit env b.jsUnit ∧
          evalCpp20Unit env b.cppUnit = evalJsUnit env b.jsUnit ∧
          evalCSharp13Unit env b.csUnit = evalJsUnit env b.jsUnit) ∧
        (∀ (env : EvalEnv),
          nonVacuousProgress (evalMirUnit env b.mirUnit) = nonVacuousProgress (evalJsUnit env b.jsUnit) ∧
          nonVacuousProgress (evalCpp20Unit env b.cppUnit) = nonVacuousProgress (evalJsUnit env b.jsUnit) ∧
          nonVacuousProgress (evalCSharp13Unit env b.csUnit) = nonVacuousProgress (evalJsUnit env b.jsUnit))) := by
  refine ⟨{ sampleControlBundle with cppUnit := { sampleControlBundle.cppUnit with hasEntryMain := false } }, ?_⟩
  intro h
  have hc := (h.1 { inputX := .finite 0, inputY := .finite 0 }).2.1
  revert hc
  decide

theorem q2_t11_sat :
    ∃ (parseJsBytes : List UInt8 → Option JsUnit) (js : JsUnit),
      parseJsBytes js.rawBytes = some js :=
  ⟨fun _ => some sampleControlJs, sampleControlJs, rfl⟩

theorem q3_t11_disc :
    ∃ (parseJsBytes : List UInt8 → Option JsUnit) (js : JsUnit),
      ¬(decompileCppStmtsToMir (compileCppUnit js).stmts = some (compileMirUnit js).stmts ∧
        decompileCsStmtsToMir (compileCsUnit js).stmts = some (compileMirUnit js).stmts ∧
        reverseCppChecked (fun bs => Option.map (fun u => compileCppUnit u) (parseJsBytes bs)) (compileCppUnit js) = some js.rawBytes ∧
        reverseCsChecked (fun bs => Option.map (fun u => compileCsUnit u) (parseJsBytes bs)) (compileCsUnit js) = some js.rawBytes) := by
  refine ⟨fun _ => none, sampleControlJs, ?_⟩
  intro h
  have h3 := h.2.2.1
  revert h3
  decide

theorem q2_t12_sat :
    ∃ (b : ConversionBundle), verifyConversionBundle none b = true :=
  ⟨sampleControlBundle, by decide⟩

theorem q3_t12_disc :
    ∃ (b : ConversionBundle),
      ¬(b.recoveredJsFromCpp = b.jsUnit.rawBytes ∧
        b.recoveredJsFromCs = b.jsUnit.rawBytes ∧
        stripLiveFooterCpp b.cppUnit = stripLiveFooterCpp b.reemittedCppLive ∧
        stripLiveFooterCs b.csUnit = stripLiveFooterCs b.reemittedCsLive ∧
        b.crossTargetCppFromCs = b.cppUnit) :=
  ⟨{ sampleControlBundle with recoveredJsFromCpp := [] }, by decide⟩

theorem q2_t13_c0_sat :
    ∃ (reemitCpp : List UInt8 → Option Cpp20Unit) (cpp : Cpp20Unit) (recBytes : List UInt8),
      reverseCppChecked reemitCpp cpp = some recBytes :=
  ⟨fun _ => some sampleControlBundle.cppUnit, sampleControlBundle.cppUnit, sampleControlJs.rawBytes, by decide⟩

theorem q3_t13_c0_disc :
    ∃ (reemitCpp : List UInt8 → Option Cpp20Unit) (cpp : Cpp20Unit) (recBytes : List UInt8),
      ¬(∃ (reCpp : Cpp20Unit),
        reemitCpp recBytes = some reCpp ∧
        stripLiveFooterCpp reCpp = stripLiveFooterCpp cpp) := by
  refine ⟨fun _ => none, sampleControlBundle.cppUnit, [], ?_⟩
  intro ⟨_, hSome, _⟩
  cases hSome

theorem q2_t13_c1_sat :
    ∃ (reemitCs : List UInt8 → Option CSharp13Unit) (cs : CSharp13Unit) (recBytes : List UInt8),
      reverseCsChecked reemitCs cs = some recBytes :=
  ⟨fun _ => some sampleControlBundle.csUnit, sampleControlBundle.csUnit, sampleControlJs.rawBytes, by decide⟩

theorem q3_t13_c1_disc :
    ∃ (reemitCs : List UInt8 → Option CSharp13Unit) (cs : CSharp13Unit) (recBytes : List UInt8),
      ¬(∃ (reCs : CSharp13Unit),
        reemitCs recBytes = some reCs ∧
        stripLiveFooterCs reCs = stripLiveFooterCs cs) := by
  refine ⟨fun _ => none, sampleControlBundle.csUnit, [], ?_⟩
  intro ⟨_, hSome, _⟩
  cases hSome

theorem q2_t14_c1_sat :
    ∃ (b0 b1 b2 b3 : UInt8) (_rem : List UInt8),
      b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 < 255 :=
  ⟨0, 0, 0, 0, [], by decide⟩

theorem q3_t14_c1_disc :
    ∃ (b0 b1 b2 b3 : UInt8) (rem : List UInt8),
      ¬(validateCompactVarintFrames none [[255, b0, b1, b2, b3]] = false ∧
        decodeCompactU32 (255 :: b0 :: b1 :: b2 :: b3 :: rem) false = none) :=
  ⟨0, 1, 0, 0, [], by decide⟩

theorem q2_t15_c1_sat :
    ∃ (tbl outTbl : List (Nat × String)) (iid : Nat) (orig : String) (ign : Bool),
      claimOriginSlot tbl iid orig ign = some outTbl :=
  ⟨[], [(1, "main")], 1, "main", false, by decide⟩

theorem q3_t15_c1_disc :
    ∃ (tbl outTbl : List (Nat × String)) (iid : Nat) (orig : String) (ign : Bool),
      ¬(iid ≠ fnv64OffsetBasis ∧
        claimOriginSlot outTbl iid orig ign = some outTbl ∧
        (∀ (k : Nat),
          lookupOrigin outTbl k =
            if iid == k && (lookupOrigin tbl iid).isNone then some orig else lookupOrigin tbl k)) := by
  refine ⟨[], [], fnv64OffsetBasis, "main", false, ?_⟩
  intro ⟨hne, _, _⟩
  exact hne rfl

theorem q2_t15_c2_sat :
    ∃ (_iid : Nat) (originA originB : String),
      originA ≠ originB :=
  ⟨1, "alpha", "beta", by decide⟩

theorem q3_t15_c2_disc :
    ∃ (iid : Nat) (originA originB : String),
      ¬(verifyItemClaimsTable none [(iid, originA), (iid, originB)] = false ∧
        (match claimOriginSlot [] iid originA false with
         | none => none
         | some tbl1 => claimOriginSlot tbl1 iid originB false) = none) :=
  ⟨1, "same", "same", by decide⟩

theorem q2_t16_sat :
    ∃ (b : ConversionBundle), verifyConversionBundle none b = true :=
  ⟨sampleControlBundle, by decide⟩

theorem q3_t16_disc :
    ∃ (b : ConversionBundle),
      ¬(b.mirUnit.requiredAxioms = computeRequiredAxioms b.mirUnit.stmts ∧
        isStrictlySortedUniqueStrings b.mirUnit.requiredAxioms = true ∧
        (∃ (fc : Bjr1Footer) (fcs : Bjr1Footer),
          b.cppUnit.footerOpt = some fc ∧
          b.csUnit.footerOpt = some fcs ∧
          fc.sealValid = true ∧
          fcs.sealValid = true ∧
          fc.payload.declaredAxioms = b.mirUnit.requiredAxioms ∧
          fcs.payload.declaredAxioms = b.mirUnit.requiredAxioms) ∧
        (∀ (ax : String), ax ∈ b.mirUnit.requiredAxioms → ax ∈ b.allowlistedAxioms)) := by
  refine ⟨{ sampleControlBundle with mirUnit := { sampleControlBundle.mirUnit with requiredAxioms := ["unlisted"] } }, ?_⟩
  intro h
  have h1 := h.1
  revert h1
  decide

theorem q2_t17_sat :
    ∃ (pb : PasteBackBundle) (_env : EvalEnv),
      verifyPasteBackBundle none pb = true :=
  ⟨samplePasteBackBundle, { inputX := .finite 0, inputY := .finite 0 }, by decide⟩

theorem q3_t17_disc :
    ∃ (pb : PasteBackBundle) (env : EvalEnv),
      ¬(pb.reemittedCpp = pb.authoredCpp ∧
        pb.reemittedCs = pb.authoredCs ∧
        pb.recompiledJs = pb.decompiledJs ∧
        decompileCppStmtsToMir pb.authoredCpp.stmts = decompileCsStmtsToMir pb.authoredCs.stmts ∧
        evalCpp20Unit env pb.authoredCpp = evalJsUnit env pb.decompiledJs ∧
        evalCSharp13Unit env pb.authoredCs = evalJsUnit env pb.decompiledJs) :=
  ⟨{ samplePasteBackBundle with reemittedCpp := { samplePasteBackBundle.authoredCpp with hasEntryMain := false } },
   { inputX := .finite 0, inputY := .finite 0 }, by decide⟩

theorem q2_t21_sat :
    ∃ (tb : TargetOriginPairBundle) (_env : EvalEnv),
      verifyTargetOriginPair none tb = true :=
  ⟨sampleTargetOriginPair, { inputX := .finite 0, inputY := .finite 0 }, by decide⟩

theorem q3_t21_disc :
    ∃ (tb : TargetOriginPairBundle) (env : EvalEnv),
      ¬(tb.recoveredCppBytes = tb.origCpp.rawBytes ∧
        tb.recoveredCsBytes = tb.origCs.rawBytes ∧
        tb.jsFromCpp.liveJs = tb.reemittedJsFromCppLive ∧
        tb.jsFromCs.liveJs = tb.reemittedJsFromCsLive ∧
        evalCppMulAddProbe tb.origCpp.hasFpContractOffPragma = evalJsMulAddProbe ∧
        evalCpp20Unit env tb.origCpp.unit = evalJsUnit env tb.jsFromCpp.liveJs ∧
        evalCSharp13Unit env tb.origCs.unit = evalJsUnit env tb.jsFromCs.liveJs) :=
  ⟨{ sampleTargetOriginPair with origCpp := { sampleTargetOriginPair.origCpp with hasFpContractOffPragma := false } },
   { inputX := .finite 0, inputY := .finite 0 }, by decide⟩

theorem q2_t22_sat :
    ∃ (isCs : Bool) (reemitJs : List UInt8 → Option JsUnit) (art : CoupledJsFromTarget) (recBytes : List UInt8),
      reverseJsToTargetChecked isCs reemitJs art = some recBytes :=
  ⟨false, fun _ => some sampleTargetOriginPair.jsFromCpp.liveJs, sampleTargetOriginPair.jsFromCpp, sampleTargetOriginPair.origCpp.rawBytes, by decide⟩

theorem q3_t22_disc :
    ∃ (isCs : Bool) (reemitJs : List UInt8 → Option JsUnit) (art : CoupledJsFromTarget) (recBytes : List UInt8),
      ¬(art.originFooter.targetLang = (if isCs then "origin-csharp13" else "origin-cpp20") ∧
        decodeBjr1PayloadToBytes (buildTargetOriginPoolsFromLiveJs art.liveJs) art.originFooter.payload = some recBytes ∧
        reemitJs recBytes = some art.liveJs) := by
  refine ⟨false, fun _ => none, sampleTargetOriginPair.jsFromCpp, [], ?_⟩
  intro ⟨_, _, hSome⟩
  cases hSome

theorem q2_t23_sat :
    ∃ (decompCppBytes decompCsBytes : List UInt8 → Option JsUnit)
      (cppOrig : Cpp20OriginUnit) (csOrig : CSharp13OriginUnit) (liveJs : JsUnit),
      decompCppBytes cppOrig.rawBytes = some liveJs ∧
      decompCsBytes csOrig.rawBytes = some liveJs :=
  ⟨fun _ => some sampleTargetOriginPair.jsFromCpp.liveJs,
   fun _ => some sampleTargetOriginPair.jsFromCs.liveJs,
   sampleTargetOriginPair.origCpp, sampleTargetOriginPair.origCs, sampleTargetOriginPair.jsFromCpp.liveJs, rfl, rfl⟩

theorem q3_t23_disc :
    ∃ (decompCppBytes decompCsBytes : List UInt8 → Option JsUnit)
      (cppOrig : Cpp20OriginUnit) (csOrig : CSharp13OriginUnit) (liveJs : JsUnit),
      ¬(reverseJsToTargetChecked false decompCppBytes (convertCppOriginToJs cppOrig liveJs) = some cppOrig.rawBytes ∧
        reverseJsToTargetChecked true decompCsBytes (convertCsOriginToJs csOrig liveJs) = some csOrig.rawBytes) := by
  refine ⟨fun _ => none, fun _ => none, sampleTargetOriginPair.origCpp, sampleTargetOriginPair.origCs, sampleTargetOriginPair.jsFromCpp.liveJs, ?_⟩
  intro h
  have h1 := h.1
  revert h1
  decide

theorem q1_t23_drop0 :
    ∃ (decompCppBytes decompCsBytes : List UInt8 → Option JsUnit)
      (cppOrig : Cpp20OriginUnit) (csOrig : CSharp13OriginUnit) (liveJs : JsUnit),
      decompCsBytes csOrig.rawBytes = some liveJs ∧
      ¬(reverseJsToTargetChecked false decompCppBytes (convertCppOriginToJs cppOrig liveJs) = some cppOrig.rawBytes ∧
        reverseJsToTargetChecked true decompCsBytes (convertCsOriginToJs csOrig liveJs) = some csOrig.rawBytes) := by
  refine ⟨fun _ => none, fun _ => some sampleTargetOriginPair.jsFromCs.liveJs,
    sampleTargetOriginPair.origCpp, sampleTargetOriginPair.origCs, sampleTargetOriginPair.jsFromCpp.liveJs, rfl, ?_⟩
  intro h
  have h1 := h.1
  revert h1
  decide

theorem q1_t23_drop1 :
    ∃ (decompCppBytes decompCsBytes : List UInt8 → Option JsUnit)
      (cppOrig : Cpp20OriginUnit) (csOrig : CSharp13OriginUnit) (liveJs : JsUnit),
      decompCppBytes cppOrig.rawBytes = some liveJs ∧
      ¬(reverseJsToTargetChecked false decompCppBytes (convertCppOriginToJs cppOrig liveJs) = some cppOrig.rawBytes ∧
        reverseJsToTargetChecked true decompCsBytes (convertCsOriginToJs csOrig liveJs) = some csOrig.rawBytes) := by
  refine ⟨fun _ => some sampleTargetOriginPair.jsFromCpp.liveJs, fun _ => none,
    sampleTargetOriginPair.origCpp, sampleTargetOriginPair.origCs, sampleTargetOriginPair.jsFromCpp.liveJs, rfl, ?_⟩
  intro h
  have h2 := h.2
  revert h2
  decide

end BabelJs.Proofs
