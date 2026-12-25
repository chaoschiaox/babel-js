/-
  BabelJs.Model — Distinct Typed JS, Structured JS-MIR, Freestanding C++20, and C# 13 ASTs,
  IEEE-754 Signed-Zero / NaN Semantics, ECMA-262 `ToInt32`/`ToUint32` Bitwise Semantics,
  Lossless `BJR1` `compact.rt` CST Wire Codec, `'Z'`-Escaped Identifier Hygiene, LIFO Dyck Stack,
  Target `paste-back` Authoring, and Independent 4-Way Operational Evaluators.

  Rattle / x86-model / AnTT Formal Verification Methodology (Lean 4.16.0, `autoImplicit = false`).
  Zero axioms, zero `sorryAx`, zero `bv_decide` / `native_decide`, zero `Classical.choice`.
-/

namespace BabelJs

/-- Reserved 64-bit FNV-1a offset basis (`0xcbf29ce484222325`) forbidden as an item ID in `ids.rt`. -/
def fnv64OffsetBasis : Nat := 0xcbf29ce484222325

/-- All 16 plantable single-check verifier faults (`statement-faults` `VF01`..`VF16`). -/
inductive VerifierFault where
  | VF01DisableCppByteIdentityCheck
  | VF02DisableCsharpByteIdentityCheck
  | VF03DisableInvisibleAndLineTermGate
  | VF04DisableStrictDyckLifoCheck
  | VF05DisableLiveOutlineAndCoverageFloor
  | VF06DisableCanonicalCompactVarintCheck
  | VF07DisableLiveBodyReemitLock
  | VF08DisableVerdictSealAndAxiomOrderCheck
  | VF09DisableCrossTargetDiamondCheck
  | VF10DisableEolAndBomPreservationCheck
  | VF11DisableItemIdCollisionRefusal
  | VF12DisableConstLetAndCapturePolarityCheck
  | VF13DisableSignedZeroAndNaNCheck
  | VF14DisableShiftMaskAndUnsignedShiftCheck
  | VF15DisableParamOrderAndRecordLayoutCheck
  | VF16DisablePasteBackFixedPointCheck
  deriving DecidableEq, Repr

def VerifierFault.all : List VerifierFault := [
  .VF01DisableCppByteIdentityCheck,
  .VF02DisableCsharpByteIdentityCheck,
  .VF03DisableInvisibleAndLineTermGate,
  .VF04DisableStrictDyckLifoCheck,
  .VF05DisableLiveOutlineAndCoverageFloor,
  .VF06DisableCanonicalCompactVarintCheck,
  .VF07DisableLiveBodyReemitLock,
  .VF08DisableVerdictSealAndAxiomOrderCheck,
  .VF09DisableCrossTargetDiamondCheck,
  .VF10DisableEolAndBomPreservationCheck,
  .VF11DisableItemIdCollisionRefusal,
  .VF12DisableConstLetAndCapturePolarityCheck,
  .VF13DisableSignedZeroAndNaNCheck,
  .VF14DisableShiftMaskAndUnsignedShiftCheck,
  .VF15DisableParamOrderAndRecordLayoutCheck,
  .VF16DisablePasteBackFixedPointCheck
]

/-! ## 1. Invisible & Trojan Line-Terminator Classification (`CV-1`) -/

inductive InvisibleKind where
  | bidiControl
  | zeroWidthOrBom
  | lineSeparator2028_2029
  | bareCr0x0D
  | nonAsciiLiveCode
  | controlByteLiveCode
  deriving DecidableEq, Repr

structure InvisibleFinding where
  kind : InvisibleKind
  inLiveCode : Bool
  lineNo : Nat
  deriving DecidableEq, Repr

/-! ## 2. LIFO Dyck Delimiter Stack (`CV-3`, `VF04`) -/

inductive DelimKind where
  | paren
  | bracket
  | brace
  deriving DecidableEq, Repr

inductive DelimTok where
  | openD (k : DelimKind)
  | closeD (k : DelimKind)
  | codeAtom
  deriving DecidableEq, Repr

/-! ## 3. Constructive Bit-Exact IEEE-754 `binary64` Model (`JsNum`) -/

/-- Constructive representation of IEEE-754 `binary64` values (`ECMA-262` `Number`):
    - `finite n` (`|n| ≤ 2^53 - 1`): exact safe integers (`finite 0` is `+0.0`),
    - `ieeeNonInt bits`: canonical IEEE-754 `binary64` bit patterns for non-integer finite values and finite magnitudes `≥ 2^53`,
    - `negZero`: `-0.0` (`0x8000000000000000`),
    - `posInf` / `negInf`: `±Infinity`,
    - `nan`: canonical quiet `NaN` (`0x7FF8000000000000`). -/
inductive JsNum where
  | finite (n : Int)
  | ieeeNonInt (bits : UInt64)
  | negZero
  | posInf
  | negInf
  | nan
  deriving DecidableEq, Repr

/-- Structural `O(log x)` bit-length matching on `x` first (`Nat.casesOn x` stops in 1 step on symbolic `x`!)
    with unbounded exact fuel `x` (`log2(x) + 1 ≤ x` for all `x ≥ 1` — zero saturation on arbitrarily large `Nat`!). -/
def natBitLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | x + 1, fuel + 1 => 1 + natBitLenAux ((x + 1) / 2) fuel

def natBitLen (x : Nat) : Nat :=
  natBitLenAux x x

/-- Structural `O(log k)` tail-recursive `2^k` matching on `k` first (`Nat.casesOn k` stops in 1 step on symbolic `k`!)
    with unbounded exact fuel `k` (`log2(k) + 1 ≤ k` for all `k ≥ 1` — zero saturation!). -/
def pow2AccAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | _ + 1, 0, _, acc => acc
  | k + 1, fuel + 1, base, acc =>
    let acc' := if (k + 1) % 2 == 1 then acc * base else acc
    pow2AccAux ((k + 1) / 2) fuel (base * base) acc'

def pow2Fast (k : Nat) : Nat :=
  pow2AccAux k k 2 1

/-- Exact IEEE-754-2019 `binary64` Round-Ties-To-Even (`RNE`) packer for `(-1)^neg * (num / den)` across ALL `num, den : Nat`. -/
def packRatIeee64 (neg : Bool) (num : Nat) (den : Nat) : UInt64 :=
  let signBit : UInt64 := if neg then 0x8000000000000000 else 0
  if den == 0 then
    if num == 0 then 0x7FF8000000000000 else signBit ||| 0x7FF0000000000000
  else if num == 0 then
    signBit
  else
    let blNum := natBitLen num
    let blDen := natBitLen den
    let eGuess : Int := Int.ofNat blNum - Int.ofNat blDen
    if eGuess > 1025 then
      signBit ||| 0x7FF0000000000000
    else if eGuess < -1076 then
      signBit
    else
      let lhs := if eGuess >= 0 then num else num * pow2Fast eGuess.natAbs
      let rhs := if eGuess >= 0 then den * pow2Fast eGuess.toNat else den
      let eExact : Int := if lhs >= rhs then eGuess else eGuess - 1
      if eExact > 1023 then
        signBit ||| 0x7FF0000000000000
      else if eExact < -1075 then
        signBit
      else
        let qExp : Int := if eExact - 52 >= -1074 then eExact - 52 else -1074
        let scaledNum := if qExp >= 0 then num else num * pow2Fast qExp.natAbs
        let scaledDen := if qExp >= 0 then den * pow2Fast qExp.toNat else den
        let quot := scaledNum / scaledDen
        let rem := scaledNum % scaledDen
        let roundUp := rem * 2 > scaledDen || (rem * 2 == scaledDen && quot % 2 == 1)
        let sig0 := if roundUp then quot + 1 else quot
        if sig0 == 0 then
          signBit
        else if qExp == -1074 && sig0 < 4503599627370496 then
          signBit ||| (sig0.toUInt64 &&& 0x000FFFFFFFFFFFFF)
        else
          let (qFinal, sigFinal) :=
            if sig0 >= 9007199254740992 then (qExp + 1, sig0 / 2) else (qExp, sig0)
          let unbExp := qFinal + 52
          if unbExp > 1023 then
            signBit ||| 0x7FF0000000000000
          else if unbExp < -1022 then
            signBit
          else
            let biasedExp : UInt64 := ((unbExp + 1023).toNat &&& 0x7FF).toUInt64
            let mant52 : UInt64 := (sigFinal - 4503599627370496).toUInt64 &&& 0x000FFFFFFFFFFFFF
            signBit ||| (biasedExp <<< 52) ||| mant52

/-- Decode raw 64-bit IEEE-754 `UInt64` into its unique canonical `JsNum` constructor. -/
def fromIeee64Bits (bits : UInt64) : JsNum :=
  let neg : Bool := (bits >>> 63) == 1
  let biasedExp : Nat := ((bits >>> 52) &&& 0x7FF).toNat
  let mant52 : Nat := (bits &&& 0x000FFFFFFFFFFFFF).toNat
  if biasedExp == 0x7FF then
    if mant52 == 0 then (if neg then .negInf else .posInf) else .nan
  else if biasedExp == 0 && mant52 == 0 then
    if neg then .negZero else .finite 0
  else
    let sig : Nat := if biasedExp == 0 then mant52 else 4503599627370496 + mant52
    let exp2 : Int := if biasedExp == 0 then -1074 else Int.ofNat biasedExp - 1075
    if exp2 == 0 then
      let v : Int := Int.ofNat sig
      .finite (if neg then -v else v)
    else if exp2 < 0 && exp2 >= -52 then
      let sh := exp2.natAbs
      let p2 := pow2Fast sh
      if sig % p2 == 0 then
        let v : Int := Int.ofNat (sig / p2)
        .finite (if neg then -v else v)
      else
        .ieeeNonInt bits
    else
      .ieeeNonInt bits

/-- Encode any `JsNum` into its exact 64-bit IEEE-754 `UInt64` bit pattern. -/
def toIeee64Bits : JsNum → UInt64
  | .nan => 0x7FF8000000000000
  | .posInf => 0x7FF0000000000000
  | .negInf => 0xFFF0000000000000
  | .negZero => 0x8000000000000000
  | .ieeeNonInt bits => bits
  | .finite n =>
    if n == 0 then 0x0000000000000000
    else packRatIeee64 (n < 0) n.natAbs 1

/-- Canonicality predicate on `JsNum` (`true` iff `v` is the unique canonical `JsNum` for its IEEE-754 value). -/
def isCanonicalJsNum : JsNum → Bool
  | .finite n => n.natAbs <= 9007199254740991
  | .ieeeNonInt bits => fromIeee64Bits bits == .ieeeNonInt bits
  | .negZero | .posInf | .negInf | .nan => true

def canonicalizeJsNum : JsNum → JsNum
  | .nan => .nan
  | .posInf => .posInf
  | .negInf => .negInf
  | .negZero => .negZero
  | .finite n =>
    if n.natAbs <= 9007199254740991 then .finite n
    else fromIeee64Bits (packRatIeee64 (n < 0) n.natAbs 1)
  | .ieeeNonInt bits => fromIeee64Bits bits

def unpackFiniteNonZeroIeee64 (bits : UInt64) : Bool × Nat × Int :=
  let neg : Bool := (bits >>> 63) == 1
  let biasedExp : Nat := ((bits >>> 52) &&& 0x7FF).toNat
  let mant52 : Nat := (bits &&& 0x000FFFFFFFFFFFFF).toNat
  let sig : Nat := if biasedExp == 0 then mant52 else 4503599627370496 + mant52
  let exp2 : Int := if biasedExp == 0 then -1074 else Int.ofNat biasedExp - 1075
  (neg, sig, exp2)

def f64AddFiniteNonZero (b1 b2 : UInt64) : JsNum :=
  let (neg1, m1, e1) := unpackFiniteNonZeroIeee64 b1
  let (neg2, m2, e2) := unpackFiniteNonZeroIeee64 b2
  let (nHi, mHi, eHi, nLo, mLo, eLo) :=
    if e1 >= e2 then (neg1, m1, e1, neg2, m2, e2) else (neg2, m2, e2, neg1, m1, e1)
  let diff : Nat := (eHi - eLo).toNat
  -- Sticky clamp above 60 bits preserves exact IEEE-754 RNE rounding without large shifts!
  let (mHiS, mLoS, eBase) : Nat × Nat × Int :=
    if diff <= 60 then (mHi * pow2Fast diff, mLo, eLo)
    else (mHi * pow2Fast 60, 1, eHi - 60)
  let sumSigned : Int :=
    (if nHi then -Int.ofNat mHiS else Int.ofNat mHiS) +
    (if nLo then -Int.ofNat mLoS else Int.ofNat mLoS)
  if sumSigned == 0 then
    .finite 0
  else
    let resNeg := sumSigned < 0
    let resAbs := sumSigned.natAbs
    let num := if eBase >= 0 then resAbs * pow2Fast eBase.toNat else resAbs
    let den := if eBase >= 0 then 1 else pow2Fast eBase.natAbs
    fromIeee64Bits (packRatIeee64 resNeg num den)

def f64MulFiniteNonZero (b1 b2 : UInt64) : JsNum :=
  let (neg1, m1, e1) := unpackFiniteNonZeroIeee64 b1
  let (neg2, m2, e2) := unpackFiniteNonZeroIeee64 b2
  let resNeg := neg1 != neg2
  let mProd := m1 * m2
  let eProd := e1 + e2
  if eProd > 1024 then
    if resNeg then .negInf else .posInf
  else if eProd < -1190 then
    if resNeg then .negZero else .finite 0
  else
    let num := if eProd >= 0 then mProd * pow2Fast eProd.toNat else mProd
    let den := if eProd >= 0 then 1 else pow2Fast eProd.natAbs
    fromIeee64Bits (packRatIeee64 resNeg num den)

def f64DivFiniteNonZero (b1 b2 : UInt64) : JsNum :=
  let (neg1, m1, e1) := unpackFiniteNonZeroIeee64 b1
  let (neg2, m2, e2) := unpackFiniteNonZeroIeee64 b2
  let resNeg := neg1 != neg2
  let eDiff := e1 - e2
  if eDiff > 1080 then
    if resNeg then .negInf else .posInf
  else if eDiff < -1140 then
    if resNeg then .negZero else .finite 0
  else
    let num := if eDiff >= 0 then m1 * pow2Fast eDiff.toNat else m1
    let den := if eDiff >= 0 then m2 else m2 * pow2Fast eDiff.natAbs
    fromIeee64Bits (packRatIeee64 resNeg num den)

/-- Observational bit-pattern equality (distinguishes `-0.0` from `+0.0`, reflexive on `nan`). -/
def jsNumBitEq (a b : JsNum) : Bool := a == b

/-- ECMA-262 `===` strict numeric equality (`-0.0 === +0.0` is `true`, `NaN === NaN` is `false`!). -/
def jsNumStrictEq (a b : JsNum) : Bool :=
  let ca := canonicalizeJsNum a
  let cb := canonicalizeJsNum b
  match ca with
  | .nan => false
  | .posInf => match cb with | .posInf => true | _ => false
  | .negInf => match cb with | .negInf => true | _ => false
  | .negZero => match cb with | .negZero => true | .finite y => y == 0 | _ => false
  | .finite x =>
    match cb with
    | .negZero => x == 0
    | .finite y => x == y
    | _ => false
  | .ieeeNonInt bx => match cb with | .ieeeNonInt by_ => bx == by_ | _ => false

/-- Exact IEEE-754-2019 `binary64` RNE addition (`-0.0 + -0.0 = -0.0`, `-0.0 + +0.0 = +0.0`, `x + -0.0 = x`). -/
def jsNumAdd (a b : JsNum) : JsNum :=
  let ca := canonicalizeJsNum a
  let cb := canonicalizeJsNum b
  match ca with
  | .nan => .nan
  | .posInf =>
    match cb with
    | .nan | .negInf => .nan
    | _ => .posInf
  | .negInf =>
    match cb with
    | .nan | .posInf => .nan
    | _ => .negInf
  | .negZero =>
    match cb with
    | .nan => .nan
    | .posInf => .posInf
    | .negInf => .negInf
    | .negZero => .negZero
    | .finite y => .finite y
    | .ieeeNonInt b2 => .ieeeNonInt b2
  | .finite x =>
    match cb with
    | .nan => .nan
    | .posInf => .posInf
    | .negInf => .negInf
    | .negZero => .finite x
    | .finite y =>
      let s := x + y
      if s.natAbs <= 9007199254740991 then .finite s
      else f64AddFiniteNonZero (toIeee64Bits (.finite x)) (toIeee64Bits (.finite y))
    | .ieeeNonInt b2 =>
      if x == 0 then .ieeeNonInt b2
      else f64AddFiniteNonZero (toIeee64Bits (.finite x)) b2
  | .ieeeNonInt b1 =>
    match cb with
    | .nan => .nan
    | .posInf => .posInf
    | .negInf => .negInf
    | .negZero => .ieeeNonInt b1
    | .finite y =>
      if y == 0 then .ieeeNonInt b1
      else f64AddFiniteNonZero b1 (toIeee64Bits (.finite y))
    | .ieeeNonInt b2 => f64AddFiniteNonZero b1 b2

def jsNumNeg (a : JsNum) : JsNum :=
  match canonicalizeJsNum a with
  | .nan => .nan
  | .posInf => .negInf
  | .negInf => .posInf
  | .negZero => .finite 0
  | .finite n => if n == 0 then .negZero else .finite (-n)
  | .ieeeNonInt bits => .ieeeNonInt (bits ^^^ 0x8000000000000000)

def jsNumSub (a b : JsNum) : JsNum :=
  jsNumAdd a (jsNumNeg b)

def isJsNumNegSign : JsNum → Bool
  | .negZero | .negInf => true
  | .finite n => n < 0
  | .ieeeNonInt bits => (bits >>> 63) == 1
  | .posInf | .nan => false

def isJsNumZeroVal : JsNum → Bool
  | .negZero => true
  | .finite n => n == 0
  | _ => false

def jsNumMul (a b : JsNum) : JsNum :=
  let ca := canonicalizeJsNum a
  let cb := canonicalizeJsNum b
  if ca == .nan || cb == .nan then .nan
  else if (ca == .posInf || ca == .negInf) && isJsNumZeroVal cb then .nan
  else if isJsNumZeroVal ca && (cb == .posInf || cb == .negInf) then .nan
  else
    let resNeg := isJsNumNegSign ca != isJsNumNegSign cb
    if ca == .posInf || ca == .negInf || cb == .posInf || cb == .negInf then
      if resNeg then .negInf else .posInf
    else if isJsNumZeroVal ca || isJsNumZeroVal cb then
      if resNeg then .negZero else .finite 0
    else
      match ca with
      | .finite x =>
        match cb with
        | .finite y =>
          let p := x * y
          if p.natAbs <= 9007199254740991 then .finite p
          else f64MulFiniteNonZero (toIeee64Bits (.finite x)) (toIeee64Bits (.finite y))
        | .ieeeNonInt b2 => f64MulFiniteNonZero (toIeee64Bits (.finite x)) b2
        | _ => .nan
      | .ieeeNonInt b1 => f64MulFiniteNonZero b1 (toIeee64Bits cb)
      | _ => .nan

/-- Exact IEEE-754-2019 `binary64` RNE division (`1 / -0.0 = -Inf`, `1 / 3 = 0x3FD5555555555555`, `1 / 49 = 0x3F94E5E0A72F0539`). -/
def jsNumDivSignProbe (num denom : JsNum) : JsNum :=
  let ca := canonicalizeJsNum num
  let cb := canonicalizeJsNum denom
  if ca == .nan || cb == .nan then .nan
  else if isJsNumZeroVal ca && isJsNumZeroVal cb then .nan
  else if (ca == .posInf || ca == .negInf) && (cb == .posInf || cb == .negInf) then .nan
  else
    let resNeg := isJsNumNegSign ca != isJsNumNegSign cb
    if ca == .posInf || ca == .negInf then
      if resNeg then .negInf else .posInf
    else if cb == .posInf || cb == .negInf then
      if resNeg then .negZero else .finite 0
    else if isJsNumZeroVal cb then
      if resNeg then .negInf else .posInf
    else if isJsNumZeroVal ca then
      if resNeg then .negZero else .finite 0
    else
      match ca with
      | .finite x =>
        match cb with
        | .finite y =>
          if x.tmod y == 0 && (x.tdiv y).natAbs <= 9007199254740991 then .finite (x.tdiv y)
          else f64DivFiniteNonZero (toIeee64Bits (.finite x)) (toIeee64Bits (.finite y))
        | .ieeeNonInt b2 => f64DivFiniteNonZero (toIeee64Bits (.finite x)) b2
        | _ => .nan
      | .ieeeNonInt b1 => f64DivFiniteNonZero b1 (toIeee64Bits cb)
      | _ => .nan

/-! ## 4. ECMA-262 `ToUint32` / `ToInt32` & Shift-Masked Bitwise Operations -/

def modPow32 (n : Int) : Nat :=
  Int.toNat (n.emod 4294967296)

/-- ECMA-262 §7.1.7 `ToUint32`: truncates finite `binary64` toward zero, maps `NaN`/`±Inf`/`±0` to `0`, and wraps mod `2^32`. -/
def jsToUint32 (v : JsNum) : Nat :=
  match canonicalizeJsNum v with
  | .finite n => modPow32 n
  | .ieeeNonInt bits =>
    let (neg, sig, exp2) := unpackFiniteNonZeroIeee64 bits
    let rem32 : Nat :=
      if exp2 < -52 || exp2 >= 84 then 0
      else if exp2 < 0 then (sig / pow2Fast exp2.natAbs) % 4294967296
      else (sig * pow2Fast exp2.toNat) % 4294967296
    if rem32 == 0 then 0 else if neg then 4294967296 - rem32 else rem32
  | _ => 0

def wrapUint32ToInt32 (u : Nat) : Int :=
  let m := u % 4294967296
  if m < 2147483648 then Int.ofNat m else Int.ofNat m - 4294967296

/-- ECMA-262 §7.1.6 `ToInt32`: maps `[0, 2^31 - 1]` to `u`, and `[2^31, 2^32 - 1]` to `u - 2^32`. -/
def jsToInt32 (v : JsNum) : Int :=
  wrapUint32ToInt32 (jsToUint32 v)

/-- Masked 5-bit shift count `(ToUint32(b) % 32) < 32` (never triggers C++20 `[expr.shift]` UB!). -/
def jsShiftCount31 (b : JsNum) : Nat :=
  (jsToUint32 b) % 32

inductive BitOp where
  | bitorZero
  | bitAnd
  | bitOr
  | bitXor
  | shl
  | shrSigned
  | shrUnsigned
  deriving DecidableEq, Repr

def evalBitOp (op : BitOp) (lhs rhs : JsNum) : JsNum :=
  let s := jsShiftCount31 rhs
  match op with
  | .bitorZero => .finite (jsToInt32 lhs)
  | .bitAnd => .finite (wrapUint32ToInt32 ((jsToUint32 lhs) &&& (jsToUint32 rhs)))
  | .bitOr => .finite (wrapUint32ToInt32 ((jsToUint32 lhs) ||| (jsToUint32 rhs)))
  | .bitXor => .finite (wrapUint32ToInt32 ((jsToUint32 lhs) ^^^ (jsToUint32 rhs)))
  | .shl =>
    let raw := (jsToUint32 lhs * (2 ^ s)) % 4294967296
    .finite (wrapUint32ToInt32 raw)
  | .shrSigned =>
    .finite ((jsToInt32 lhs).fdiv (Int.ofNat (2 ^ s)))
  | .shrUnsigned =>
    .finite (Int.ofNat ((jsToUint32 lhs) / (2 ^ s)))

/-! ## 5. Rattle `compact.rt` Canonical 1/5-Byte `UInt32` Codec & `'Z'`-Escaped Identifiers -/

def encodeCompactU32 (n : UInt32) : List UInt8 :=
  let v := n.toNat
  if v < 255 then
    [UInt8.ofNat v]
  else
    let b0 := UInt8.ofNat (v % 256)
    let b1 := UInt8.ofNat ((v / 256) % 256)
    let b2 := UInt8.ofNat ((v / 65536) % 256)
    let b3 := UInt8.ofNat ((v / 16777216) % 256)
    [255, b0, b1, b2, b3]

def decodeCompactU32 (bs : List UInt8) (skipCanonicalCheck : Bool) : Option (UInt32 × List UInt8) :=
  match bs with
  | [] => none
  | first :: rest =>
    if first.toNat < 255 then
      some (UInt32.ofNat first.toNat, rest)
    else
      match rest with
      | b0 :: b1 :: b2 :: b3 :: tail =>
        let v := b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216
        if !skipCanonicalCheck && v < 255 then
          none
        else
          some (UInt32.ofNat v, tail)
      | _ => none

/-- `ids.rt` `ClaimsOriginTable` slot registration (`fnv64OffsetBasis` reserved + collision refusal). -/
def lookupOrigin : List (Nat × String) → Nat → Option String
  | [], _ => none
  | (k, v) :: rest, target => if k == target then some v else lookupOrigin rest target

def claimOriginSlot (tbl : List (Nat × String)) (iid : Nat) (origin : String) (ignoreFault : Bool) :
    Option (List (Nat × String)) :=
  if iid == fnv64OffsetBasis then
    none
  else
    match lookupOrigin tbl iid with
    | none => some ((iid, origin) :: tbl)
    | some existing =>
      if ignoreFault || existing == origin then some tbl else none

/-- Pure kernel-reducible ASCII byte conversion (`0` `@[extern]` `ByteArray` FFI calls!). -/
def asciiBytesOfString (s : String) : List UInt8 :=
  s.data.map fun c => UInt8.ofNat c.toNat

def stringOfAsciiBytes (bs : List UInt8) : String :=
  ⟨bs.map fun b => Char.ofNat b.toNat⟩

/-- Bijective `'Z'`-escaped identifier encoder (`cpp_emitter.rs` & `csharp_emitter.rs`). -/
def isIdentPassByte (b : UInt8) : Bool :=
  let n := b.toNat
  (48 ≤ n && n ≤ 57) || (97 ≤ n && n ≤ 122) || (65 ≤ n && n ≤ 89)

def hexDigitByte (nib : Nat) : UInt8 :=
  if nib < 10 then UInt8.ofNat (48 + nib) else UInt8.ofNat (97 + (nib - 10))

def unhexDigitByte (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 97 ≤ n && n ≤ 102 then some (n - 97 + 10)
  else none

def sanitizeStepZ (prevUnderscore : Bool) (b : UInt8) : List UInt8 × Bool :=
  if b == 90 then -- 'Z'
    ([90, 90], false)
  else if b == 95 then -- '_'
    if prevUnderscore then ([90, 53, 102], false) -- "Z5f"
    else ([95], true)
  else if isIdentPassByte b then
    ([b], false)
  else
    let v := b.toNat
    ([90, hexDigitByte (v / 16), hexDigitByte (v % 16)], false)

def sanitizeLoopZ (prevUnderscore : Bool) : List UInt8 → List UInt8
  | [] => []
  | b :: rest =>
    let step := sanitizeStepZ prevUnderscore b
    step.1 ++ sanitizeLoopZ step.2 rest

def sanitizeIdentZ (raw : List UInt8) : List UInt8 :=
  sanitizeLoopZ true raw

def containsDoubleUnderscore : List UInt8 → Bool
  | a :: b :: rest => (a == 95 && b == 95) || containsDoubleUnderscore (b :: rest)
  | _ => false

inductive UnsanState where
  | normal
  | sawZ
  | sawZHexHi (hi : Nat)
  deriving DecidableEq, Repr

def unsanitizeStepZ : UnsanState → List UInt8 → Option (List UInt8)
  | .normal, [] => some []
  | .sawZ, [] => none
  | .sawZHexHi _, [] => none
  | .normal, b :: rest =>
    if b == 90 then unsanitizeStepZ .sawZ rest
    else
      match unsanitizeStepZ .normal rest with
      | some out => some (b :: out)
      | none => none
  | .sawZ, b :: rest =>
    if b == 90 then
      match unsanitizeStepZ .normal rest with
      | some out => some (90 :: out)
      | none => none
    else
      match unhexDigitByte b with
      | some hi => unsanitizeStepZ (.sawZHexHi hi) rest
      | none => none
  | .sawZHexHi hi, b :: rest =>
    match unhexDigitByte b, unsanitizeStepZ .normal rest with
    | some lo, some out => some (UInt8.ofNat (hi * 16 + lo) :: out)
    | _, _ => none

def unsanitizeLoopZ (bs : List UInt8) : Option (List UInt8) :=
  unsanitizeStepZ .normal bs

def unsanitizeIdentZ (san : List UInt8) : Option (List UInt8) :=
  if containsDoubleUnderscore san then none
  else
    match unsanitizeLoopZ san with
    | some out => if sanitizeIdentZ out == san then some out else none
    | none => none

/-! ## 6. NUL-Safe C++20 & `U+2028`-Safe C# 13 String Literal Codecs (`T08`) -/

inductive StrScalar where
  | asciiPrintable (code : Nat)
  | nulByte
  | ctrlByte (code : Nat)
  | unicodeLineSep2028
  deriving DecidableEq, Repr

inductive CppStrConstructor where
  | cstrNullTerminated (escaped : List StrScalar)
  | explicitLen (escaped : List StrScalar) (byteLen : Nat)
  deriving DecidableEq, Repr

def takeUntilNul : List StrScalar → List StrScalar
  | [] => []
  | .nulByte :: _ => []
  | c :: rest => c :: takeUntilNul rest

def emitCppStrSafe (s : List StrScalar) : CppStrConstructor :=
  if s.contains .nulByte then .explicitLen s s.length else .cstrNullTerminated s

def evalCppStrConstructor : CppStrConstructor → List StrScalar
  | .cstrNullTerminated esc => takeUntilNul esc
  | .explicitLen esc n => esc.take n

def csNeedsUnicodeHexEscape : StrScalar → Bool
  | .asciiPrintable _ => false
  | .nulByte | .ctrlByte _ | .unicodeLineSep2028 => true

inductive CsStrToken where
  | rawChar (sc : StrScalar)
  | hexEscaped4 (sc : StrScalar)
  deriving DecidableEq, Repr

def emitCsStrSafe (s : List StrScalar) : List CsStrToken :=
  s.map fun sc => if csNeedsUnicodeHexEscape sc then .hexEscaped4 sc else .rawChar sc

def roslynDecodeCsStr : List CsStrToken → Option (List StrScalar)
  | [] => some []
  | .rawChar sc :: rest =>
    if csNeedsUnicodeHexEscape sc then none
    else Option.map (sc :: ·) (roslynDecodeCsStr rest)
  | .hexEscaped4 sc :: rest =>
    Option.map (sc :: ·) (roslynDecodeCsStr rest)

/-! ## 7. Lossless `BJR1` CST Partition & MIR-Coupled Token Stream (`CV-2`, `CV-4`, `CV-5`) -/

structure CstPiece where
  leadingTrivia : List UInt8
  tokenBytes : List UInt8
  deriving DecidableEq, Repr

structure LosslessCst where
  hasBom : Bool
  crlfMode : Bool
  pieces : List CstPiece
  trailingTrivia : List UInt8
  deriving DecidableEq, Repr

def bomPrefixBytes : List UInt8 := [0xEF, 0xBB, 0xBF]

def renderPieces : List CstPiece → List UInt8
  | [] => []
  | p :: ps => p.leadingTrivia ++ p.tokenBytes ++ renderPieces ps

def renderLosslessCst (cst : LosslessCst) : List UInt8 :=
  (if cst.hasBom then bomPrefixBytes else []) ++ renderPieces cst.pieces ++ cst.trailingTrivia

def hasCrlfPair : List UInt8 → Bool
  | 13 :: 10 :: _ => true
  | _ :: rest => hasCrlfPair rest
  | [] => false

def hasBareLfByte (prevWasCr : Bool) : List UInt8 → Bool
  | [] => false
  | b :: rest =>
    if b == 10 && !prevWasCr then true
    else hasBareLfByte (b == 13) rest

def isConsistentCrlfFlag (cst : LosslessCst) : Bool :=
  let postBom := renderPieces cst.pieces ++ cst.trailingTrivia
  cst.crlfMode == (hasCrlfPair postBom && !hasBareLfByte false postBom)

def packBjr1Flags (crlfMode hasBom : Bool) : UInt8 :=
  let b0 : Nat := if crlfMode then 1 else 0
  let b1 : Nat := if hasBom then 2 else 0
  UInt8.ofNat (b0 + b1)

def unpackBjr1Flags (flags : UInt8) : Option (Bool × Bool) :=
  let v := flags.toNat
  if v ≥ 4 then none
  else some (v % 2 == 1, (v / 2) % 2 == 1)

inductive Bjr1TokCode where
  | kwOp (opcode : UInt8)
  | identPoolRef (idx : Nat)
  | numPoolRef (idx : Nat)
  | strPoolRef (idx : Nat)
  | rawFramed (bs : List UInt8)
  deriving DecidableEq, Repr

structure EncodedCstPiece where
  leadingTrivia : List UInt8
  code : Bjr1TokCode
  deriving DecidableEq, Repr

structure MirPools where
  idents : List (List UInt8)
  nums : List (List UInt8)
  strs : List (List UInt8)
  deriving DecidableEq, Repr

structure Bjr1Payload where
  flags : UInt8
  declaredAxioms : List String
  encodedPieces : List EncodedCstPiece
  trailingTrivia : List UInt8
  varintFrames : List (List UInt8) := []
  deriving DecidableEq, Repr

structure Bjr1Footer where
  targetLang : String
  optTier : String
  sealValid : Bool
  payload : Bjr1Payload
  deriving DecidableEq, Repr

/-! ## 8. Distinct 4-Language ASTs (`JsUnit`, `MirUnit`, `Cpp20Unit`, `CSharp13Unit`) & Evaluators -/

inductive ArithBinOp where
  | add
  | sub
  | mul
  | divSign
  | strictEq
  deriving DecidableEq, Repr

def evalArithBin (op : ArithBinOp) (l r : JsNum) : JsNum :=
  match op with
  | .add => jsNumAdd l r
  | .sub => jsNumSub l r
  | .mul => jsNumMul l r
  | .divSign => jsNumDivSignProbe l r
  | .strictEq => if jsNumStrictEq l r then .finite 1 else .finite 0

/-- Surface Typed JS expressions. -/
inductive JsExpr where
  | lit (v : JsNum)
  | var (name : String)
  | arith (op : ArithBinOp) (lhs rhs : JsExpr)
  | bit (op : BitOp) (lhs rhs : JsExpr)
  | arrGet (elems : List JsNum) (idx : JsExpr)
  | callSub2 (fnParam1 fnParam2 : String) (arg1 arg2 : JsExpr)
  deriving DecidableEq, Repr

/-- Surface Typed JS statements (including `const`/`let` polarity, mutable closure cell, and `for`-step `continue`). -/
inductive JsStmt where
  | varDecl (name : String) (isConst : Bool) (capturedMutable : Bool) (init : JsExpr)
  | assignVar (name : String) (rhs : JsExpr)
  | bumpCapturedTwice (cellVar : String) (delta : JsNum)
  | countOddForContinue (dstVar : String) (limit : Nat) (runStepOnContinue : Bool)
  | printExpr (e : JsExpr)
  | ret (e : JsExpr)
  deriving DecidableEq, Repr

/-- Structured `JS-MIR` expressions (distinct type from `JsExpr`, `CppExpr`, `CsExpr`!). -/
inductive MirExpr where
  | mirLit (v : JsNum)
  | mirVar (slot : String)
  | mirCellGet (slot : String)
  | mirArith (op : ArithBinOp) (lhs rhs : MirExpr)
  | mirBit (op : BitOp) (lhs rhs : MirExpr)
  | mirArrGetChecked (elems : List JsNum) (idx : MirExpr)
  | mirCallSub2 (p1 p2 : String) (a1 a2 : MirExpr)
  deriving DecidableEq, Repr

inductive MirStmt where
  | mirLetVal (slot : String) (immutable : Bool) (init : MirExpr)
  | mirAllocCell (slot : String) (immutable : Bool) (init : MirExpr)
  | mirAssignVal (slot : String) (rhs : MirExpr)
  | mirCellSet (slot : String) (rhs : MirExpr)
  | mirCloBumpTwice (slot : String) (unboxedBug : Bool) (delta : JsNum)
  | mirWhileContinueOdd (dstSlot : String) (limit : Nat) (stepRunsOnContinue : Bool)
  | mirPrint (e : MirExpr)
  | mirRet (e : MirExpr)
  deriving DecidableEq, Repr

/-- Freestanding C++20 target expressions (modeling `(-0.0)`, `js_shl`, `js_shr_s`, `js_shr_u`, `js_arr_get<T>`). -/
inductive CppExpr where
  | cppNum (v : JsNum) (emitsNegZeroParen : Bool)
  | cppVar (vSym : String)
  | cppFieldVal (vSym : String)
  | cppArith (op : ArithBinOp) (lhs rhs : CppExpr)
  | cppBitIntrinsic (op : BitOp) (masked31 : Bool) (lhs rhs : CppExpr)
  | cppArrGet (elems : List JsNum) (boundsChecked : Bool) (idx : CppExpr)
  | cppCallSub2 (p1 p2 : String) (a1 a2 : CppExpr)
  deriving DecidableEq, Repr

inductive CppStmt where
  | cppLetVal (vSym : String) (isConst : Bool) (init : CppExpr)
  | cppLetSharedCell (vSym : String) (isConst : Bool) (init : CppExpr)
  | cppAssign (vSym : String) (rhs : CppExpr)
  | cppCellWrite (vSym : String) (rhs : CppExpr)
  | cppLambdaBumpTwice (vSym : String) (byValueBug : Bool) (delta : JsNum)
  | cppForContinueOdd (vSym : String) (limit : Nat) (hasStepClause : Bool)
  | cppCoutPrint (e : CppExpr)
  | cppReturn (e : CppExpr)
  deriving DecidableEq, Repr

/-- Self-contained C# 13 target expressions (`JsRt.Shl`, `JsRt.ShrS`, `JsRt.ShrU`, `JsRt.ArrGet<T>`). -/
inductive CsExpr where
  | csNum (v : JsNum) (emitsNegZeroParen : Bool)
  | csVar (vSym : String)
  | csFieldVal (vSym : String)
  | csArith (op : ArithBinOp) (lhs rhs : CsExpr)
  | csJsRtBit (op : BitOp) (masked31 : Bool) (lhs rhs : CsExpr)
  | csJsRtArrGet (elems : List JsNum) (boundsChecked : Bool) (idx : CsExpr)
  | csCallSub2 (p1 p2 : String) (a1 a2 : CsExpr)
  deriving DecidableEq, Repr

inductive CsStmt where
  | csLetVal (vSym : String) (isReadonly : Bool) (init : CsExpr)
  | csLetCellObj (vSym : String) (isReadonly : Bool) (init : CsExpr)
  | csAssign (vSym : String) (rhs : CsExpr)
  | csCellWrite (vSym : String) (rhs : CsExpr)
  | csFuncBumpTwice (vSym : String) (byValueBug : Bool) (delta : JsNum)
  | csForContinueOdd (vSym : String) (limit : Nat) (hasStepClause : Bool)
  | csWriteLine (e : CsExpr)
  | csReturn (e : CsExpr)
  deriving DecidableEq, Repr

/-! ## 9. Rattle 6-State Process Execution Outcome & Runtime State -/

inductive ExecStatus where
  | running
  | deadlocked
  | panicked
  | overflowed
  | exitedZero
  | crashed
  deriving DecidableEq, Repr

structure ExecOutcome where
  status : ExecStatus
  returnVal : Option JsNum
  trace : List JsNum
  deriving DecidableEq, Repr

def nonVacuousProgress (o : ExecOutcome) : Bool :=
  (o.status == .exitedZero && o.returnVal.isSome) || (o.status == .panicked && o.returnVal.isNone)

structure EvalEnv where
  inputX : JsNum
  inputY : JsNum
  deriving DecidableEq, Repr

structure VarSlotVal where
  val : JsNum
  isImmutable : Bool
  isBoxedCell : Bool
  deriving DecidableEq, Repr

abbrev Store := List (String × VarSlotVal)

def lookupStore : Store → String → Option VarSlotVal
  | [], _ => none
  | (k, v) :: rest, target => if k == target then some v else lookupStore rest target

def upsertStore : Store → String → VarSlotVal → Store
  | [], k, v => [(k, v)]
  | (k0, v0) :: rest, k, v =>
    if k0 == k then (k, v) :: rest else (k0, v0) :: upsertStore rest k v

def checkedIndexLookup (elems : List JsNum) (idx : JsNum) : Option JsNum :=
  match canonicalizeJsNum idx with
  | .finite i =>
    if i < 0 then none
    else
      let u := Int.toNat i
      elems[u]?
  | .negZero => elems[0]?
  | _ => none

def sumOddUpTo : Nat → Int
  | 0 => 0
  | k + 1 =>
    let prev := sumOddUpTo k
    if k % 2 == 1 then prev + Int.ofNat k else prev

/-! ### 9A. Independent Surface Typed JS Evaluator (`evalJsUnit`) -/

inductive ExprRes where
  | val (v : JsNum)
  | panickedTrap
  | crashedUb
  deriving DecidableEq, Repr

def evalJsExpr (env : EvalEnv) (st : Store) : JsExpr → ExprRes
  | .lit v => .val v
  | .var nm =>
    if nm == "inputX" then .val env.inputX
    else if nm == "inputY" then .val env.inputY
    else match lookupStore st nm with
      | some sl => .val sl.val
      | none => .crashedUb
  | .arith op l r =>
    match evalJsExpr env st l with
    | .panickedTrap => .panickedTrap
    | .crashedUb => .crashedUb
    | .val vl =>
      match evalJsExpr env st r with
      | .panickedTrap => .panickedTrap
      | .crashedUb => .crashedUb
      | .val vr => .val (evalArithBin op vl vr)
  | .bit op l r =>
    match evalJsExpr env st l with
    | .panickedTrap => .panickedTrap
    | .crashedUb => .crashedUb
    | .val vl =>
      match evalJsExpr env st r with
      | .panickedTrap => .panickedTrap
      | .crashedUb => .crashedUb
      | .val vr => .val (evalBitOp op vl vr)
  | .arrGet elems idxE =>
    match evalJsExpr env st idxE with
    | .panickedTrap => .panickedTrap
    | .crashedUb => .crashedUb
    | .val vIdx =>
      match checkedIndexLookup elems vIdx with
      | some elem => .val elem
      | none => .panickedTrap
  | .callSub2 p1 p2 a1 a2 =>
    if p1 == p2 then .crashedUb
    else
      match evalJsExpr env st a1 with
      | .panickedTrap => .panickedTrap
      | .crashedUb => .crashedUb
      | .val v1 =>
        match evalJsExpr env st a2 with
        | .panickedTrap => .panickedTrap
        | .crashedUb => .crashedUb
        | .val v2 => .val (jsNumSub v1 v2)

def evalJsStmts (env : EvalEnv) (st : Store) (trace : List JsNum) : List JsStmt → ExecOutcome
  | [] => { status := .exitedZero, returnVal := some (.finite 0), trace }
  | s :: rest =>
    match s with
    | .varDecl nm isConst capMut initE =>
      match evalJsExpr env st initE with
      | .panickedTrap => { status := .panicked, returnVal := none, trace }
      | .crashedUb => { status := .crashed, returnVal := none, trace }
      | .val v =>
        if isConst && capMut then
          { status := .crashed, returnVal := none, trace }
        else
          let st' := upsertStore st nm { val := v, isImmutable := isConst, isBoxedCell := capMut }
          evalJsStmts env st' trace rest
    | .assignVar nm rhsE =>
      match lookupStore st nm with
      | none => { status := .crashed, returnVal := none, trace }
      | some sl =>
        if sl.isImmutable then { status := .crashed, returnVal := none, trace }
        else
          match evalJsExpr env st rhsE with
          | .panickedTrap => { status := .panicked, returnVal := none, trace }
          | .crashedUb => { status := .crashed, returnVal := none, trace }
          | .val v =>
            let st' := upsertStore st nm { sl with val := v }
            evalJsStmts env st' trace rest
    | .bumpCapturedTwice cellVar delta =>
      match lookupStore st cellVar with
      | none => { status := .crashed, returnVal := none, trace }
      | some sl =>
        if sl.isImmutable then { status := .crashed, returnVal := none, trace }
        else
          let v1 := jsNumAdd sl.val delta
          let v2 := jsNumAdd v1 delta
          let st' := upsertStore st cellVar { sl with val := v2 }
          evalJsStmts env st' trace rest
    | .countOddForContinue dstVar limit runStep =>
      if !runStep && limit > 0 then
        { status := .overflowed, returnVal := none, trace }
      else
        match lookupStore st dstVar with
        | none => { status := .crashed, returnVal := none, trace }
        | some sl =>
          if sl.isImmutable then { status := .crashed, returnVal := none, trace }
          else
            let st' := upsertStore st dstVar { sl with val := .finite (sumOddUpTo limit) }
            evalJsStmts env st' trace rest
    | .printExpr e =>
      match evalJsExpr env st e with
      | .panickedTrap => { status := .panicked, returnVal := none, trace }
      | .crashedUb => { status := .crashed, returnVal := none, trace }
      | .val v => evalJsStmts env st (trace ++ [v]) rest
    | .ret e =>
      match evalJsExpr env st e with
      | .panickedTrap => { status := .panicked, returnVal := none, trace }
      | .crashedUb => { status := .crashed, returnVal := none, trace }
      | .val v => { status := .exitedZero, returnVal := some v, trace }

/-! ### 9B. Independent `JS-MIR` Evaluator (`evalMirUnit`) -/

def evalMirExpr (env : EvalEnv) (st : Store) : MirExpr → ExprRes
  | .mirLit v => .val v
  | .mirVar slot =>
    if slot == "p_inputX" then .val env.inputX
    else if slot == "p_inputY" then .val env.inputY
    else match lookupStore st slot with
      | some sl => if sl.isBoxedCell then .crashedUb else .val sl.val
      | none => .crashedUb
  | .mirCellGet slot =>
    match lookupStore st slot with
    | some sl => if sl.isBoxedCell then .val sl.val else .crashedUb
    | none => .crashedUb
  | .mirArith op l r =>
    match evalMirExpr env st l with
    | .panickedTrap => .panickedTrap
    | .crashedUb => .crashedUb
    | .val vl =>
      match evalMirExpr env st r with
      | .panickedTrap => .panickedTrap
      | .crashedUb => .crashedUb
      | .val vr => .val (evalArithBin op vl vr)
  | .mirBit op l r =>
    match evalMirExpr env st l with
    | .panickedTrap => .panickedTrap
    | .crashedUb => .crashedUb
    | .val vl =>
      match evalMirExpr env st r with
      | .panickedTrap => .panickedTrap
      | .crashedUb => .crashedUb
      | .val vr => .val (evalBitOp op vl vr)
  | .mirArrGetChecked elems idxE =>
    match evalMirExpr env st idxE with
    | .panickedTrap => .panickedTrap
    | .crashedUb => .crashedUb
    | .val vIdx =>
      match checkedIndexLookup elems vIdx with
      | some elem => .val elem
      | none => .panickedTrap
  | .mirCallSub2 p1 p2 a1 a2 =>
    if p1 == p2 then .crashedUb
    else
      match evalMirExpr env st a1 with
      | .panickedTrap => .panickedTrap
      | .crashedUb => .crashedUb
      | .val v1 =>
        match evalMirExpr env st a2 with
        | .panickedTrap => .panickedTrap
        | .crashedUb => .crashedUb
        | .val v2 => .val (jsNumSub v1 v2)

def evalMirStmts (env : EvalEnv) (st : Store) (trace : List JsNum) : List MirStmt → ExecOutcome
  | [] => { status := .exitedZero, returnVal := some (.finite 0), trace }
  | s :: rest =>
    match s with
    | .mirLetVal slot imm initE =>
      match evalMirExpr env st initE with
      | .panickedTrap => { status := .panicked, returnVal := none, trace }
      | .crashedUb => { status := .crashed, returnVal := none, trace }
      | .val v =>
        let st' := upsertStore st slot { val := v, isImmutable := imm, isBoxedCell := false }
        evalMirStmts env st' trace rest
    | .mirAllocCell slot imm initE =>
      if imm then { status := .crashed, returnVal := none, trace }
      else
        match evalMirExpr env st initE with
        | .panickedTrap => { status := .panicked, returnVal := none, trace }
        | .crashedUb => { status := .crashed, returnVal := none, trace }
        | .val v =>
          let st' := upsertStore st slot { val := v, isImmutable := false, isBoxedCell := true }
          evalMirStmts env st' trace rest
    | .mirAssignVal slot rhsE =>
      match lookupStore st slot with
      | none => { status := .crashed, returnVal := none, trace }
      | some sl =>
        if sl.isImmutable || sl.isBoxedCell then { status := .crashed, returnVal := none, trace }
        else
          match evalMirExpr env st rhsE with
          | .panickedTrap => { status := .panicked, returnVal := none, trace }
          | .crashedUb => { status := .crashed, returnVal := none, trace }
          | .val v =>
            let st' := upsertStore st slot { sl with val := v }
            evalMirStmts env st' trace rest
    | .mirCellSet slot rhsE =>
      match lookupStore st slot with
      | none => { status := .crashed, returnVal := none, trace }
      | some sl =>
        if !sl.isBoxedCell || sl.isImmutable then { status := .crashed, returnVal := none, trace }
        else
          match evalMirExpr env st rhsE with
          | .panickedTrap => { status := .panicked, returnVal := none, trace }
          | .crashedUb => { status := .crashed, returnVal := none, trace }
          | .val v =>
            let st' := upsertStore st slot { sl with val := v }
            evalMirStmts env st' trace rest
    | .mirCloBumpTwice slot unboxedBug delta =>
      match lookupStore st slot with
      | none => { status := .crashed, returnVal := none, trace }
      | some sl =>
        if !sl.isBoxedCell || sl.isImmutable then { status := .crashed, returnVal := none, trace }
        else
          let v1 := jsNumAdd sl.val delta
          let vFinal := if unboxedBug then v1 else jsNumAdd v1 delta
          let st' := upsertStore st slot { sl with val := vFinal }
          evalMirStmts env st' trace rest
    | .mirWhileContinueOdd dstSlot limit stepRuns =>
      if !stepRuns && limit > 0 then
        { status := .overflowed, returnVal := none, trace }
      else
        match lookupStore st dstSlot with
        | none => { status := .crashed, returnVal := none, trace }
        | some sl =>
          if sl.isImmutable || sl.isBoxedCell then { status := .crashed, returnVal := none, trace }
          else
            let st' := upsertStore st dstSlot { sl with val := .finite (sumOddUpTo limit) }
            evalMirStmts env st' trace rest
    | .mirPrint e =>
      match evalMirExpr env st e with
      | .panickedTrap => { status := .panicked, returnVal := none, trace }
      | .crashedUb => { status := .crashed, returnVal := none, trace }
      | .val v => evalMirStmts env st (trace ++ [v]) rest
    | .mirRet e =>
      match evalMirExpr env st e with
      | .panickedTrap => { status := .panicked, returnVal := none, trace }
      | .crashedUb => { status := .crashed, returnVal := none, trace }
      | .val v => { status := .exitedZero, returnVal := some v, trace }

/-! ### 9C. Independent C++20 Target Evaluator (`evalCpp20Unit`) -/

def evalCppExpr (env : EvalEnv) (st : Store) : CppExpr → ExprRes
  | .cppNum v emitsNegZ =>
    match v with
    | .negZero => .val (if emitsNegZ then .negZero else .finite 0)
    | other => .val other
  | .cppVar vSym =>
    if vSym == "v_p_inputX" then .val env.inputX
    else if vSym == "v_p_inputY" then .val env.inputY
    else match lookupStore st vSym with
      | some sl => if sl.isBoxedCell then .crashedUb else .val sl.val
      | none => .crashedUb
  | .cppFieldVal vSym =>
    match lookupStore st vSym with
    | some sl => if sl.isBoxedCell then .val sl.val else .crashedUb
    | none => .crashedUb
  | .cppArith op l r =>
    match evalCppExpr env st l with
    | .panickedTrap => .panickedTrap
    | .crashedUb => .crashedUb
    | .val vl =>
      match evalCppExpr env st r with
      | .panickedTrap => .panickedTrap
      | .crashedUb => .crashedUb
      | .val vr => .val (evalArithBin op vl vr)
  | .cppBitIntrinsic op masked31 l r =>
    match evalCppExpr env st l with
    | .panickedTrap => .panickedTrap
    | .crashedUb => .crashedUb
    | .val vl =>
      match evalCppExpr env st r with
      | .panickedTrap => .panickedTrap
      | .crashedUb => .crashedUb
      | .val vr =>
        -- Unmasked C++20 shift (`>= 32`) is `[expr.shift]` Undefined Behavior (`crashedUb`)!
        if !masked31 && op != .bitorZero && jsToUint32 vr ≥ 32 then .crashedUb
        else .val (evalBitOp op vl vr)
  | .cppArrGet elems boundsChecked idxE =>
    match evalCppExpr env st idxE with
    | .panickedTrap => .panickedTrap
    | .crashedUb => .crashedUb
    | .val vIdx =>
      match checkedIndexLookup elems vIdx with
      | some elem => .val elem
      | none => if boundsChecked then .panickedTrap else .crashedUb
  | .cppCallSub2 p1 p2 a1 a2 =>
    if p1 == p2 then .crashedUb
    else
      match evalCppExpr env st a1 with
      | .panickedTrap => .panickedTrap
      | .crashedUb => .crashedUb
      | .val v1 =>
        match evalCppExpr env st a2 with
        | .panickedTrap => .panickedTrap
        | .crashedUb => .crashedUb
        | .val v2 => .val (jsNumSub v1 v2)

def evalCppStmts (env : EvalEnv) (st : Store) (trace : List JsNum) : List CppStmt → ExecOutcome
  | [] => { status := .exitedZero, returnVal := some (.finite 0), trace }
  | s :: rest =>
    match s with
    | .cppLetVal vSym isConst initE =>
      match evalCppExpr env st initE with
      | .panickedTrap => { status := .panicked, returnVal := none, trace }
      | .crashedUb => { status := .crashed, returnVal := none, trace }
      | .val v =>
        let st' := upsertStore st vSym { val := v, isImmutable := isConst, isBoxedCell := false }
        evalCppStmts env st' trace rest
    | .cppLetSharedCell vSym isConst initE =>
      if isConst then { status := .crashed, returnVal := none, trace }
      else
        match evalCppExpr env st initE with
        | .panickedTrap => { status := .panicked, returnVal := none, trace }
        | .crashedUb => { status := .crashed, returnVal := none, trace }
        | .val v =>
          let st' := upsertStore st vSym { val := v, isImmutable := false, isBoxedCell := true }
          evalCppStmts env st' trace rest
    | .cppAssign vSym rhsE =>
      match lookupStore st vSym with
      | none => { status := .crashed, returnVal := none, trace }
      | some sl =>
        if sl.isImmutable || sl.isBoxedCell then { status := .crashed, returnVal := none, trace }
        else
          match evalCppExpr env st rhsE with
          | .panickedTrap => { status := .panicked, returnVal := none, trace }
          | .crashedUb => { status := .crashed, returnVal := none, trace }
          | .val v =>
            let st' := upsertStore st vSym { sl with val := v }
            evalCppStmts env st' trace rest
    | .cppCellWrite vSym rhsE =>
      match lookupStore st vSym with
      | none => { status := .crashed, returnVal := none, trace }
      | some sl =>
        if !sl.isBoxedCell || sl.isImmutable then { status := .crashed, returnVal := none, trace }
        else
          match evalCppExpr env st rhsE with
          | .panickedTrap => { status := .panicked, returnVal := none, trace }
          | .crashedUb => { status := .crashed, returnVal := none, trace }
          | .val v =>
            let st' := upsertStore st vSym { sl with val := v }
            evalCppStmts env st' trace rest
    | .cppLambdaBumpTwice vSym byValueBug delta =>
      match lookupStore st vSym with
      | none => { status := .crashed, returnVal := none, trace }
      | some sl =>
        if !sl.isBoxedCell || sl.isImmutable then { status := .crashed, returnVal := none, trace }
        else
          let v1 := jsNumAdd sl.val delta
          let vFinal := if byValueBug then v1 else jsNumAdd v1 delta
          let st' := upsertStore st vSym { sl with val := vFinal }
          evalCppStmts env st' trace rest
    | .cppForContinueOdd vSym limit hasStep =>
      if !hasStep && limit > 0 then
        { status := .overflowed, returnVal := none, trace }
      else
        match lookupStore st vSym with
        | none => { status := .crashed, returnVal := none, trace }
        | some sl =>
          if sl.isImmutable || sl.isBoxedCell then { status := .crashed, returnVal := none, trace }
          else
            let st' := upsertStore st vSym { sl with val := .finite (sumOddUpTo limit) }
            evalCppStmts env st' trace rest
    | .cppCoutPrint e =>
      match evalCppExpr env st e with
      | .panickedTrap => { status := .panicked, returnVal := none, trace }
      | .crashedUb => { status := .crashed, returnVal := none, trace }
      | .val v => evalCppStmts env st (trace ++ [v]) rest
    | .cppReturn e =>
      match evalCppExpr env st e with
      | .panickedTrap => { status := .panicked, returnVal := none, trace }
      | .crashedUb => { status := .crashed, returnVal := none, trace }
      | .val v => { status := .exitedZero, returnVal := some v, trace }

/-! ### 9D. Independent C# 13 Target Evaluator (`evalCSharp13Unit`) -/

def evalCsExpr (env : EvalEnv) (st : Store) : CsExpr → ExprRes
  | .csNum v emitsNegZ =>
    match v with
    | .negZero => .val (if emitsNegZ then .negZero else .finite 0)
    | other => .val other
  | .csVar vSym =>
    if vSym == "v_p_inputX" then .val env.inputX
    else if vSym == "v_p_inputY" then .val env.inputY
    else match lookupStore st vSym with
      | some sl => if sl.isBoxedCell then .crashedUb else .val sl.val
      | none => .crashedUb
  | .csFieldVal vSym =>
    match lookupStore st vSym with
    | some sl => if sl.isBoxedCell then .val sl.val else .crashedUb
    | none => .crashedUb
  | .csArith op l r =>
    match evalCsExpr env st l with
    | .panickedTrap => .panickedTrap
    | .crashedUb => .crashedUb
    | .val vl =>
      match evalCsExpr env st r with
      | .panickedTrap => .panickedTrap
      | .crashedUb => .crashedUb
      | .val vr => .val (evalArithBin op vl vr)
  | .csJsRtBit op masked31 l r =>
    match evalCsExpr env st l with
    | .panickedTrap => .panickedTrap
    | .crashedUb => .crashedUb
    | .val vl =>
      match evalCsExpr env st r with
      | .panickedTrap => .panickedTrap
      | .crashedUb => .crashedUb
      | .val vr =>
        if !masked31 && op != .bitorZero && jsToUint32 vr ≥ 32 then .crashedUb
        else .val (evalBitOp op vl vr)
  | .csJsRtArrGet elems boundsChecked idxE =>
    match evalCsExpr env st idxE with
    | .panickedTrap => .panickedTrap
    | .crashedUb => .crashedUb
    | .val vIdx =>
      match checkedIndexLookup elems vIdx with
      | some elem => .val elem
      | none => if boundsChecked then .panickedTrap else .crashedUb
  | .csCallSub2 p1 p2 a1 a2 =>
    if p1 == p2 then .crashedUb
    else
      match evalCsExpr env st a1 with
      | .panickedTrap => .panickedTrap
      | .crashedUb => .crashedUb
      | .val v1 =>
        match evalCsExpr env st a2 with
        | .panickedTrap => .panickedTrap
        | .crashedUb => .crashedUb
        | .val v2 => .val (jsNumSub v1 v2)

def evalCsStmts (env : EvalEnv) (st : Store) (trace : List JsNum) : List CsStmt → ExecOutcome
  | [] => { status := .exitedZero, returnVal := some (.finite 0), trace }
  | s :: rest =>
    match s with
    | .csLetVal vSym isRo initE =>
      match evalCsExpr env st initE with
      | .panickedTrap => { status := .panicked, returnVal := none, trace }
      | .crashedUb => { status := .crashed, returnVal := none, trace }
      | .val v =>
        let st' := upsertStore st vSym { val := v, isImmutable := isRo, isBoxedCell := false }
        evalCsStmts env st' trace rest
    | .csLetCellObj vSym isRo initE =>
      if isRo then { status := .crashed, returnVal := none, trace }
      else
        match evalCsExpr env st initE with
        | .panickedTrap => { status := .panicked, returnVal := none, trace }
        | .crashedUb => { status := .crashed, returnVal := none, trace }
        | .val v =>
          let st' := upsertStore st vSym { val := v, isImmutable := false, isBoxedCell := true }
          evalCsStmts env st' trace rest
    | .csAssign vSym rhsE =>
      match lookupStore st vSym with
      | none => { status := .crashed, returnVal := none, trace }
      | some sl =>
        if sl.isImmutable || sl.isBoxedCell then { status := .crashed, returnVal := none, trace }
        else
          match evalCsExpr env st rhsE with
          | .panickedTrap => { status := .panicked, returnVal := none, trace }
          | .crashedUb => { status := .crashed, returnVal := none, trace }
          | .val v =>
            let st' := upsertStore st vSym { sl with val := v }
            evalCsStmts env st' trace rest
    | .csCellWrite vSym rhsE =>
      match lookupStore st vSym with
      | none => { status := .crashed, returnVal := none, trace }
      | some sl =>
        if !sl.isBoxedCell || sl.isImmutable then { status := .crashed, returnVal := none, trace }
        else
          match evalCsExpr env st rhsE with
          | .panickedTrap => { status := .panicked, returnVal := none, trace }
          | .crashedUb => { status := .crashed, returnVal := none, trace }
          | .val v =>
            let st' := upsertStore st vSym { sl with val := v }
            evalCsStmts env st' trace rest
    | .csFuncBumpTwice vSym byValueBug delta =>
      match lookupStore st vSym with
      | none => { status := .crashed, returnVal := none, trace }
      | some sl =>
        if !sl.isBoxedCell || sl.isImmutable then { status := .crashed, returnVal := none, trace }
        else
          let v1 := jsNumAdd sl.val delta
          let vFinal := if byValueBug then v1 else jsNumAdd v1 delta
          let st' := upsertStore st vSym { sl with val := vFinal }
          evalCsStmts env st' trace rest
    | .csForContinueOdd vSym limit hasStep =>
      if !hasStep && limit > 0 then
        { status := .overflowed, returnVal := none, trace }
      else
        match lookupStore st vSym with
        | none => { status := .crashed, returnVal := none, trace }
        | some sl =>
          if sl.isImmutable || sl.isBoxedCell then { status := .crashed, returnVal := none, trace }
          else
            let st' := upsertStore st vSym { sl with val := .finite (sumOddUpTo limit) }
            evalCsStmts env st' trace rest
    | .csWriteLine e =>
      match evalCsExpr env st e with
      | .panickedTrap => { status := .panicked, returnVal := none, trace }
      | .crashedUb => { status := .crashed, returnVal := none, trace }
      | .val v => evalCsStmts env st (trace ++ [v]) rest
    | .csReturn e =>
      match evalCsExpr env st e with
      | .panickedTrap => { status := .panicked, returnVal := none, trace }
      | .crashedUb => { status := .crashed, returnVal := none, trace }
      | .val v => { status := .exitedZero, returnVal := some v, trace }

/-! ## 10. Translation Units, Round-Trip Bundles, `paste-back` Bundles & Pipeline Result -/

structure JsUnit where
  relPath : String
  cst : LosslessCst
  declaredFns : List String
  declaredRecs : List (String × List String)
  stringScalars : List (List StrScalar) := []
  stmts : List JsStmt
  dyckTokens : List DelimTok
  invisible : List InvisibleFinding
  deriving DecidableEq, Repr

def JsUnit.rawBytes (u : JsUnit) : List UInt8 :=
  renderLosslessCst u.cst

structure MirUnit where
  records : List (String × List String)
  functions : List String
  stmts : List MirStmt
  pools : MirPools
  requiredAxioms : List String
  deriving DecidableEq, Repr

structure Cpp20Unit where
  hasEntryMain : Bool
  liveFnSymbols : List String
  liveRecStructs : List (String × List String)
  commentSpoofedSymbols : List String
  emittedStrings : List CppStrConstructor := []
  stmts : List CppStmt
  dyckTokens : List DelimTok
  invisible : List InvisibleFinding
  footerOpt : Option Bjr1Footer
  deriving DecidableEq, Repr

structure CSharp13Unit where
  hasEntryMain : Bool
  liveFnSymbols : List String
  liveRecClasses : List (String × List String)
  commentSpoofedSymbols : List String
  emittedStrings : List (List CsStrToken) := []
  stmts : List CsStmt
  dyckTokens : List DelimTok
  invisible : List InvisibleFinding
  footerOpt : Option Bjr1Footer
  deriving DecidableEq, Repr

def evalJsUnit (env : EvalEnv) (u : JsUnit) : ExecOutcome :=
  evalJsStmts env [] [] u.stmts

def evalMirUnit (env : EvalEnv) (m : MirUnit) : ExecOutcome :=
  evalMirStmts env [] [] m.stmts

def evalCpp20Unit (env : EvalEnv) (c : Cpp20Unit) : ExecOutcome :=
  if !c.hasEntryMain then { status := .crashed, returnVal := none, trace := [] }
  else evalCppStmts env [] [] c.stmts

def evalCSharp13Unit (env : EvalEnv) (cs : CSharp13Unit) : ExecOutcome :=
  if !cs.hasEntryMain then { status := .crashed, returnVal := none, trace := [] }
  else evalCsStmts env [] [] cs.stmts

/-- 4-Way Semantic Equivalence across `JS`, `JS-MIR`, `C++20`, and `C# 13` for all `EvalEnv`s. -/
def FourWaySemanticallyEqual (js : JsUnit) (mir : MirUnit) (cpp : Cpp20Unit) (cs : CSharp13Unit) : Prop :=
  ∀ (env : EvalEnv),
    evalMirUnit env mir = evalJsUnit env js ∧
    evalCpp20Unit env cpp = evalJsUnit env js ∧
    evalCSharp13Unit env cs = evalJsUnit env js

/-- Complete `JS <=> (C++20, C# 13)` conversion & round-trip bundle audited by `VerifierDoor`. -/
structure ConversionBundle where
  jsUnit : JsUnit
  mirUnit : MirUnit
  cppUnit : Cpp20Unit
  csUnit : CSharp13Unit
  recoveredJsFromCpp : List UInt8
  recoveredJsFromCs : List UInt8
  reemittedCppLive : Cpp20Unit
  reemittedCsLive : CSharp13Unit
  crossTargetCppFromCs : Cpp20Unit
  allowlistedAxioms : List String
  itemClaims : List (Nat × String)
  deriving DecidableEq, Repr

/-- Direct Target Authoring `paste-back` bundle (`C++20 / C# 13 -> Typed JS -> C++20 / C# 13`, `T17`). -/
structure PasteBackBundle where
  authoredCpp : Cpp20Unit
  authoredCs : CSharp13Unit
  decompiledJs : JsUnit
  reemittedCpp : Cpp20Unit
  reemittedCs : CSharp13Unit
  recompiledJs : JsUnit
  deriving DecidableEq, Repr

/-- Rattle untrusted-`advice` + `VerifierDoor` + baseline fallback result (`T18`). -/
inductive PipelineResult where
  | acceptedBundle (b : ConversionBundle)
  | fallbackBaselineJs (js : JsUnit)
  deriving DecidableEq, Repr

def evalMirPipeline (env : EvalEnv) : PipelineResult → ExecOutcome
  | .acceptedBundle b => evalMirUnit env b.mirUnit
  | .fallbackBaselineJs js => evalJsUnit env js

def evalCppPipeline (env : EvalEnv) : PipelineResult → ExecOutcome
  | .acceptedBundle b => evalCpp20Unit env b.cppUnit
  | .fallbackBaselineJs js => evalJsUnit env js

def evalCsPipeline (env : EvalEnv) : PipelineResult → ExecOutcome
  | .acceptedBundle b => evalCSharp13Unit env b.csUnit
  | .fallbackBaselineJs js => evalJsUnit env js

def evalPipelineResult (env : EvalEnv) (r : PipelineResult) : ExecOutcome :=
  evalCppPipeline env r

/-! ## 11. Symmetric Target-Origin (`C++20 -> JS -> C++20` `BJC1` & `C# 13 -> JS -> C# 13` `BJN1`) & FMA Models -/

structure Cpp20OriginUnit where
  relPath : String
  cst : LosslessCst
  unit : Cpp20Unit
  hasFpContractOffPragma : Bool := true
  deriving DecidableEq, Repr

def Cpp20OriginUnit.rawBytes (c : Cpp20OriginUnit) : List UInt8 :=
  renderLosslessCst c.cst

structure CSharp13OriginUnit where
  relPath : String
  cst : LosslessCst
  unit : CSharp13Unit
  deriving DecidableEq, Repr

def CSharp13OriginUnit.rawBytes (cs : CSharp13OriginUnit) : List UInt8 :=
  renderLosslessCst cs.cst

structure CoupledJsFromTarget where
  liveJs : JsUnit
  originFooter : Bjr1Footer
  deriving DecidableEq, Repr

structure TargetOriginPairBundle where
  origCpp : Cpp20OriginUnit
  origCs : CSharp13OriginUnit
  jsFromCpp : CoupledJsFromTarget
  jsFromCs : CoupledJsFromTarget
  recoveredCppBytes : List UInt8
  recoveredCsBytes : List UInt8
  reemittedJsFromCppLive : JsUnit
  reemittedJsFromCsLive : JsUnit
  deriving DecidableEq, Repr

/-- IEEE-754 unfused two-rounding `(1 + 2^-30) * (1 - 2^-30) + (-1.0)` in ECMAScript / `JS-MIR` / C# 13:
    `(2^60 - 1) / 2^60` rounds to `1.0` (`0x3FF0000000000000`) under RNE, then `1.0 + (-1.0) = +0.0`. -/
def evalJsMulAddProbe : JsNum :=
  let prodBits := packRatIeee64 false (pow2Fast 60 - 1) (pow2Fast 60)
  let prodVal : JsNum := if prodBits == 0x3FF0000000000000 then .finite 1 else .ieeeNonInt prodBits
  jsNumAdd prodVal (.finite (-1))

def evalCsMulAddProbe : JsNum :=
  evalJsMulAddProbe

/-- C++20 `(a * b) + c` on `(1 + 2^-30, 1 - 2^-30, -1.0)`:
    - With `#pragma STDC FP_CONTRACT OFF` (`fpContractOff = true`), unfused two-rounding yields `+0.0`.
    - Without `#pragma STDC FP_CONTRACT OFF` (`fpContractOff = false`), hardware ARM64/x86 `fma` computes
      single-rounding `-2^-60` (`packRatIeee64 true 1 (pow2Fast 60)`), diverging from ECMAScript! -/
def evalCppMulAddProbe (fpContractOff : Bool) : JsNum :=
  if fpContractOff then evalJsMulAddProbe
  else .ieeeNonInt (packRatIeee64 true 1 (pow2Fast 60))

end BabelJs
