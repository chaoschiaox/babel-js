/-
  Phase 7, leg E: a Lean 4 model of the `JS <=> BJS` conversion
  ==============================================================
  Design: `docs/verification-plan/07-hub-ir-zero-sidecar-lens.md`, sections 4 to 8 and 11.
  Toolchain: Core Lean 4.16.0 (`Init` only), no proof holes, no declared axioms.

  What is modelled
    * Texts are lists of code units (natural numbers; a byte string is the special case below 256).
    * `lex` splits a text into lexemes and loses nothing (`lex_lossless`).
    * `scan` is the type-blind reader of the hub form: it reads `BJS` lexemes and answers with an
      edit script that deletes the elaboration marks and undoes the respellings.
    * `erase` runs `scan` behind three checks: the script reproduces its input, it inserts and
      deletes nothing but tokens and single spaces, and its output lexes to itself.
    * `toBjs` and `toJs` are the two directions of the leg. The elaborator is untrusted advice:
      an arbitrary function from JavaScript text to hub text. Both directions are gated by `erase`.

  What is proved (for every text and every elaborator)
    * the two directions are mutually inverse partial functions, hence byte-identical round trips;
    * an accepted conversion conserves line terminators, comments, string and number literals;
    * composition with any second leg that has the same property gives the two composites
      Core Principle 6 asks for.

  What is not proved here: that `scan` reads every text of the strict domain (completeness), and
  that the JavaScript frontend parses `erase b` the way `scan` read `b`. Section 23.5 of the
  design document states how far the executed evidence goes.

  The block between the two marker lines is the model. `ab-duel/Phase7TeamA.lean` and
  `ab-duel/Phase7TeamB.lean` carry a byte-identical copy of it, which `phase7-ir-lens/check.sh`
  compares, so the three modules speak about the same definitions while each is checked alone.
-/
set_option autoImplicit false

-- BEGIN MODEL
namespace JsBjsLens

/-- A text: a list of code units. -/
abbrev Bytes := List Nat

/-- The code units of an ASCII string; used to write tokens and examples. -/
def W (s : String) : Bytes := s.data.map Char.toNat

/-! ### Lexemes -/

inductive Kind where
  | bom | ws | nl | lcom | bcom | word | num | str | punct
  deriving DecidableEq, Repr

structure Lexeme where
  kind : Kind
  bytes : Bytes
  deriving DecidableEq, Repr

def isSp (c : Nat) : Bool := c == 32 || c == 9
def isNl (c : Nat) : Bool := c == 10 || c == 13
def isDigit (c : Nat) : Bool := decide (48 ≤ c) && decide (c ≤ 57)
def isAlpha (c : Nat) : Bool :=
  (decide (65 ≤ c) && decide (c ≤ 90)) || (decide (97 ≤ c) && decide (c ≤ 122))
    || c == 95 || c == 36 || decide (128 ≤ c)
def isWordStart (c : Nat) : Bool := isAlpha c || c == 35
def isWordChar (c : Nat) : Bool := isAlpha c || isDigit c
def isNumChar (c : Nat) : Bool := isWordChar c || c == 46
/-- `{ } ( ) [ ] ; , < > + - * / % & | ^ ! ~ ? : = . @` -/
def isPunct1 (c : Nat) : Bool :=
  [123, 125, 40, 41, 91, 93, 59, 44, 60, 62, 43, 45, 42, 47, 37, 38, 124, 94, 33, 126, 63, 58, 61,
    46, 64].contains c

def spanLen (p : Nat → Bool) : Bytes → Nat
  | [] => 0
  | c :: rest => if p c then spanLen p rest + 1 else 0

/-- Length of a string literal after its opening quote `q`, closing quote included. -/
def strLen (q : Nat) : Bytes → Option Nat
  | [] => none
  | c :: rest =>
    if c == q then some 1
    else if isNl c then none
    else if c == 92 then
      match rest with
      | [] => none
      | d :: rest' => if isNl d then none else (strLen q rest').map (· + 2)
    else (strLen q rest).map (· + 1)

/-- Length of a block comment after its opening `/*`, closing `*/` included. -/
def bcomLen : Bytes → Option Nat
  | [] => none
  | c :: rest =>
    match rest with
    | d :: _ => if c == 42 && d == 47 then some 2 else (bcomLen rest).map (· + 1)
    | [] => none

def startsWith (p s : Bytes) : Bool := p.isPrefixOf s

/-- Punctuators, longest first. `>` is always one lexeme, so a type may end in `>>`. -/
def punctLen (s : Bytes) : Option Nat :=
  if startsWith (W "===") s || startsWith (W "!==") s || startsWith (W "<<=") s then some 3
  else if startsWith (W "==") s || startsWith (W "!=") s || startsWith (W "=>") s
      || startsWith (W "->") s || startsWith (W "<<") s || startsWith (W "<=") s
      || startsWith (W "++") s || startsWith (W "--") s || startsWith (W "&&") s
      || startsWith (W "||") s then some 2
  else match s with
    | c :: _ => if isPunct1 c then some 1 else none
    | [] => none

/-- Kind and length of the first lexeme of a non-empty text. -/
def lexStep (s : Bytes) : Option (Kind × Nat) :=
  match s with
  | [] => none
  | c :: rest =>
    if isSp c then some (.ws, spanLen isSp rest + 1)
    else if c == 13 then
      match rest with
      | d :: _ => if d == 10 then some (.nl, 2) else some (.nl, 1)
      | [] => some (.nl, 1)
    else if c == 10 then some (.nl, 1)
    else if c == 47 then
      match rest with
      | d :: r =>
        if d == 47 then some (.lcom, spanLen (fun x => !isNl x) r + 2)
        else if d == 42 then (bcomLen r).map (fun n => (.bcom, n + 2))
        else some (.punct, 1)
      | [] => some (.punct, 1)
    else if c == 34 || c == 39 then (strLen c rest).map (fun n => (.str, n + 1))
    else if isDigit c then some (.num, spanLen isNumChar rest + 1)
    else if isWordStart c then some (.word, spanLen isWordChar rest + 1)
    else (punctLen s).map (fun n => (.punct, n))

def lexAux : Nat → Bytes → Option (List Lexeme)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, c :: r =>
    match lexStep (c :: r) with
    | none => none
    | some (k, n) =>
      if n = 0 then none
      else
        match lexAux fuel ((c :: r).drop n) with
        | none => none
        | some ls => some (⟨k, (c :: r).take n⟩ :: ls)

def bomBytes : Bytes := [239, 187, 191]

/-- Lexemes of a text. A byte order mark is a lexeme of its own and may only come first. -/
def lex (s : Bytes) : Option (List Lexeme) :=
  if startsWith bomBytes s then
    (lexAux (s.drop 3).length (s.drop 3)).map (fun ls => ⟨.bom, s.take 3⟩ :: ls)
  else lexAux s.length s

def flat : List Lexeme → Bytes
  | [] => []
  | l :: ls => l.bytes ++ flat ls

/-! ### Edit scripts -/

inductive Op where
  | keep (l : Lexeme)
  | put (l : Lexeme)
  | drop (l : Lexeme)
  deriving DecidableEq, Repr

/-- The lexemes an edit script reads. -/
def src : List Op → List Lexeme
  | [] => []
  | .keep l :: r => l :: src r
  | .put _ :: r => src r
  | .drop l :: r => l :: src r

/-- The lexemes an edit script writes. -/
def dst : List Op → List Lexeme
  | [] => []
  | .keep l :: r => l :: dst r
  | .put l :: r => l :: dst r
  | .drop _ :: r => dst r

def sp : Lexeme := ⟨.ws, [32]⟩

def noNl (b : Bytes) : Bool := b.all (fun c => !isNl c)

/-- What an edit may insert or delete: a word or a punctuator without a line terminator, or
one space. Comments, line terminators, strings and numbers can only be kept. -/
def editable (l : Lexeme) : Bool :=
  l == sp || ((l.kind == .word || l.kind == .punct) && noNl l.bytes)

def okOp : Op → Bool
  | .keep _ => true
  | .put l => editable l
  | .drop l => editable l

/-! ### Hub vocabulary -/

def isP (l : Lexeme) (s : String) : Bool := l.kind == .punct && l.bytes == W s
def isW (l : Lexeme) (s : String) : Bool := l.kind == .word && l.bytes == W s
def isGap (l : Lexeme) : Bool :=
  l.kind == .ws || l.kind == .nl || l.kind == .lcom || l.kind == .bcom

/-- Words the hub reserves in type position. A user type with such a name, or with such a name
followed by underscores, takes one more underscore in the hub. -/
def hubTypeWords : List Bytes := [W "num", W "bool", W "str", W "dyn", W "dict", W "obj"]

/-- JavaScript spellings that have a hub spelling of their own and so never stand in a hub type. -/
def jsOnlyTypeWords : List Bytes :=
  [W "number", W "boolean", W "string", W "unknown", W "Record"]

def stripUnders (w : Bytes) : Bytes := (w.reverse.dropWhile (· == 95)).reverse

/-- The JavaScript spelling of a word in type position; `none` if the hub does not write it. -/
def typeWordJs (w : Bytes) : Option (List Lexeme) :=
  if w == W "num" then some [⟨.word, W "number"⟩]
  else if w == W "bool" then some [⟨.word, W "boolean"⟩]
  else if w == W "str" then some [⟨.word, W "string"⟩]
  else if w == W "dyn" then some [⟨.word, W "unknown"⟩]
  else if w == W "dict" then
    some [⟨.word, W "Record"⟩, ⟨.punct, W "<"⟩, ⟨.word, W "string"⟩, ⟨.punct, W ","⟩, sp,
      ⟨.word, W "unknown"⟩, ⟨.punct, W ">"⟩]
  else if w == W "obj" then none
  else if jsOnlyTypeWords.contains w then none
  else if hubTypeWords.contains (stripUnders w) then some [⟨.word, w.dropLast⟩]
  else some [⟨.word, w⟩]

def wordOps (l : Lexeme) : Option (List Op) :=
  match typeWordJs l.bytes with
  | none => none
  | some js => if js == [l] then some [.keep l] else some (.drop l :: js.map .put)

/-! ### Type atoms

A type atom has one spelling: no gap inside but the single spaces shown here.

```text
Type   := Prim [" | null"] [" | undefined"]  |  "(" Params ")" " -> " Type
Prim   := word  |  "Array<" Type ">"
Params := ε  |  name ": " Type { ", " name ": " Type }
```
-/

inductive TM where
  | ty | pFirst | pNext
  deriving DecidableEq

/-- The union suffix of a type atom. -/
def unionOps : List Lexeme → List Op × List Lexeme
  | a :: bar :: b :: w :: rest =>
    if a == sp && isP bar "|" && b == sp && isW w "null" then
      match rest with
      | a2 :: bar2 :: b2 :: w2 :: rest2 =>
        if a2 == sp && isP bar2 "|" && b2 == sp && isW w2 "undefined" then
          ([.keep a, .keep bar, .keep b, .keep w, .keep a2, .keep bar2, .keep b2, .keep w2], rest2)
        else ([.keep a, .keep bar, .keep b, .keep w], rest)
      | _ => ([.keep a, .keep bar, .keep b, .keep w], rest)
    else if a == sp && isP bar "|" && b == sp && isW w "undefined" then
      ([.keep a, .keep bar, .keep b, .keep w], rest)
    else ([], a :: bar :: b :: w :: rest)
  | ls => ([], ls)

/-- Reads one type atom (`TM.ty`) or the rest of a parameter list of a function type, and answers
with the edits that give its JavaScript spelling and with the lexemes that follow it. -/
def rdT : Nat → TM → List Lexeme → Option (List Op × List Lexeme)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | f + 1, .ty, l :: rest =>
    if l.kind == .word then
      if l.bytes == W "Array" then
        match rest with
        | lt :: rest1 =>
          if isP lt "<" then
            match rdT f .ty rest1 with
            | some (ops, gt :: rest2) =>
              if isP gt ">" then
                some (.keep l :: .keep lt :: ops ++ .keep gt :: (unionOps rest2).1, (unionOps rest2).2)
              else none
            | _ => none
          else none
        | [] => none
      else
        match wordOps l with
        | none => none
        | some ops => some (ops ++ (unionOps rest).1, (unionOps rest).2)
    else if isP l "(" then
      match rdT f .pFirst rest with
      | some (ops, a :: arrow :: b :: rest2) =>
        if a == sp && isP arrow "->" && b == sp then
          match rdT f .ty rest2 with
          | some (ops2, rest3) =>
            some (.keep l :: ops ++ [.keep a, .drop arrow, .put ⟨.punct, W "=>"⟩, .keep b] ++ ops2,
              rest3)
          | none => none
        else none
      | _ => none
    else none
  | f + 1, .pFirst, l :: rest =>
    if isP l ")" then some ([.keep l], rest) else rdT f .pNext (l :: rest)
  | f + 1, .pNext, l :: rest =>
    match rest with
    | colon :: s1 :: rest1 =>
      if l.kind == .word && isP colon ":" && s1 == sp then
        match rdT f .ty rest1 with
        | some (ops, c :: rest2) =>
          if isP c ")" then some (.keep l :: .keep colon :: .keep s1 :: ops ++ [.keep c], rest2)
          else if isP c "," then
            match rest2 with
            | s2 :: rest3 =>
              if s2 == sp then
                match rdT f .pNext rest3 with
                | some (ops2, rest4) =>
                  some (.keep l :: .keep colon :: .keep s1 :: ops ++ .keep c :: .keep s2 :: ops2,
                    rest4)
                | none => none
              else none
            | [] => none
          else none
        | _ => none
      else none
    | _ => none

/-! ### The reader -/

/-- What an open bracket is. -/
inductive Fr where
  | params | group | ctrl | dyn | block | cls | recT | recL | sq
  deriving DecidableEq, Repr

structure St where
  /-- open brackets, innermost first -/
  stack : List Fr
  /-- the previous token ends an operand -/
  prevOp : Bool
  /-- the previous token, and the one before it -/
  prev : Bytes
  prev2 : Bytes
  /-- no gap since the previous token -/
  gapE : Bool
  /-- a statement may start here (top level, block), or a member (class body) -/
  sStart : Bool
  /-- the next `(` opens a parameter list -/
  hdr : Bool
  /-- the next `(` opens the head of `if`, `while`, `for` or `switch` -/
  ctl : Bool
  /-- inside a class or interface header: the next `{` opens its body -/
  clsHdr : Bool
  /-- a `{` here opens a block -/
  blk : Bool
  /-- the next `{` opens a marked record literal / a record type -/
  lit : Bool
  recNext : Bool
  /-- the next `[` opens a marked array literal -/
  arr : Bool
  /-- the next `(` belongs to a `dyn(` mark / the previous lexeme was that `(` -/
  dynP : Bool
  dynO : Bool
  /-- the next word is a member name / a type name -/
  mem : Bool
  tyW : Bool
  /-- inside the initializer of a class field -/
  init : Bool

def initSt : St :=
  { stack := [], prevOp := false, prev := [], prev2 := [], gapE := true, sStart := true,
    hdr := false, ctl := false, clsHdr := false, blk := false, lit := false, recNext := false,
    arr := false, dynP := false, dynO := false, mem := false, tyW := false, init := false }

/-- The state after a token of the JavaScript text. -/
def St.tok (st : St) (b : Bytes) (endsOp : Bool) : St :=
  { st with prev2 := st.prev, prev := b, gapE := true, prevOp := endsOp, sStart := false,
            blk := false, dynO := false, mem := false, tyW := false }

def St.push (st : St) (fr : Fr) : St := { st with stack := fr :: st.stack }

def skipGap : List Lexeme → List Lexeme
  | [] => []
  | l :: r => if isGap l then skipGap r else l :: r

/-- Keeps the gap lexemes at the head of a list. -/
def keepGap : List Lexeme → List Op × List Lexeme
  | [] => ([], [])
  | l :: r => if isGap l then (.keep l :: (keepGap r).1, (keepGap r).2) else ([], l :: r)

/-- The lexemes after the bracket that closes the bracket just opened. -/
def afterClose : Nat → List Lexeme → Option (List Lexeme)
  | _, [] => none
  | d, l :: r =>
    if isP l "(" || isP l "[" || isP l "{" then afterClose (d + 1) r
    else if isP l ")" || isP l "]" || isP l "}" then (if d = 0 then some r else afterClose (d - 1) r)
    else afterClose d r

/-- A return type follows: one space, `->`, one space. -/
def startsRet : List Lexeme → Bool
  | a :: arrow :: b :: _ => a == sp && isP arrow "->" && b == sp
  | _ => false

/-- The next token is one of the given punctuators. -/
def nextIsP (ls : List Lexeme) (cands : List String) : Bool :=
  match skipGap ls with
  | l :: _ => cands.any (fun s => isP l s)
  | [] => false

def nextIsName (ls : List Lexeme) : Bool :=
  match skipGap ls with
  | l :: _ => l.kind == .word || isP l "["
  | [] => false

def nextIsW (ls : List Lexeme) (s : String) : Bool :=
  match skipGap ls with
  | l :: _ => isW l s
  | [] => false

/-- Words after which an operand starts. -/
def keywords : List Bytes :=
  [W "return", W "typeof", W "instanceof", W "in", W "of", W "new", W "else", W "do", W "case",
    W "void", W "delete", W "throw", W "let", W "const", W "using", W "if", W "while", W "for",
    W "switch", W "break", W "continue", W "class", W "interface", W "extends", W "implements"]

def modifiers : List Bytes :=
  [W "static", W "override", W "abstract", W "readonly", W "get", W "set"]

abbrev Cont := List Op → St → List Lexeme → Option (List Op)

/-- `type N = …`: the declared name, then a record type (left to the main loop) or a type atom. -/
def rType (k : Cont) (st : St) (l : Lexeme) (rest : List Lexeme) : Option (List Op) :=
  match (keepGap rest).2 with
  | name :: r2 =>
    if name.kind == .word && !(keepGap rest).1.isEmpty then
      match (keepGap r2).2 with
      | eq :: r4 =>
        if isP eq "=" then
          match wordOps name with
          | none => none
          | some nops =>
            let head := .keep l :: (keepGap rest).1 ++ nops ++ (keepGap r2).1 ++ .keep eq ::
              (keepGap r4).1
            match (keepGap r4).2 with
            | br :: r6 =>
              if isP br "{" then
                k head { st.tok (W "=") false with recNext := true } (br :: r6)
              else
                match rdT ((br :: r6).length + 1) .ty (br :: r6) with
                | some (tops, r7) =>
                  if nextIsP r7 [";"] then k (head ++ tops) (st.tok (W "T") true) r7 else none
                | none => none
            | [] => none
        else k [.keep l] (st.tok l.bytes true) rest
      | [] => k [.keep l] (st.tok l.bytes true) rest
    else k [.keep l] (st.tok l.bytes true) rest
  | [] => k [.keep l] (st.tok l.bytes true) rest

def rWord (k : Cont) (st : St) (l : Lexeme) (rest : List Lexeme) : Option (List Op) :=
  let top := st.stack.head?
  let inBlock := top == none || top == some .block
  if st.mem then
    -- a member name after `.`, after `.@` or after `fn`: never a keyword and never a mark
    k [.keep l] (st.tok l.bytes true) rest
  else if st.tyW then
    match wordOps l with
    | some ops => k ops (st.tok l.bytes true) rest
    | none => none
  else if st.clsHdr then
    if isW l "extends" || isW l "implements" then k [.keep l] (st.tok l.bytes false) rest
    else
      match wordOps l with
      | some ops => k ops (st.tok l.bytes false) rest
      | none => none
  else if top == some .cls && st.sStart then
    if isW l "fn" then
      match rest with
      | s :: n :: r =>
        if s == sp && (n.kind == .word || isP n "[") then
          -- the member marker and its one space
          k [.drop l, .drop s] { st.tok l.bytes false with hdr := true, mem := true } (n :: r)
        else k [.keep l] (st.tok l.bytes true) rest
      | _ => k [.keep l] (st.tok l.bytes true) rest
    else if isW l "constructor" then k [.keep l] { st.tok l.bytes false with hdr := true } rest
    else if modifiers.contains l.bytes && nextIsName rest then
      k [.keep l] { st.tok l.bytes false with sStart := true } rest
    else k [.keep l] (st.tok l.bytes true) rest
  else if top == some .recL && (st.prev == W "{" || st.prev == W ",") && nextIsP rest [":"] then
    -- a key of a record literal
    k [.keep l] (st.tok l.bytes true) rest
  else if st.sStart && inBlock && isW l "fn" && nextIsName rest
      && (match rest with | g :: _ => isGap g | [] => false) then
    k [.drop l, .put ⟨.word, W "function"⟩] { st.tok l.bytes false with hdr := true, mem := true } rest
  else if st.sStart && inBlock && isW l "type" then rType k st l rest
  else if st.sStart && inBlock && isW l "abstract" && nextIsW rest "class" then
    k [.keep l] { st.tok l.bytes false with sStart := true } rest
  else if st.sStart && inBlock && (isW l "class" || isW l "interface") then
    k [.keep l] { st.tok l.bytes false with clsHdr := true } rest
  else if isW l "for" then
    match rest with
    | s :: fr :: r =>
      if s == sp && isW fr "fresh" && nextIsP r ["("] then
        k [.keep l, .drop s, .drop fr] { st.tok l.bytes false with ctl := true } r
      else k [.keep l] { st.tok l.bytes false with ctl := true } rest
    | _ => k [.keep l] { st.tok l.bytes false with ctl := true } rest
  else if isW l "if" || isW l "while" || isW l "switch" then
    k [.keep l] { st.tok l.bytes false with ctl := true } rest
  else if isW l "else" || isW l "do" then
    k [.keep l] { st.tok l.bytes false with sStart := true, blk := true } rest
  else if isW l "instanceof" || isW l "new" then
    k [.keep l] { st.tok l.bytes false with tyW := true } rest
  else if isW l "function" then none
  else if keywords.contains l.bytes then k [.keep l] (st.tok l.bytes false) rest
  else
    match rest with
    | n :: r =>
      if isP n "{" then
        -- `P{` and `dict{`: a literal mark, only where an operand may start
        if !st.prevOp && !st.sStart && st.prev != W "=>" then k [.drop l] { st with lit := true } rest
        else none
      else if isP n "(" && l.bytes == W "dyn" && !st.prevOp then
        k [.drop l] { st with dynP := true } rest
      else if isP n "!" then
        -- a narrowing mark: `x!`, `x!num`, `x!C`
        match r with
        | t :: r' =>
          if t.kind == .word then k [.keep l, .drop n, .drop t] (st.tok l.bytes true) r'
          else k [.keep l, .drop n] (st.tok l.bytes true) r
        | [] => k [.keep l, .drop n] (st.tok l.bytes true) r
      else k [.keep l] (st.tok l.bytes true) rest
    | [] => k [.keep l] (st.tok l.bytes true) rest

def rPunct (k : Cont) (st : St) (l : Lexeme) (rest : List Lexeme) : Option (List Op) :=
  let top := st.stack.head?
  if isP l "(" then
    if st.dynP then
      k [.drop l] { st with stack := .dyn :: st.stack, dynP := false, dynO := true, prevOp := false } rest
    else if st.hdr then k [.keep l] ({ st.tok l.bytes false with hdr := false }.push .params) rest
    else if st.ctl then k [.keep l] ({ st.tok l.bytes false with ctl := false }.push .ctrl) rest
    else if !st.prevOp && (match afterClose 0 rest with | some r => startsRet r | none => false) then
      k [.keep l] ((st.tok l.bytes false).push .params) rest
    else k [.keep l] ((st.tok l.bytes false).push .group) rest
  else if isP l ")" then
    match st.stack with
    | .dyn :: s =>
      if st.gapE && !st.dynO then k [.drop l] { st with stack := s, prevOp := true } rest else none
    | .params :: s =>
      if startsRet rest then
        match rest with
        | a :: arrow :: b :: r =>
          match rdT (r.length + 1) .ty r with
          | some (tops, r') =>
            if nextIsP r' ["{", "=>", ";"] then
              k ([.keep l, .drop a, .drop arrow, .put ⟨.punct, W ":"⟩, .keep b] ++ tops)
                { st.tok (W "T") false with stack := s, blk := true } r'
            else none
          | none => none
        | _ => none
      else if nextIsP rest [":"] then none
      else k [.keep l] { st.tok l.bytes false with stack := s, blk := true } rest
    | .ctrl :: s => k [.keep l] { st.tok l.bytes false with stack := s, sStart := true, blk := true } rest
    | .group :: s => k [.keep l] { st.tok l.bytes true with stack := s } rest
    | _ => none
  else if isP l "{" then
    if st.lit then k [.keep l] ({ st.tok l.bytes false with lit := false }.push .recL) rest
    else if st.recNext then k [.keep l] ({ st.tok l.bytes false with recNext := false }.push .recT) rest
    else if st.clsHdr then
      k [.keep l] ({ st.tok l.bytes false with clsHdr := false, sStart := true }.push .cls) rest
    else if st.blk || (st.sStart && (top == none || top == some .block)) then
      k [.keep l] ({ st.tok l.bytes false with sStart := true }.push .block) rest
    else none
  else if isP l "}" then
    match st.stack with
    | .block :: s => k [.keep l] { st.tok l.bytes false with stack := s, sStart := true } rest
    | .cls :: s => k [.keep l] { st.tok l.bytes false with stack := s, sStart := true } rest
    | .recT :: s => k [.keep l] { st.tok l.bytes false with stack := s } rest
    | .recL :: s => k [.keep l] { st.tok l.bytes true with stack := s } rest
    | _ => none
  else if isP l "[" then
    if st.arr then k [.keep l] ({ st.tok l.bytes false with arr := false }.push .sq) rest
    else if st.prevOp || st.mem then k [.keep l] ((st.tok l.bytes false).push .sq) rest
    else none
  else if isP l "]" then
    match st.stack with
    | .sq :: s => k [.keep l] { st.tok l.bytes true with stack := s } rest
    | _ => none
  else if isP l "<" then
    if st.prevOp then k [.keep l] (st.tok l.bytes false) rest
    else
      -- `<T>[`: the mark of an array literal
      match rdT (rest.length + 1) .ty rest with
      | some (tops, gt :: br :: r) =>
        if isP gt ">" && isP br "[" then
          k (.drop l :: (src tops).map .drop ++ [.drop gt]) { st with arr := true } (br :: r)
        else none
      | _ => none
  else if isP l "==" then k [.drop l, .put ⟨.punct, W "==="⟩] (st.tok (W "===") false) rest
  else if isP l "!=" then k [.drop l, .put ⟨.punct, W "!=="⟩] (st.tok (W "!==") false) rest
  else if isP l "===" || isP l "!==" || isP l "->" then none
  else if isP l "=>" then k [.keep l] { st.tok l.bytes false with blk := true } rest
  else if isP l "@" then
    match rest with
    | n :: _ =>
      if n.kind == .word && (st.prev == W "." || isW n "instanceof") then k [.drop l] st rest
      else none
    | [] => none
  else if isP l "." then k [.keep l] { st.tok l.bytes false with mem := true } rest
  else if isP l ":" then
    if top == some .params || top == some .recT || (top == some .cls && !st.init)
        || st.prev2 == W "let" || st.prev2 == W "const" || st.prev2 == W "using" then
      -- an annotation: the gap after the colon is free, the type atom is not
      match rdT ((keepGap rest).2.length + 1) .ty (keepGap rest).2 with
      | some (tops, r2) =>
        if nextIsP r2 [",", ")", "=", ";", "}"] then
          k (.keep l :: (keepGap rest).1 ++ tops) (st.tok (W "T") true) r2
        else none
      | none => none
    else k [.keep l] (st.tok l.bytes false) rest
  else if isP l "=" then
    k [.keep l] { st.tok l.bytes false with init := st.init || top == some .cls } rest
  else if isP l ";" then
    k [.keep l]
      { st.tok l.bytes false with
          sStart := top == none || top == some .block || top == some .cls, init := false } rest
  else if isP l "++" || isP l "--" then k [.keep l] (st.tok l.bytes st.prevOp) rest
  else k [.keep l] (st.tok l.bytes false) rest

/-- The reader. It reads the lexemes of a hub text from left to right and answers with the edit
script that erases it, or refuses. -/
def go : Nat → St → List Lexeme → List Op → Option (List Op)
  | _, st, [], acc =>
    if st.stack.isEmpty && !st.hdr && !st.ctl && !st.clsHdr && !st.lit && !st.recNext && !st.arr
        && !st.dynP then some acc.reverse
    else none
  | 0, _, _ :: _, _ => none
  | f + 1, st, l :: rest, acc =>
    let k : Cont := fun ops st' rest' => go f st' rest' (ops.reverse ++ acc)
    if l.kind == .bom then k [.keep l] st rest
    else if isGap l then
      -- nothing may stand directly after the `(` of a `dyn(` mark
      if st.dynO then none else k [.keep l] { st with gapE := false } rest
    else if l.kind == .num || l.kind == .str then k [.keep l] (st.tok l.bytes true) rest
    else if l.kind == .word then rWord k st l rest
    else rPunct k st l rest

def scan (ls : List Lexeme) : Option (List Op) := go (ls.length + 1) initSt ls []

/-! ### Erasure and the two directions of the leg -/

/-- The three checks a reader.s edit script must pass. Each can be switched off, which is how the
fault theorems show what each check is for. -/
structure Checks where
  /-- the script reads exactly the lexemes of the input -/
  reads : Bool
  /-- the script inserts and deletes nothing but tokens and single spaces -/
  edits : Bool
  /-- the text the script writes lexes to the lexemes the script wrote -/
  relex : Bool

def Checks.all : Checks := { reads := true, edits := true, relex := true }

/-- Erasure through an arbitrary reader, with the given checks. -/
def eraseChk (c : Checks) (rd : List Lexeme → Option (List Op)) (b : Bytes) : Option Bytes :=
  match lex b with
  | none => none
  | some ls =>
    match rd ls with
    | none => none
    | some ops =>
      if (c.reads = true → src ops = ls) ∧ (c.edits = true → ops.all okOp = true)
          ∧ (c.relex = true → lex (flat (dst ops)) = some (dst ops)) then
        some (flat (dst ops))
      else none

/-- Erasure through an arbitrary reader, with every check. -/
def eraseWith (rd : List Lexeme → Option (List Op)) (b : Bytes) : Option Bytes :=
  eraseChk Checks.all rd b

/-- `erase`: the JavaScript text of a hub text. Type-blind. The reader is `scan`; its script is
accepted only if it passes the three checks. -/
def erase (b : Bytes) : Option Bytes := eraseWith scan b

/-- `JS -> BJS` with its gate switchable: the elaborator proposes, `erase` disposes. -/
def toBjsChk (gate : Bool) (adv : Bytes → Option Bytes) (j : Bytes) : Option Bytes :=
  match adv j with
  | none => none
  | some b => if gate = true → erase b = some j then some b else none

/-- `JS -> BJS`. -/
def toBjs (adv : Bytes → Option Bytes) (j : Bytes) : Option Bytes := toBjsChk true adv j

/-- `BJS -> JS` with its gate switchable: `erase`, accepted only if the elaborator gives the same
hub text back. -/
def toJsChk (gate : Bool) (adv : Bytes → Option Bytes) (b : Bytes) : Option Bytes :=
  match erase b with
  | none => none
  | some j => if gate = true → adv j = some b then some j else none

/-- `BJS -> JS`. -/
def toJs (adv : Bytes → Option Bytes) (b : Bytes) : Option Bytes := toJsChk true adv b

/-- A partial conversion in two directions. -/
structure PLens (α β : Type) where
  fwd : α → Option β
  bwd : β → Option α

/-- The two directions are inverse partial functions. -/
def PLens.Iso {α β : Type} (l : PLens α β) : Prop :=
  ∀ a b, l.fwd a = some b ↔ l.bwd b = some a

def PLens.comp {α β γ : Type} (l₁ : PLens α β) (l₂ : PLens β γ) : PLens α γ :=
  { fwd := fun a => (l₁.fwd a).bind l₂.fwd, bwd := fun c => (l₂.bwd c).bind l₁.bwd }

def legE (adv : Bytes → Option Bytes) : PLens Bytes Bytes :=
  { fwd := toBjs adv, bwd := toJs adv }

/-- Comments and line terminators of a lexeme list, in order. -/
def notes (ls : List Lexeme) : List Lexeme :=
  ls.filter (fun l => l.kind == .lcom || l.kind == .bcom || l.kind == .nl)

/-- String and number literals of a lexeme list, in order. -/
def literals (ls : List Lexeme) : List Lexeme :=
  ls.filter (fun l => l.kind == .str || l.kind == .num)

def countNl (b : Bytes) : Nat := (b.filter isNl).length

end JsBjsLens
-- END MODEL

namespace JsBjsLens

/-! ## Part 1. The lexer loses nothing -/

theorem lexAux_flat : ∀ (fuel : Nat) (s : Bytes) (ls : List Lexeme),
    lexAux fuel s = some ls → flat ls = s := by
  intro fuel
  induction fuel with
  | zero =>
    intro s ls h
    cases s with
    | nil =>
      simp only [lexAux] at h
      injection h with h
      subst h
      rfl
    | cons c r => simp [lexAux] at h
  | succ n ih =>
    intro s ls h
    cases s with
    | nil =>
      simp only [lexAux] at h
      injection h with h
      subst h
      rfl
    | cons c r =>
      simp only [lexAux] at h
      split at h
      · exact absurd h (by simp)
      · rename_i k m _
        split at h
        · exact absurd h (by simp)
        · split at h
          · exact absurd h (by simp)
          · rename_i ls' hrec
            injection h with h
            subst h
            have hrest := ih _ _ hrec
            simp only [flat, hrest]
            exact List.take_append_drop m (c :: r)

/-- T01. Lexing loses nothing: the lexemes of a text, concatenated, are the text. -/
theorem lex_lossless (s : Bytes) (ls : List Lexeme) (h : lex s = some ls) : flat ls = s := by
  unfold lex at h
  split at h
  · cases hl : lexAux (s.drop 3).length (s.drop 3) with
    | none => rw [hl] at h; exact absurd h (by simp)
    | some ls' =>
      rw [hl] at h
      simp only [Option.map] at h
      injection h with h
      subst h
      have hrest := lexAux_flat _ _ _ hl
      simp only [flat, hrest]
      exact List.take_append_drop 3 s
  · exact lexAux_flat _ _ _ h

/-! ## Part 2. What an edit script can and cannot change -/

theorem editable_kind (l : Lexeme) (h : editable l = true) :
    l.kind = .ws ∨ l.kind = .word ∨ l.kind = .punct := by
  unfold editable at h
  cases hsp : (l == sp) with
  | true =>
    have : l = sp := by simpa using hsp
    subst this
    exact Or.inl rfl
  | false =>
    rw [hsp] at h
    simp only [Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    cases h.1 with
    | inl hw => exact Or.inr (Or.inl hw)
    | inr hp => exact Or.inr (Or.inr hp)

theorem filter_isNl_of_noNl : ∀ (b : Bytes), noNl b = true → b.filter isNl = [] := by
  intro b
  induction b with
  | nil => intro _; rfl
  | cons c r ih =>
    intro h
    simp only [noNl, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hr : noNl r = true := by simpa [noNl] using h.2
    simp [List.filter, h.1, ih hr]

theorem editable_countNl (l : Lexeme) (h : editable l = true) : countNl l.bytes = 0 := by
  unfold editable at h
  cases hsp : (l == sp) with
  | true =>
    have : l = sp := by simpa using hsp
    subst this
    decide
  | false =>
    rw [hsp] at h
    simp only [Bool.false_or, Bool.and_eq_true] at h
    simp [countNl, filter_isNl_of_noNl _ h.2]

theorem countNl_append (a b : Bytes) : countNl (a ++ b) = countNl a + countNl b := by
  simp [countNl, List.filter_append]

/-- T02. An admissible edit script moves no comment and no line terminator. -/
theorem notes_conserved : ∀ (ops : List Op), ops.all okOp = true → notes (dst ops) = notes (src ops) := by
  intro ops
  induction ops with
  | nil => intro _; rfl
  | cons op r ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ihr := ih h.2
    cases op with
    | keep l => simp only [dst, src, notes, List.filter_cons] at ihr ⊢; rw [ihr]
    | put l =>
      have hk := editable_kind l h.1
      have : (l.kind == .lcom || l.kind == .bcom || l.kind == .nl) = false := by
        rcases hk with hk | hk | hk <;> rw [hk] <;> rfl
      simp only [dst, src, notes, List.filter_cons, this] at ihr ⊢
      exact ihr
    | drop l =>
      have hk := editable_kind l h.1
      have : (l.kind == .lcom || l.kind == .bcom || l.kind == .nl) = false := by
        rcases hk with hk | hk | hk <;> rw [hk] <;> rfl
      simp only [dst, src, notes, List.filter_cons, this] at ihr ⊢
      exact ihr

/-- T03. An admissible edit script moves no string literal and no number literal. -/
theorem literals_conserved : ∀ (ops : List Op), ops.all okOp = true →
    literals (dst ops) = literals (src ops) := by
  intro ops
  induction ops with
  | nil => intro _; rfl
  | cons op r ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ihr := ih h.2
    cases op with
    | keep l => simp only [dst, src, literals, List.filter_cons] at ihr ⊢; rw [ihr]
    | put l =>
      have hk := editable_kind l h.1
      have : (l.kind == .str || l.kind == .num) = false := by
        rcases hk with hk | hk | hk <;> rw [hk] <;> rfl
      simp only [dst, src, literals, List.filter_cons, this] at ihr ⊢
      exact ihr
    | drop l =>
      have hk := editable_kind l h.1
      have : (l.kind == .str || l.kind == .num) = false := by
        rcases hk with hk | hk | hk <;> rw [hk] <;> rfl
      simp only [dst, src, literals, List.filter_cons, this] at ihr ⊢
      exact ihr

/-- T04. An admissible edit script neither adds nor removes a line terminator. -/
theorem lines_conserved : ∀ (ops : List Op), ops.all okOp = true →
    countNl (flat (dst ops)) = countNl (flat (src ops)) := by
  intro ops
  induction ops with
  | nil => intro _; rfl
  | cons op r ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ihr := ih h.2
    cases op with
    | keep l => simp only [dst, src, flat, countNl_append, ihr]
    | put l => simp only [dst, src, flat, countNl_append, ihr, editable_countNl l h.1, Nat.zero_add]
    | drop l => simp only [dst, src, flat, countNl_append, ihr, editable_countNl l h.1, Nat.zero_add]

/-! ## Part 3. What erasure guarantees, for every reader

The reader is untrusted here: `rd` is an arbitrary function. The three checks alone give the
guarantees, so a wrong reader can make `erase` refuse more, and nothing else. -/

/-- T05. Every result of erasure comes with an admissible edit script between the lexemes of the
hub text and the lexemes of the JavaScript text. -/
theorem eraseWith_script (rd : List Lexeme → Option (List Op)) (b j : Bytes)
    (h : eraseWith rd b = some j) :
    ∃ ops : List Op, lex b = some (src ops) ∧ ops.all okOp = true ∧ lex j = some (dst ops)
      ∧ flat (dst ops) = j := by
  unfold eraseWith eraseChk at h
  split at h
  · exact absurd h (by simp)
  · rename_i ls hls
    split at h
    · exact absurd h (by simp)
    · rename_i ops _
      split at h
      · rename_i hc
        injection h with h
        have h1 : src ops = ls := hc.1 rfl
        have h2 : ops.all okOp = true := hc.2.1 rfl
        have h3 : lex (flat (dst ops)) = some (dst ops) := hc.2.2 rfl
        refine ⟨ops, ?_, h2, ?_, h⟩
        · rw [h1]; exact hls
        · rw [← h]; exact h3
      · exact absurd h (by simp)

/-- T06. Erasure conserves comments, line terminators and literals, in order and byte for byte. -/
theorem eraseWith_conserves (rd : List Lexeme → Option (List Op)) (b j : Bytes)
    (h : eraseWith rd b = some j) :
    ∃ lb lj : List Lexeme, lex b = some lb ∧ lex j = some lj ∧ notes lj = notes lb
      ∧ literals lj = literals lb := by
  obtain ⟨ops, hb, hok, hj, _⟩ := eraseWith_script rd b j h
  exact ⟨src ops, dst ops, hb, hj, notes_conserved ops hok, literals_conserved ops hok⟩

/-- T07. Erasure conserves the number of line terminators, so line `n` of the hub text is line
`n` of the JavaScript text. -/
theorem eraseWith_lines (rd : List Lexeme → Option (List Op)) (b j : Bytes)
    (h : eraseWith rd b = some j) : countNl j = countNl b := by
  obtain ⟨ops, hb, hok, _, hj⟩ := eraseWith_script rd b j h
  have hflat : flat (src ops) = b := lex_lossless b (src ops) hb
  rw [← hj, ← hflat]
  exact lines_conserved ops hok

/-! ## Part 4. The two directions of the leg, for every elaborator -/

theorem toBjs_spec (adv : Bytes → Option Bytes) (j b : Bytes) :
    toBjs adv j = some b ↔ (adv j = some b ∧ erase b = some j) := by
  constructor
  · intro h
    unfold toBjs toBjsChk at h
    split at h
    · exact absurd h (by simp)
    · rename_i b' hb'
      split at h
      · rename_i he
        injection h with h
        subst h
        exact ⟨hb', he rfl⟩
      · exact absurd h (by simp)
  · intro h
    unfold toBjs toBjsChk
    rw [h.1]
    simp [h.2]

theorem toJs_spec (adv : Bytes → Option Bytes) (b j : Bytes) :
    toJs adv b = some j ↔ (erase b = some j ∧ adv j = some b) := by
  constructor
  · intro h
    unfold toJs toJsChk at h
    split at h
    · exact absurd h (by simp)
    · rename_i j' hj'
      split at h
      · rename_i ha
        injection h with h
        subst h
        exact ⟨hj', ha rfl⟩
      · exact absurd h (by simp)
  · intro h
    unfold toJs toJsChk
    rw [h.1]
    simp [h.2]

/-- T08. `JS -> BJS -> JS` is the identity on bytes, whatever the elaborator does. -/
theorem js_roundtrip (adv : Bytes → Option Bytes) (j b : Bytes) (h : toBjs adv j = some b) :
    toJs adv b = some j := by
  have h' := (toBjs_spec adv j b).mp h
  exact (toJs_spec adv b j).mpr ⟨h'.2, h'.1⟩

/-- T09. `BJS -> JS -> BJS` is the identity on bytes, whatever the elaborator does. -/
theorem bjs_roundtrip (adv : Bytes → Option Bytes) (b j : Bytes) (h : toJs adv b = some j) :
    toBjs adv j = some b := by
  have h' := (toJs_spec adv b j).mp h
  exact (toBjs_spec adv j b).mpr ⟨h'.2, h'.1⟩

/-- T10. The two directions of leg E are inverse partial functions. -/
theorem legE_iso (adv : Bytes → Option Bytes) : (legE adv).Iso := by
  intro j b
  exact ⟨js_roundtrip adv j b, bjs_roundtrip adv b j⟩

/-- T11. Two JavaScript texts never share a hub text. -/
theorem toBjs_injective (adv : Bytes → Option Bytes) (j₁ j₂ b : Bytes)
    (h₁ : toBjs adv j₁ = some b) (h₂ : toBjs adv j₂ = some b) : j₁ = j₂ := by
  have e₁ := ((toBjs_spec adv j₁ b).mp h₁).2
  have e₂ := ((toBjs_spec adv j₂ b).mp h₂).2
  rw [e₁] at e₂
  injection e₂

/-- T12. Two hub texts never share a JavaScript text. -/
theorem toJs_injective (adv : Bytes → Option Bytes) (b₁ b₂ j : Bytes)
    (h₁ : toJs adv b₁ = some j) (h₂ : toJs adv b₂ = some j) : b₁ = b₂ := by
  have e₁ := ((toJs_spec adv b₁ j).mp h₁).2
  have e₂ := ((toJs_spec adv b₂ j).mp h₂).2
  rw [e₁] at e₂
  injection e₂

/-- T13. An accepted conversion conserves line terminators, comments and literals. It holds for
whatever hub text the elaborator proposed: nothing travels in whitespace or in a comment. -/
theorem accepted_conserves (adv : Bytes → Option Bytes) (j b : Bytes) (h : toBjs adv j = some b) :
    countNl j = countNl b ∧
    ∃ lb lj : List Lexeme, lex b = some lb ∧ lex j = some lj ∧ notes lj = notes lb
      ∧ literals lj = literals lb := by
  have he : eraseWith scan b = some j := ((toBjs_spec adv j b).mp h).2
  exact ⟨eraseWith_lines scan b j he, eraseWith_conserves scan b j he⟩

/-! ## Part 5. Composition: the composites Core Principle 6 names -/

/-- T14. Inverse partial functions compose. -/
theorem PLens.comp_iso {α β γ : Type} (l₁ : PLens α β) (l₂ : PLens β γ)
    (h₁ : l₁.Iso) (h₂ : l₂.Iso) : (l₁.comp l₂).Iso := by
  intro a c
  constructor
  · intro h
    simp only [PLens.comp] at h ⊢
    cases hb : l₁.fwd a with
    | none => rw [hb] at h; exact absurd h (by simp [Option.bind])
    | some b =>
      rw [hb] at h
      have hc : l₂.fwd b = some c := by simpa [Option.bind] using h
      have hb' := (h₁ a b).mp hb
      have hc' := (h₂ b c).mp hc
      rw [hc']
      simpa [Option.bind] using hb'
  · intro h
    simp only [PLens.comp] at h ⊢
    cases hb : l₂.bwd c with
    | none => rw [hb] at h; exact absurd h (by simp [Option.bind])
    | some b =>
      rw [hb] at h
      have ha : l₁.bwd b = some a := by simpa [Option.bind] using h
      have hb' := (h₂ b c).mpr hb
      have ha' := (h₁ a b).mpr ha
      rw [ha']
      simpa [Option.bind] using hb'

/-- T15. `JS -> BJS -> X -> BJS -> JS` is the identity on bytes for every second leg `X` whose
directions are inverse partial functions; for `X = C#-S` this is `JS -> C# -> JS`. -/
theorem composite_js_roundtrip {γ : Type} (adv : Bytes → Option Bytes) (legR : PLens Bytes γ)
    (hR : legR.Iso) (j : Bytes) (c : γ) (h : ((legE adv).comp legR).fwd j = some c) :
    ((legE adv).comp legR).bwd c = some j :=
  ((PLens.comp_iso (legE adv) legR (legE_iso adv) hR) j c).mp h

/-- T16. The other composite: `X -> BJS -> JS -> BJS -> X`; for `X = C#-S`, `C# -> JS -> C#`. -/
theorem composite_target_roundtrip {γ : Type} (adv : Bytes → Option Bytes) (legR : PLens Bytes γ)
    (hR : legR.Iso) (c : γ) (j : Bytes) (h : ((legE adv).comp legR).bwd c = some j) :
    ((legE adv).comp legR).fwd j = some c :=
  ((PLens.comp_iso (legE adv) legR (legE_iso adv) hR) j c).mpr h

end JsBjsLens

namespace JsBjsLens

/-! ## Part 6. Witnesses: the theorems above are not vacuous

Each example is a hub text and the JavaScript text `erase` gives for it, checked by the kernel.
Together they use every respelling of section 6.2 and every mark of section 6.3. -/

/-- W01. Function header, return type, function type, arrow function (the worked example). -/
theorem w01_functions :
    erase (W "fn makeAdder(offset: num) -> (x: num) -> num {\n    return (x: num) -> num => x + offset;\n}\n")
      = some (W "function makeAdder(offset: number): (x: number) => number {\n    return (x: number): number => x + offset;\n}\n") := by
  decide +kernel

/-- W02. Record type, record literal mark. -/
theorem w02_records :
    erase (W "type Point = { x: num, y: num };\nlet p: Point = Point{ x: 3, y: 4 };")
      = some (W "type Point = { x: number, y: number };\nlet p: Point = { x: 3, y: 4 };") := by
  decide +kernel

/-- W03. Array literal mark, builtin-member marks, equality. -/
theorem w03_arrays :
    erase (W "let data: Array<num> = <num>[42, 7, 19];\nlet hi: num = data.@length - 1;\ndata.@push(25);\nif (hi == 2 && hi != 3) { hi = 0; }")
      = some (W "let data: Array<number> = [42, 7, 19];\nlet hi: number = data.length - 1;\ndata.push(25);\nif (hi === 2 && hi !== 3) { hi = 0; }") := by
  decide +kernel

/-- W04. Class members: the member marker, modifiers, a computed member name, a field named `fn`. -/
theorem w04_class :
    erase (W "class A extends B implements I {\n  static fn make() -> A { return new A(); }\n  get fn area() -> num { return this.w; }\n  fn [Symbol.dispose]() -> void { }\n  fn: (x: num) -> num;\n}")
      = some (W "class A extends B implements I {\n  static make(): A { return new A(); }\n  get area(): number { return this.w; }\n  [Symbol.dispose](): void { }\n  fn: (x: number) => number;\n}") := by
  decide +kernel

/-- W05. `for fresh`. -/
theorem w05_for_fresh :
    erase (W "for fresh (let i: num = 0; i < 3; i = i + 1) { fs.@push(() -> num => i); }")
      = some (W "for (let i: number = 0; i < 3; i = i + 1) { fs.push((): number => i); }") := by
  decide +kernel

/-- W06. The dynamic tier and the narrowing marks. -/
theorem w06_dynamic :
    erase (W "let v: dyn = dyn(1);\nif (typeof v == \"number\") { return v!num + 1; }\nlet d: dict = dict{ a: dyn(1) };\nif (v @instanceof Dog) { v!Dog.bark(); }")
      = some (W "let v: unknown = 1;\nif (typeof v === \"number\") { return v + 1; }\nlet d: Record<string, unknown> = { a: 1 };\nif (v instanceof Dog) { v.bark(); }") := by
  decide +kernel

/-- W07. Gaps travel untouched: a byte order mark, comments, tabs, CR LF, no final line end. -/
theorem w07_gaps :
    erase ([239, 187, 191] ++ W "fn /* a */ f(x: /* b */ num) -> num {\r\n\treturn x; // c\r\n}")
      = some ([239, 187, 191] ++ W "function /* a */ f(x: /* b */ number): number {\r\n\treturn x; // c\r\n}") := by
  decide +kernel

/-- W08. Hub words are ordinary identifiers outside type position. -/
theorem w08_hub_words_as_names :
    erase (W "fn apply(fn: (x: num) -> num, str: str, num: num) -> num { return fn(num) + o.dyn(1); }")
      = some (W "function apply(fn: (x: number) => number, str: string, num: number): number { return fn(num) + o.dyn(1); }") := by
  decide +kernel

/-- W09. A user type named like a hub type word carries one more underscore in the hub. -/
theorem w09_type_name_escape :
    erase (W "class num_ { }\nlet a: num_ = new num_();\nlet b: num__ | null = null;")
      = some (W "class num { }\nlet a: num = new num();\nlet b: num_ | null = null;") := by
  decide +kernel

/-- W10. Optional types and the plain narrowing mark. -/
theorem w10_optionals :
    erase (W "let x: num | undefined = undefined;\nif (x != undefined) { y = x! + 1; }")
      = some (W "let x: number | undefined = undefined;\nif (x !== undefined) { y = x + 1; }") := by
  decide +kernel

/-- An elaborator that knows one program. -/
def advOne : Bytes → Option Bytes := fun j =>
  if j = W "function inc(x: number): number { return x + 1; }" then
    some (W "fn inc(x: num) -> num { return x + 1; }")
  else none

/-- W11. The premise of T08 holds for a concrete elaborator and text. -/
theorem w11_forward_accepts :
    toBjs advOne (W "function inc(x: number): number { return x + 1; }")
      = some (W "fn inc(x: num) -> num { return x + 1; }") := by
  decide +kernel

/-- W12. The premise of T09 holds for a concrete elaborator and text. -/
theorem w12_backward_accepts :
    toJs advOne (W "fn inc(x: num) -> num { return x + 1; }")
      = some (W "function inc(x: number): number { return x + 1; }") := by
  decide +kernel

/-! ## Part 7. Faults: what each check is for

For each check there is a hostile reader or elaborator that the full set of checks refuses, that
is accepted as soon as exactly that check is switched off, and whose accepted result breaks the
property the check stands for. -/

/-- A reader that ignores its input. -/
def rdForge : List Lexeme → Option (List Op) := fun _ => some [.keep ⟨.word, W "x"⟩]

/-- A reader that deletes every comment. -/
def rdDropComments : List Lexeme → Option (List Op) := fun ls =>
  some (ls.map (fun l => if l.kind == .lcom || l.kind == .bcom then .drop l else .keep l))

/-- A reader that deletes every single space. -/
def rdDropSpaces : List Lexeme → Option (List Op) := fun ls =>
  some (ls.map (fun l => if l == sp then .drop l else .keep l))

/-- F01. Check `reads`. A reader that answers with a script for another text is refused; only
this check refuses it; without the check a string literal is replaced by a name. -/
theorem f01_reads :
    eraseChk Checks.all rdForge (W "\"a\"") = none
    ∧ eraseChk { reads := false, edits := true, relex := true } rdForge (W "\"a\"") = some (W "x")
    ∧ eraseChk { reads := true, edits := false, relex := true } rdForge (W "\"a\"") = none
    ∧ eraseChk { reads := true, edits := true, relex := false } rdForge (W "\"a\"") = none := by
  decide +kernel

/-- F02. Check `edits`. A reader that deletes a comment is refused; only this check refuses it;
without the check the comment is lost. -/
theorem f02_edits :
    eraseChk Checks.all rdDropComments (W "a/* c */+b") = none
    ∧ eraseChk { reads := true, edits := false, relex := true } rdDropComments (W "a/* c */+b")
        = some (W "a+b")
    ∧ eraseChk { reads := false, edits := true, relex := true } rdDropComments (W "a/* c */+b") = none
    ∧ eraseChk { reads := true, edits := true, relex := false } rdDropComments (W "a/* c */+b") = none := by
  decide +kernel

/-- F03. Check `relex`. A reader whose admissible edits make two tokens touch is refused; only
this check refuses it; without the check two names become one. -/
theorem f03_relex :
    eraseChk Checks.all rdDropSpaces (W "a b") = none
    ∧ eraseChk { reads := true, edits := true, relex := false } rdDropSpaces (W "a b") = some (W "ab")
    ∧ eraseChk { reads := false, edits := true, relex := true } rdDropSpaces (W "a b") = none
    ∧ eraseChk { reads := true, edits := false, relex := true } rdDropSpaces (W "a b") = none := by
  decide +kernel

/-- An elaborator that answers with the hub text of another program. -/
def advWrong : Bytes → Option Bytes := fun _ => some (W "let y: num = 2;")

/-- F04. The gate of `JS -> BJS`. A wrong elaborator is refused; without the gate its answer is
accepted and does not lead back to the source. -/
theorem f04_forward_gate :
    toBjs advWrong (W "let x: number = 1;") = none
    ∧ toBjsChk false advWrong (W "let x: number = 1;") = some (W "let y: num = 2;")
    ∧ erase (W "let y: num = 2;") ≠ some (W "let x: number = 1;") := by
  decide +kernel

/-- An elaborator that never writes a narrowing mark. -/
def advNoMark : Bytes → Option Bytes := fun j =>
  if j = W "y = x + 1;" then some (W "y = x + 1;") else none

/-- F05. The gate of `BJS -> JS`. A hub text with a mark the elaborator does not write is
refused; without the gate it is accepted, and converting back gives another hub text. -/
theorem f05_backward_gate :
    toJs advNoMark (W "y = x! + 1;") = none
    ∧ toJsChk false advNoMark (W "y = x! + 1;") = some (W "y = x + 1;")
    ∧ toBjs advNoMark (W "y = x + 1;") = some (W "y = x + 1;")
    ∧ W "y = x + 1;" ≠ W "y = x! + 1;" := by
  decide +kernel

/-- F06. Marks are claims: `erase` alone does not tell two hub texts apart that differ in a
mark, so the gate of `BJS -> JS` is needed. -/
theorem f06_erase_forgets_marks :
    erase (W "y = x! + 1;") = erase (W "y = x + 1;") ∧ erase (W "y = x + 1;") = some (W "y = x + 1;") := by
  decide +kernel

/-! ## Part 8. Hazards found while the design was formalized

Each theorem states what the reader does with a text the earlier design did not rule out. -/

/-- H01. A call of a user function named `dyn` reads as the injection mark, so its erasure is
another program. The strict domain has to refuse a value named `dyn` (section 6.4). -/
theorem h01_dyn_collision :
    erase (W "fn main() -> num { return dyn(41); }") = some (W "function main(): number { return 41; }")
    ∧ toBjs (fun _ => some (W "fn main() -> num { return dyn(41); }"))
        (W "function main(): number { return dyn(41); }") = none := by
  decide +kernel

/-- H02. Token fusion: `<` directly in front of an array literal mark lexes as `<<`. -/
theorem h02_fusion_shift :
    erase (W "let b: bool = a<<num>[1, 2].@length;") = none
    ∧ erase (W "let b: bool = a< <num>[1, 2].@length;")
        = some (W "let b: boolean = a< [1, 2].length;") := by
  decide +kernel

/-- H03. Token fusion: a narrowing mark directly in front of `==` lexes as `!==`. -/
theorem h03_fusion_narrow_equal :
    erase (W "if (x != undefined) { z = x!==y; }") = none
    ∧ erase (W "if (x != undefined) { z = x! ==y; }")
        = some (W "if (x !== undefined) { z = x ===y; }") := by
  decide +kernel

/-- H04. Token fusion: a keyword directly in front of a mark that starts with a letter. -/
theorem h04_fusion_keyword :
    erase (W "fn f() -> Point { returnPoint{ x: 1, y: 2 }; }") = none
    ∧ erase (W "fn f() -> Point { return Point{ x: 1, y: 2 }; }")
        = some (W "function f(): Point { return { x: 1, y: 2 }; }") := by
  decide +kernel

/-- H05. Rigid slots: one space on each side of `->`, none between a mark and its bracket, one
after the member marker. -/
theorem h05_rigid_slots :
    erase (W "fn f()  -> num { return 1; }") = none
    ∧ erase (W "fn f() ->  num { return 1; }") = none
    ∧ erase (W "let p: Point = Point { x: 3, y: 4 };") = none
    ∧ erase (W "let a: Array<num> = <num> [1];") = none
    ∧ erase (W "class A { fn  area() -> num { return 1; } }") = none
    ∧ erase (W "let v: dyn = dyn( 1);") = none
    ∧ erase (W "let v: dyn = dyn(1 );") = none := by
  decide +kernel

/-- H06. A literal without its mark is not a hub text. -/
theorem h06_unmarked_literals :
    erase (W "let a: Array<num> = [1];") = none
    ∧ erase (W "let p: Point = { x: 3, y: 4 };") = none := by
  decide +kernel

/-- H07. JavaScript spellings are not hub spellings. -/
theorem h07_js_spellings_refused :
    erase (W "let a: number = 1;") = none
    ∧ erase (W "if (a === b) { }") = none
    ∧ erase (W "function f() -> num { return 1; }") = none
    ∧ erase (W "fn f(): num { return 1; }") = none
    ∧ erase (W "let f: (x: num) => num = g;") = none := by
  decide +kernel

/-- H08. A type atom has one spelling. -/
theorem h08_type_spelling :
    erase (W "let x: num  | undefined = undefined;") = none
    ∧ erase (W "let x: num | undefined | null = undefined;") = none
    ∧ erase (W "let x: Array< num > = <num>[1];") = none
    ∧ erase (W "let f: (x:num) -> num = g;") = none := by
  decide +kernel

end JsBjsLens

/-! ## Axioms

Every line printed below must name no axiom, or only `propext` and `Quot.sound`. -/

#print axioms JsBjsLens.lex_lossless
#print axioms JsBjsLens.notes_conserved
#print axioms JsBjsLens.literals_conserved
#print axioms JsBjsLens.lines_conserved
#print axioms JsBjsLens.eraseWith_script
#print axioms JsBjsLens.eraseWith_conserves
#print axioms JsBjsLens.eraseWith_lines
#print axioms JsBjsLens.js_roundtrip
#print axioms JsBjsLens.bjs_roundtrip
#print axioms JsBjsLens.legE_iso
#print axioms JsBjsLens.toBjs_injective
#print axioms JsBjsLens.toJs_injective
#print axioms JsBjsLens.accepted_conserves
#print axioms JsBjsLens.PLens.comp_iso
#print axioms JsBjsLens.composite_js_roundtrip
#print axioms JsBjsLens.composite_target_roundtrip
#print axioms JsBjsLens.w01_functions
#print axioms JsBjsLens.w02_records
#print axioms JsBjsLens.w03_arrays
#print axioms JsBjsLens.w04_class
#print axioms JsBjsLens.w05_for_fresh
#print axioms JsBjsLens.w06_dynamic
#print axioms JsBjsLens.w07_gaps
#print axioms JsBjsLens.w08_hub_words_as_names
#print axioms JsBjsLens.w09_type_name_escape
#print axioms JsBjsLens.w10_optionals
#print axioms JsBjsLens.w11_forward_accepts
#print axioms JsBjsLens.w12_backward_accepts
#print axioms JsBjsLens.f01_reads
#print axioms JsBjsLens.f02_edits
#print axioms JsBjsLens.f03_relex
#print axioms JsBjsLens.f04_forward_gate
#print axioms JsBjsLens.f05_backward_gate
#print axioms JsBjsLens.f06_erase_forgets_marks
#print axioms JsBjsLens.h01_dyn_collision
#print axioms JsBjsLens.h02_fusion_shift
#print axioms JsBjsLens.h03_fusion_narrow_equal
#print axioms JsBjsLens.h04_fusion_keyword
#print axioms JsBjsLens.h05_rigid_slots
#print axioms JsBjsLens.h06_unmarked_literals
#print axioms JsBjsLens.h07_js_spellings_refused
#print axioms JsBjsLens.h08_type_spelling

/-! ## Running the model on files

`lean --run JsBjsLens.lean a.js a.bjs b.js b.bjs …` reads each pair and checks that `erase` of the
hub text is the JavaScript text, byte for byte. -/

def bytesOfFile (ba : ByteArray) : JsBjsLens.Bytes := ba.toList.map UInt8.toNat

def firstDiff : List Nat → List Nat → Nat → Nat
  | a :: as, b :: bs, n => if a = b then firstDiff as bs (n + 1) else n
  | _, _, n => n

def checkPairs : List String → Nat → IO Nat
  | js :: bjs :: rest, bad => do
    let j ← IO.FS.readBinFile js
    let b ← IO.FS.readBinFile bjs
    match JsBjsLens.erase (bytesOfFile b) with
    | none =>
      IO.println s!"REFUSED  {bjs}"
      checkPairs rest (bad + 1)
    | some out =>
      if out = bytesOfFile j then
        IO.println s!"ok       {bjs}"
        checkPairs rest bad
      else
        IO.println s!"DIFFERS  {bjs} (first difference at byte {firstDiff out (bytesOfFile j) 0})"
        checkPairs rest (bad + 1)
  | _, bad => pure bad

def main (args : List String) : IO UInt32 := do
  let bad ← checkPairs args 0
  IO.println s!"pairs that failed: {bad}"
  pure (if bad = 0 then 0 else 1)
