# Deep Research: Syntax-to-Semantic Conversion in Formal Verification

**Date:** 2026-12-20  
**Focus:** How verified compilers handle the syntax → semantics translation gap

## Overview

The **syntax-to-semantic conversion** problem is the gap between:
1. **Concrete syntax** - What the programmer writes (text strings, tokens, parse trees)
2. **Abstract syntax** - Program structure (AST nodes, expressions, statements)
3. **Semantic representation** - Meaning (operational semantics, denotational semantics, type judgments)

Every verified compiler must bridge this gap with machine-checked correctness.

## The Three-Layer Problem

### Layer 1: Text → Tokens (Lexing)

**Challenge:** Prove lexer produces correct token stream from source text.

**State-of-art solutions (2024-2026):**

#### Coqlex (2024)
- Generates lexers with Coq correctness proofs
- Uses Brzozowski derivatives
- Used in industrial Ada lexer
- **Theorem:** `lex(text) = tokens ↔ tokens matches regexp`

```coq
Theorem lexer_correct : ∀ text tokens,
  lex text = tokens →
  matches regexp (concat tokens) = true
```

**Research finding:** "Even CompCert's lexer is generated using OCamllex and remains unverified."

#### ZipLex (CAV 2026) - Invertible Lexing

- **Novel contribution:** Proves lexing and printing are **mutual inverses**
- Verified in Stainless (SMT-based deductive verifier for Scala)
- Linear time via verified memoization
- **Round-trip theorem:** `lex(print(tokens)) = tokens`

```scala
theorem lex_print_inverse : ∀ tokens,
  lex(print(tokens)) = tokens

theorem print_lex_inverse : ∀ text,
  well_formed(text) →
  print(lex(text)) = text
```

**Key insight:** This is the first step toward verified pretty-printing. If you can prove `lex ∘ print = id`, you've verified token-level round-tripping.

### Layer 2: Tokens → AST (Parsing)

**Challenge:** Prove parser builds correct abstract syntax tree from tokens.

**State-of-art solutions (2024-2026):**

#### Verified Earley Parser (ITP 2024)

- General context-free parsing
- Isabelle/HOL proof
- **Soundness:** Parser only produces valid parse trees
- **Completeness:** Parser finds all valid parse trees (if they exist)

```isabelle
theorem parser_sound : ∀ input tree,
  parse input = Some tree →
  derives grammar (root tree) input

theorem parser_complete : ∀ input,
  (∃ tree, derives grammar (root tree) input) →
  parse input ≠ None
```

#### CompCert LR(1) Parser Validator (ESOP 2012)

- **Validated pattern:** Untrusted Menhir generator + verified validator
- Menhir generates LR(1) automaton from grammar
- Coq validator checks automaton against grammar
- **Theorem:** If validator accepts, parser recognizes exactly the grammar's language

```coq
Definition validate_parser (grammar : Grammar) (automaton : LR1_Automaton) : bool := ...

Theorem validator_correct : ∀ g a,
  validate_parser g a = true →
  (∀ input, accepts_automaton a input ↔ in_language g input)
```

**Research finding:** "Only the validator needs to be formally verified, but not the parser generator itself, reducing the overall proof effort."

#### CakeML PEG Parser (POPL 2014)

- Directly verified PEG parser in HOL4
- Proved sound and complete
- Used in CakeML's own bootstrapping

#### VUPER (CCS 2026) - Parser Combinators with Round-Trip

- ASN.1 UPER binary format parser/serializer
- **Round-trip properties proved:**
  - Strict injection: `serialize(parse(bytes)) = bytes` (no malleability)
  - Weak injection with extensions (forward/backward compatibility)

```rocq
Theorem strict_roundtrip : ∀ msg : Message,
  parse (serialize msg) = Some msg

Theorem serialize_deterministic : ∀ msg,
  ¬has_extensions msg →
  serialize (parse bytes) = bytes
```

**Key insight:** This extends round-tripping from tokens (ZipLex) to structured data formats.

### Layer 3: AST → Semantics (Elaboration)

**Challenge:** Transform surface syntax (AST) into semantic representation with verified correctness.

**This is where most verified compilers live.**

#### Pattern 1: Direct Semantic Definition (Small-Step)

**CompCert C approach:**

```coq
(* AST node *)
Inductive expr : Type :=
  | Eval : val → expr
  | Evar : ident → expr
  | Ebinop : binary_operation → expr → expr → expr
  | ...

(* Small-step reduction *)
Inductive step : state → trace → state → Prop :=
  | step_binop : ∀ ge e m op v1 v2 v,
      sem_binary_operation op v1 v2 = Some v →
      step (ExprState (Ebinop op (Eval v1) (Eval v2)) e m)
           E0
           (ExprState (Eval v) e m)
  | ...
```

**Key properties:**
- Determinism: At most one step from each state
- Progress: Well-typed non-values can step
- Preservation: Stepping preserves types

#### Pattern 2: Big-Step Evaluation

**CakeML approach:**

```hol
evaluate env state exp =
  case exp of
    Lit l => (state, Rval (Litv l))
  | Var n => (state, lookup_var env n)
  | App op args =>
      let (state', results) = evaluate_list env state args in
      case results of
        Rval vs => do_app state' op vs
      | Rerr err => (state', Rerr err)
  | ...
```

**Dafny → CakeML (CPP 2026):**

The verified Dafny-subset compiler defines:
1. **Dafny semantics:** Functional big-step for imperative subset
2. **Translation:** Dafny → CakeML AST
3. **Correctness theorem:** Dafny program behavior matches CakeML behavior

```hol
Theorem compiler_correct : ∀ dafny_prog cakeml_prog,
  compile dafny_prog = Some cakeml_prog →
  (∀ input output,
     eval_dafny dafny_prog input = Some output →
     eval_cakeml cakeml_prog input = Some output)
```

#### Pattern 3: Translation Validation at IR Level (R2C2)

**R2C2's C → Rust approach (2026):**

Instead of verifying the translator directly, verify each translation:

```rocq
(* Both C and Rust compiled to LLVM IR *)
Definition c_to_llvm : C.Program → LLVM.Program := ...
Definition rust_to_llvm : Rust.Program → LLVM.Program := ...

(* Refinement relation *)
Definition refines (target source : LLVM.Program) : Prop :=
  ∀ input,
    match run_llvm source input, run_llvm target input with
    | Some v_src, Some v_tgt => related v_tgt v_src
    | None, None => True
    | _, _ => False

(* Per-translation validation *)
Theorem validate_translation : ∀ c_prog rust_prog,
  translates c_prog rust_prog →
  validates c_prog rust_prog = true →
  refines (rust_to_llvm rust_prog) (c_to_llvm c_prog)
```

**Key innovations:**
- **Common IR:** Both languages compiled to LLVM IR (Vellvm semantics)
- **AI-assisted:** GPT agents propose Rocq proofs, kernel checks them
- **Per-translation:** Each translation gets its own proof (not per-translator)
- **Cost:** 23.3 min, $2.91 per translation; 486/519 proved

**Research finding:** "Since Rocq checks the proofs, the agents need not be trusted."

## Deep Dive: Semantic Preservation Patterns

### Pattern A: Simulation Relations

**Used by:** CompCert, CakeML, most verified compilers

```coq
(* Forward simulation *)
Definition forward_simulates (source_sem target_sem : semantics) : Prop :=
  ∃ match_states : source_state → target_state → Prop,
    ∀ s1 t1 s2,
      match_states s1 t1 →
      step_source source_sem s1 s2 →
      ∃ t2, step_target_plus target_sem t1 t2 ∧ match_states s2 t2

(* Backward simulation for optimizations *)
Definition backward_simulates (source_sem target_sem : semantics) : Prop :=
  ∃ match_states : source_state → target_state → Prop,
    ∀ s1 t1 t2,
      match_states s1 t1 →
      step_target target_sem t1 t2 →
      ∃ s2, step_source_plus source_sem s1 s2 ∧ match_states s2 t2
```

**CompCert uses both:**
- Forward simulation: For compilation passes that add detail
- Backward simulation: For optimizations that remove code

**Compositionality:** Simulations compose transitively.

```coq
Theorem compose_simulations : ∀ sem1 sem2 sem3,
  forward_simulates sem1 sem2 →
  forward_simulates sem2 sem3 →
  forward_simulates sem1 sem3
```

### Pattern B: Refinement Relations (R2C2 Style)

**Used by:** R2C2, translation validators

```rocq
(* Data refinement *)
Inductive data_refines : Rust.Value → C.Value → Prop :=
  | refine_int : ∀ n, data_refines (Rust.Int n) (C.Int n)
  | refine_vec : ∀ rs cs,
      Forall2 data_refines rs cs →
      data_refines (Rust.Vec rs) (C.Array (length cs) cs)
  | refine_struct : ∀ fields_r fields_c,
      Forall2 (fun (f_r, v_r) (f_c, v_c) =>
        f_r = f_c ∧ data_refines v_r v_c) fields_r fields_c →
      data_refines (Rust.Struct fields_r) (C.Struct fields_c)

(* Program refinement *)
Definition program_refines (target source : Program) : Prop :=
  ∀ input,
    match eval source input, eval target input with
    | Some v_src, Some v_tgt => data_refines v_tgt v_src
    | None, None => True  (* Both crash/diverge *)
    | _, _ => False       (* Behavior mismatch *)
```

**Key difference from simulation:**
- Simulation: State-to-state steps
- Refinement: Input-to-output behavior

**When to use:**
- Simulation: When you have lockstep execution
- Refinement: When execution structure differs (C loops vs Rust iterators)

### Pattern C: Type Preservation

**Used by:** Typed intermediate languages, System F-style compilers

```coq
(* Translation preserves types *)
Theorem type_preservation : ∀ expr ty,
  Γ ⊢ expr : ty →
  Γ' ⊢ translate expr : translate_type ty

(* Example: closure conversion preserves types *)
Definition closure_convert : Expr → Expr := ...

Theorem closure_convert_typed : ∀ Γ e τ,
  typing Γ e τ →
  typing Γ_clo (closure_convert e) τ_clo
  where τ_clo = translate_closure_type τ
```

**CompCertO (PLDI 2021)** uses open simulations with type refinement for separate compilation.

## Critical Research Finding: The Parser Gap

**From verified-source-to-source-latest.md:**

> "No verified JavaScript parser, no verified C++ pretty-printer, no verified C# pretty-printer was found."

**What exists:**
- Verified lexers (Coqlex, ZipLex)
- Verified parser frameworks (Earley, PEG, combinators)
- Verified parser validators (CompCert LR(1))

**What doesn't exist:**
- Instantiation for JavaScript
- Instantiation for C++
- Instantiation for C#

**Why this matters for JS→C++ compiler:**

```
TypeScript/JS source text
    ↓ [PARSER - UNTRUSTED]
  AST
    ↓ [Type checking]
  Typed AST
    ↓ [VERIFIED: Transform to Core IR]
  Core IR
    ↓ [VERIFIED: Passes]
  Optimized Core IR
    ↓ [VALIDATED: Translate to LLVM]
  LLVM IR
    ↓ [LLVM backend - TRUSTED]
  C++/C# code
```

**The parser is in the trust base unless we verify it.**

## Solutions to the Parser Problem

### Solution 1: Validated Parser (CompCert Pattern)

**Generate parser from grammar → Validate it**

```coq
(* 1. Grammar specification *)
Definition js_grammar : Grammar := ...

(* 2. Generate parser (untrusted Menhir) *)
(* 3. Validator checks generator output *)
Definition validate_js_parser 
  (grammar : Grammar) 
  (parser : Parser) : bool := ...

Theorem validator_sound : ∀ g p,
  validate_js_parser g p = true →
  (∀ input tree,
     parse p input = Some tree →
     derives g tree input)
```

**Effort:** Moderate (grammar + validator, not full parser proof)

**Precedent:** CompCert C parser (ESOP 2012)

### Solution 2: Verified Parser Combinators

**Build parser from verified combinators**

```lean
-- Verified combinators
def many {α} (p : Parser α) : Parser (List α) := ...
def seq {α β} (p1 : Parser α) (p2 : Parser β) : Parser (α × β) := ...
def alt {α} (p1 p2 : Parser α) : Parser α := ...

-- Each combinator has correctness theorem
theorem many_correct (p : Parser α) :
  ∀ input results,
    parse (many p) input = Some results →
    (∀ r ∈ results, ∃ inp, parse p inp = Some r)

-- Build JavaScript parser
def js_expr : Parser Expr :=
  alt js_literal
    (alt js_binop
      (alt js_function
        js_call))
```

**Effort:** High (must prove each combinator, then composition)

**Precedent:** CakeML PEG parser (POPL 2014), VUPER (CCS 2026)

### Solution 3: Defer to Future Work

**Accept parser in trust base initially**

```
Phase 1: Parser trusted
  - Focus verification effort on Core IR and passes
  - Use TypeScript's parser (battle-tested)
  - Document parser as trusted component

Phase 2: Add validated parser
  - Write grammar specification
  - Generate + validate parser
  - Reduce trust base

Phase 3: Fully verified parser (stretch goal)
  - Verified parser combinators for JavaScript
  - Full end-to-end verification
```

**Research finding:** "The parser being unverified is not unusual. Even CompCert's lexer and parser were initially unverified, and the lexer remains unverified today."

## Deep Dive: Pretty-Printing and Round-Trips

### The Round-Trip Problem

For C++/C# code generation, we want:

```
Core IR → LLVM IR → C++ text → C++ compiler → executable
```

**Question:** How do we know the C++ text represents the LLVM IR correctly?

### Approaches

#### Approach 1: Verify the Pretty-Printer

**Direct verification:**

```lean
-- AST to text
def pp_expr : Expr → String
  | Expr.num n => toString n
  | Expr.add e1 e2 => pp_expr e1 ++ " + " ++ pp_expr e2
  | ...

-- Parser
def parse_expr : String → Option Expr := ...

-- Round-trip theorem
theorem pp_parse_roundtrip : ∀ e,
  parse_expr (pp_expr e) = Some e
```

**Research status:** No verified C++ or C# pretty-printer exists.

**Closest work:**
- **A Pretty Expressive Printer** (OOPSLA 2023, Lean): Proves validity and optimality, NOT round-tripping
- **ZipLex** (CAV 2026): Proves lex/print inverse for **tokens**, not AST
- **Biparsers** (PACMPL 2025): Formalizes bidirectional printer, no machine-checked proof

#### Approach 2: Validate at Lower Level (R2C2 Pattern)

**Don't verify printer—validate the result:**

```
Core IR → LLVM IR → C++ text
                ↓
           C++ compiler
                ↓
           LLVM IR'
                ↓
        [Check: LLVM IR' refines LLVM IR]
```

**Validation check:**

```rocq
(* Original LLVM IR *)
llvm_original : LLVM.Module

(* Generated C++ compiled back to LLVM *)
llvm_roundtrip : LLVM.Module

(* Refinement check *)
Check refines llvm_roundtrip llvm_original

(* If check passes, C++ correctly represents LLVM *)
```

**Advantages:**
- Don't need verified C++ parser/pretty-printer
- Reuse existing C++ compilers (Clang)
- Per-output validation catches bugs

**Disadvantages:**
- Relies on C++ compiler being correct (mostly true for Clang)
- Can't catch C++ compiler bugs
- Slower (must compile C++ for every validation)

**Research finding:** R2C2 uses this pattern for C→Rust translation at LLVM level. "23.3 minutes per validation" suggests it's practical.

#### Approach 3: Trust the Pretty-Printer

**Accept C++/C# code generator as trusted**

```
Verified: Core IR → LLVM IR
Trusted:  LLVM IR → C++ text
Trusted:  C++ compiler → executable
```

**Rationale:**
- Pretty-printing is simpler than parsing (no ambiguity)
- C++ compilers are battle-tested
- Can add validation later

**Research finding:** "The consequence. A verified JavaScript-to-C++ or JavaScript-to-C# converter would have to be verified against a hand-written subset semantics on both sides."

## Summary: State of the Art (2024-2026)

### What Works Today

| Component | Best Practice | Precedent |
|-----------|---------------|-----------|
| Lexing | Verified generator (Coqlex) or validated | Coqlex (Coq), ZipLex (Stainless) |
| Parsing | Validated parser (Menhir pattern) | CompCert (Coq), Earley (Isabelle) |
| AST → Semantics | Direct small-step or big-step definition | CompCert, CakeML |
| Transformations | Simulation or refinement proofs | CompCert (simulation), R2C2 (refinement) |
| Code generation | Per-output validation at IR level | R2C2 (Rocq), arm-tv (Alive2 extended) |
| Round-tripping | Token-level (ZipLex), binary (VUPER) | CAV 2026, CCS 2026 |

### What Doesn't Exist

- Verified JavaScript parser
- Verified C++ pretty-printer  
- Verified C# pretty-printer
- Full-language source-to-source verification (Dafny→CakeML is **subset** only)
- Round-trip theorem for full source languages

### Recommended Stack for JS→C++ Compiler

```
Layer 1: Lexing
  - Use Coqlex pattern or trust TypeScript lexer

Layer 2: Parsing  
  - Phase 1: Trust TypeScript parser
  - Phase 2: Menhir-style validation

Layer 3: Type checking
  - Trust TypeScript type checker (battle-tested)
  - Or: verify subset type system

Layer 4: AST → Core IR
  - VERIFY: Define Core IR semantics
  - VERIFY: Prove translation preserves types

Layer 5: Core IR passes
  - VERIFY: Each pass with simulation proof

Layer 6: Core IR → LLVM IR
  - VALIDATE: Per-function refinement check (R2C2 style)

Layer 7: LLVM IR → C++
  - Phase 1: Trust LLVM backend + pretty-printer
  - Phase 2: Validate by compiling C++ back to LLVM and checking refinement
```

## Effort Estimates (From Research)

| Component | Lines of Proof | Person-Months | Source |
|-----------|----------------|---------------|--------|
| Validated parser | 500-1,000 | 1-2 | CompCert parser |
| Core IR semantics | 2,000-4,000 | 3-6 | CompCert IRs |
| One transformation pass | 1,500-3,000 | 2-4 | CakeML, CompCert |
| Per-translation validator | 2,000-3,000 | 3-5 | R2C2 validator soundness |
| **Total (excl. parser)** | **~10,000** | **15-25** | Based on precedents |

**With AI assistance:** 10-20 person-months based on SafeJIT (74:1 proof-to-code, 4 weeks).

## References

Based on research from:
- `docs/wiki/sources/verified-source-to-source-latest.md` (R2C2, Dafny→CakeML, verified parsers)
- `docs/wiki/sources/translation-validation-deep.md` (Alive2, arm-tv, TurboTV, validation patterns)
- `docs/raw/formal-verification/verified-source-to-source-latest.md` (Full technical details)
- `docs/wiki/concepts/verified-transformations.md` (Transformation patterns)
- `docs/wiki/sources/compcert-family-deep-dive.md` (CompCert passes and trust base)
