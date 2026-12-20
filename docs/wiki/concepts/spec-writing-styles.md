---
title: How specifications are written
type: concept
summary: The three specifications use different notations and normative language, and express semantics in three distinct styles — numbered algorithms, "shall" prose over an abstract machine, and rules with examples.
tags: [spec, javascript, cpp, csharp]
sources: [raw/javascript.md, raw/cpp.md, raw/csharp.md, raw/comparison.md]
updated: 2026-12-20
---

# How specifications are written

A specification has to do three things: say what programs look like (grammar), say what is required (normative language), and say what constructs mean (semantics). The three specifications in this wiki make different choices for each.

## Grammar

All three separate a **lexical grammar** (characters to tokens) from a **syntactic grammar** (tokens to programs), and all three collect the grammar in an annex that is a convenience rather than the definition.

| | ECMAScript | C++ | C# |
|---|---|---|---|
| Notation | Context-free grammars with a goal symbol | EBNF: italic sans-serif nonterminals, constant-width terminals, `opt` subscript, `one of` | ANTLR-style EBNF: uppercase lexical rules, lowercase parser rules |
| Distinguishing feature | Four grammar families by punctuation: `::` lexical and RegExp, `:` syntactic, `:::` numeric string | Naming conventions (`X-name`, `X-id`, `X-seq`, `X-list`) | Literal strings are implicit tokens |
| Ambiguity | Automatic semicolon insertion (12.10) | `if`/`for`/`while` statement ambiguity; `>` splitting in templates | The `F(G<A, B>(7))` problem, with an explicit disambiguation rule (§6.2.5) |
| Grammar annex | Annex A (informative) | Annex A (informative; deliberately accepts a superset of valid C++) | Annex A (status not recorded in the raw document) |

## Normative language

| Concept | ECMAScript | C++ | C# |
|---|---|---|---|
| Requirement | "must provide and support" | "shall" | "shall" / "shall not" |
| Permission | "may" | "may" | "may" |
| Optional parts | Normative Optional clauses (boxed); Legacy clauses | Conditionally-supported constructs | Conditionally normative text (unsafe code is the largest area) |
| Behaviour left to the implementation | implementation-defined, implementation-approximated, host-defined | implementation-defined (documented, indexed), unspecified (need not be) | implementation-defined, implementation-specific, unspecified, undefined |
| Undefined behaviour | Not a concept; errors are early errors or thrown exceptions | Central: "behavior for which this document imposes no requirements"; catalogued in Annex F | The term exists (Annex B) but safe code has none |
| Invalid programs | Early errors; forbidden extensions | Ill-formed programs; diagnosable rules require a diagnostic; "no diagnostic is required" rules in Annex G | Compile-time errors and warnings; at least one diagnostic, wording left to the implementation |
| Freedom of implementation | May add facilities; must not implement forbidden extensions | The "as if" rule: only observable behaviour must be preserved | Does not prescribe how programs are translated, invoked or given I/O |

## Three styles of semantics

This is the sharpest difference in how the documents read.

### ECMAScript: numbered algorithms

Behaviour is defined by numbered steps ("It performs the following steps when called"), organised as named **abstract operations** (`ToBoolean`, `OrdinaryGet`) and **syntax-directed operations** labelled RS (runtime semantics) or SS (static semantics). Control flow is explicit: a **Completion Record** carries `[[Type]]`, `[[Value]]` and `[[Target]]`; `?` propagates an abrupt completion and `!` asserts a normal one. The reader can, in principle, execute the specification.

### C++: "shall" prose over an abstract machine

Requirements are statements addressed to programs and implementations, backed by defined terms (well-formed, ill-formed, undefined behaviour, …) and the "as if" rule. The core language is prose. The library adds a fixed element vocabulary per function — *Constraints*, *Mandates*, *Constant When*, *Preconditions*, *Hardened preconditions*, *Effects*, *Synchronization*, *Postconditions*, *Result*, *Returns*, *Throws*, *Complexity*, *Remarks*, *Error conditions* — and "Equivalent to" introduces normative code.

### C#: rules with examples

The pattern is: definition paragraph, normative rule, an *Example* block illustrating the edge cases, cross-references. Compile-time rules are stated as "A compile-time error occurs if…". Informative regions are fenced explicitly.

## Specification-only machinery

Only ECMAScript names a category of specification types: Enum, List, Record, Set, Relation, Completion Record, Reference Record, Property Descriptor, Environment Record, Abstract Closure, Data Block, Private Names. It also has internal slots and methods (`[[Prototype]]`, `[[Get]]`, `[[Call]]`), essential internal methods every object has, ordinary and exotic objects, and well-known intrinsics (`%Array.prototype%`). Values are written in a notation of its own: language values in bold, `𝔽` for Number, `ℤ` for BigInt.

## Citation

- **C++**: cite the bracketed stable name (`[basic.def.odr]`, `[optional.observe]`) and paragraph. Stable names exist to survive renumbering, and library clause numbers have moved in every recent edition.
- **ECMAScript**: cite the clause number and the abstract operation. Clause numbers 1–29 have been stable since ES2015.
- **C#**: cite the edition and the section. Chapters have been inserted (Patterns as chapter 11 in the 7th edition; Extended indexing and slicing as chapter 18 in the draft), so "§15.7" means different things in different editions.

## Related pages

- [Specification comparison (raw)](../sources/spec-comparison.md) — the full tables.
- [ECMAScript specification](../sources/ecmascript-spec.md) · [C++ standard](../sources/cpp-standard.md) · [C# specification](../sources/csharp-spec.md)
- [Standardisation processes](standardization-processes.md) · [Specification bodies](../entities/specification-bodies.md)

## Sources

- [raw/javascript.md §4](../../raw/javascript.md) — grammar notation, algorithm conventions, internal slots, host vocabulary.
- [raw/cpp.md §4](../../raw/cpp.md) — normative wording, syntax notation, stable names, library elements.
- [raw/csharp.md §4](../../raw/csharp.md) — normative vs informative, ANTLR grammar, "shall"/"should"/"may", diagnostics.
- [raw/comparison.md §5, §10](../../raw/comparison.md) — the side-by-side tables.

## Unverified

- The normative status of Annex A in the C# draft is not recorded in the raw C# document.
- C#'s "should" and "may" have no formal definition in its Conformance chapter.
