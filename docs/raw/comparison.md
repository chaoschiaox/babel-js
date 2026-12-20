# JavaScript, C++ and C# specifications — a cross-language comparison

*Research snapshot: 20 December 2026. This document compares the three language specifications documented in [javascript.md](javascript.md), [cpp.md](cpp.md) and [csharp.md](csharp.md). Every fact below is taken from those three documents, each of which cites the source it was read from; points that rest on general knowledge rather than on those documents are marked **[unverified]** and collected at the end.*

---

## 1. What is being compared

| | JavaScript | C++ | C# |
|---|---|---|---|
| Formal name | **ECMA-262**, ECMAScript Language Specification | **ISO/IEC 14882**, Programming languages — C++ | **ECMA-334**, C# Language Specification |
| What it defines | The ECMAScript language, its standard built-in objects, its execution model and its memory model | The C++ core language and the C++ standard library | The C# language, plus a minimal standard library it depends on |
| Detailed guide | [javascript.md](javascript.md) | [cpp.md](cpp.md) | [csharp.md](csharp.md) |

"JavaScript" is the everyday name; the specification is for ECMAScript, and JavaScript is one implementation of it (see javascript.md §1.2).

---

## 2. At a glance

| | JavaScript (ECMA-262) | C++ (ISO/IEC 14882) | C# (ECMA-334) |
|---|---|---|---|
| **Latest published edition** | 17th edition, **June 2026** — ECMAScript 2026 | 7th edition, **October 2024** — ISO/IEC 14882:2024, "C++23" | 7th edition, **December 2023** — corresponds to **C# 7** |
| **Latest shipped language version** | ECMAScript 2026 (same as the published edition) | C++23 (same); **C++26 is not published** | **C# 15**, November 2026, with .NET 11 |
| **Working draft** | Living draft at tc39.es/ecma262: "ECMAScript® 2027 Language Specification", dated 17 December 2026, 18th edition | N5070, 15 December 2026 (C++26 line) | learn.microsoft.com draft: "early alpha draft of C# 14", 24 chapters |
| **Gap between standard and shipped language** | None — the published edition is the language | None in practice — implementations track the draft; the published edition lags by one cycle | **Eight versions** — the standard is C# 7, the draft is C# 14, the language is C# 15 |
| **Body** | Ecma International **TC39** | **ISO/IEC JTC 1/SC 22/WG 21** (WG21) | Ecma **TC49-TG2**, with Microsoft as the implementing partner |
| **Release cadence** | Annual (June) | Roughly three years | Annual for the language (November, with .NET); irregular for the standard |
| **Free access to the normative text** | Yes — the HTML is the normative copy; PDF also free | No — the ISO standard is paid; committee drafts are free | Yes — the ECMA-334 PDF is free; the draft is free on Microsoft Learn |
| **Licence of the text** | Permissive: copy, modify and redistribute with notice; software parts under BSD | ISO/IEC copyright | Ecma text copyright policy (copying for annotation, explanation, translation, implementation; no modification); the draft repo is CC-BY-4.0 |
| **Size of the document** | 29 clauses + Annexes A–F | 33 clauses + Annexes A–G (current draft) | 24 chapters + Annexes A–E (draft); 23 chapters in the 7th edition |
| **Conformance test suite** | **Test262**, the official suite (also covers ECMA-402, ECMA-404, ECMA-414) | None recorded in cpp.md **[unverified]** | None recorded in csharp.md **[unverified]** |

### 2.1 Currency, in one paragraph each

- **ECMAScript.** The published 17th edition (June 2026) is current, and the living draft is the 2027 edition in progress. The spec is effectively the reference: a feature cannot reach stage 4 without two compatible implementations passing its Test262 tests.
- **C++.** C++23 (ISO/IEC 14882:2024) is the current standard. C++26 was declared technically complete in March 2026, **failed its first ISO DIS ballot on 23 October 2026** (over contracts), and was re-completed on 21 November 2026 by a vote of 111–9–8. A second DIS ballot and publication were still pending on 20 December 2026. Any C++26 feature list is provisional until then.
- **C#.** The language ships every November with a .NET release; C# 15 shipped in November 2026. The formal standard has not kept up: Ecma's latest published edition is the 7th (C# 7, December 2023), and the public draft is a C# 14 alpha. Features from C# 8 through C# 15 exist as Microsoft "feature specifications" and `dotnet/csharplang` proposals, not as standard text.

---

## 3. Who writes it, and how it evolves

| | JavaScript | C++ | C# |
|---|---|---|---|
| **Where proposals live** | `tc39/proposals` GitHub repository; each proposal has a champion | P-numbered papers on open-std.org (`P2900R14`), revised as R0, R1, … | `dotnet/csharplang` proposals, champion required |
| **Decision body** | TC39 plenary, meeting every two months | WG21 plenary, about three meetings a year; subgroups EWG/LEWG (design) and CWG/LWG (wording) | Language Design Meetings (LDM); notes in `csharplang/meetings/` |
| **Maturity ladder** | Stages 0, 1, 2, 2.7, 3, 4 | Study group → design group → wording group → plenary → working draft → ISO ballot | Discussion → proposal → LDM approval → milestone → Roslyn implementation → release |
| **Gate before standardisation** | Stage 4: two independent implementations passing Test262, field experience, spec text merged, editor sign-off | Plenary adoption into the working draft; then national-body ballots | Implemented in Roslyn and shipped; later folded into the standard text |
| **Formal approval** | Ecma General Assembly (the process document says July; published editions are dated June) | ISO national-body ballots: CD, **DIS**, FDIS | Ecma General Assembly |
| **Reference implementation** | None named; the spec is ahead of implementations | None; GCC, Clang and MSVC all track the draft | **Roslyn** in practice; the spec is implementation-neutral and names no reference implementation |

**The key structural difference.** ECMAScript and C++ are *committee-driven with a written gate*: the spec text and a test suite (ECMAScript) or a ballot (C++) decide. C# is *implementation-driven*: Roslyn ships the feature first, a feature specification documents it, and the standard catches up years later. That is why the C# standard is eight versions behind while the ECMAScript standard is current.

**Conformance evidence.** Test262 gives ECMAScript an objective, public measure that converters and engines quote (see the `converters/` documents). Neither cpp.md nor csharp.md records an equivalent official suite for C++ or C#. **[unverified]**

---

## 4. Document structure

All three are single documents with a front matter section, numbered clauses, annexes and back matter. The differences are in what the annexes are for and how stable the numbering is.

### 4.1 Layout

| Part | JavaScript (ECMA-262) | C++ (current draft) | C# (Learn draft) |
|---|---|---|---|
| Front matter | Introduction (unnumbered) | Foreword, Introduction | Foreword, Introduction |
| Scope, references, definitions | Clauses 1–4 | Clauses 1–4 | Chapters 1–5 |
| Notation and reading rules | Clause 5 (Notational Conventions) | 4.3 Syntax notation; 16.3 Method of description | §4 General description; §6.2 Grammars |
| Values, types, operations | Clauses 6–8 | 6.9 Types; 7 Expressions; 6.10 Program execution | Chapters 8–10 (Types, Variables, Conversions) |
| Execution model | Clauses 9–10 (realms, execution contexts, jobs, agents; ordinary and exotic objects) | 6.10 Program execution (abstract machine) | §7 Basic concepts (startup, scopes, memory management, execution order) |
| Language proper | Clauses 11–17 (source text, lexical grammar, expressions, statements, functions and classes, scripts and modules, errors) | Clauses 5–15 (lexical conventions, basics, expressions, statements, declarations, modules, classes, overloading, templates, exceptions, preprocessor) | Chapters 6–24 (lexical structure, basic concepts, types, variables, conversions, patterns, expressions, statements, namespaces, classes, structs, arrays, indexing, interfaces, enums, delegates, exceptions, attributes, unsafe code) |
| Library | Clauses 18–28 (built-in objects) and 29 (memory model) | Clauses 16–33 | Annex C (minimal standard library) |
| Annexes | A Grammar summary (informative); **B Web-browser features (normative)**; C Strict mode; D Host layering points; E Corrections; F Incompatibilities (C–F informative) | A Grammar summary (informative); B Implementation quantities (informative in the current draft, normative before); C Compatibility; **D Compatibility features (normative)**; E UAX #31; F Core undefined behaviour; G Ill-formed, no diagnostic required (new) | A Grammar; B Portability issues; C Standard library; D Documentation comments; E Bibliography |
| Back matter | Bibliography, Colophon, Copyright & Software License | Bibliography and six indexes (including an index of implementation-defined behaviour) | — (Annex E is the bibliography) |

### 4.2 Numbering stability and how to cite

| | JavaScript | C++ | C# |
|---|---|---|---|
| **Are clause numbers stable across editions?** | Yes — clauses 1–29 have kept their numbers from ES2015 to the 17th edition | Core clauses 1–15 are stable; **library clauses have been renumbered** in every recent edition (clause 22 was Containers in C++20 and General utilities in C++23 and the current draft; Containers moved 22 → 24 → 23) | No — chapters have been inserted (Patterns in the 7th edition, Extended indexing and slicing in the draft), so "§15.7" means different things in different editions |
| **Stable cross-reference mechanism** | Clause numbers plus named abstract operations (`ToBoolean`, `OrdinaryGet`) | **Stable names** in brackets — `[basic.def.odr]`, `[optional.observe]` — designed to survive renumbering; the recommended citation form is `[stable.name]/paragraph` | None; cite the edition together with the section number |
| **Reader's rule** | Cite clause and abstract operation | Cite the stable name, never the bare clause number | Cite the edition and the section |

---

## 5. How the spec is written

### 5.1 Normative language

| Concept | JavaScript | C++ | C# |
|---|---|---|---|
| Requirement | "must provide and support" (clause 2) | "shall" | "shall" / "shall not" |
| Permission | "may" | "may" | "may" |
| Optional parts | **Normative Optional** clauses (boxed); **Legacy** clauses; if any part of a Normative Optional clause is implemented, all of it must be | **Conditionally-supported** constructs, which the implementation must document | **Conditionally normative** text (unsafe code is the largest area); an implementation that does not support it must diagnose its use |
| Behaviour left to the implementation | **implementation-defined** (no recommendation), **implementation-approximated** (recommended ideal), **host-defined** (deferred to a host, listed in Annex D) | **implementation-defined** (must be documented; indexed at the back), **unspecified** (need not be documented) | *implementation-defined*, *implementation-specific*, *unspecified*, *undefined* behaviour (chapter 3 and Annex B) |
| Undefined behaviour | Not a concept in ECMA-262 — errors are either early errors or thrown exceptions | A central concept: "behavior for which this document imposes no requirements"; catalogued in Annex F of the current draft | The term exists (Annex B, Portability issues) but the language is designed so that safe code has no undefined behaviour |
| Program validity | **Early errors** (detected before evaluation) and **Forbidden Extensions** (clause 17.1) | **Ill-formed** programs; diagnosable rules require at least one diagnostic; "no diagnostic is required" (IFNDR) rules are catalogued in Annex G | **Compile-time errors** and **warnings**; a conforming implementation must produce at least one diagnostic, with wording and codes left to it |
| Freedom of implementation | An implementation may add facilities but must not implement forbidden extensions | The **"as if" rule**: only the observable behaviour of the abstract machine must be preserved; extensions are allowed if they do not change well-formed programs | Diagnostics required, but the spec does not prescribe how programs are translated, invoked, or given I/O |

### 5.2 Grammar notation

All three separate a **lexical grammar** (characters → tokens) from a **syntactic grammar** (tokens → programs), and all three collect the grammar in an annex that is a convenience rather than the definition.

| | JavaScript | C++ | C# |
|---|---|---|---|
| Notation | Context-free grammars with a goal symbol; four families distinguished by punctuation: `::` lexical and RegExp, `:` syntactic, `:::` numeric string | EBNF style: italic sans-serif nonterminals, constant-width terminals, `opt` subscript, `one of` | ANTLR-style EBNF: uppercase lexical rules, lowercase parser rules |
| Features | Grammatical parameters (`[+Return]`, `[?Yield]`), `[no LineTerminator here]`, lookahead restrictions, `but not`, early-error "cover" grammars | Naming conventions (`X-name`, `X-id`, `X-seq`, `X-list`); ambiguity resolved by separate rules (8.11) | Literal strings are implicit tokens; explicit disambiguation rule for `identifier type_argument_list?` (§6.2.5) |
| Grammar summary annex | Annex A (informative) | Annex A (informative; deliberately accepts a superset of valid C++) | Annex A (consolidated grammar); status not recorded in csharp.md **[unverified]** |
| Ambiguity | Automatic semicolon insertion (12.10) | `if`/`for`/`while` statement ambiguity, `>` splitting in templates | The `F(G<A, B>(7))` problem |
| Authoring format | Ecmarkup, Grammarkdown, Ecmarkdown | LaTeX in the `cplusplus/draft` repository | Markdown in `dotnet/csharpstandard`, converted to Word for Ecma/ISO |

### 5.3 Semantics style

This is the sharpest difference in how the three documents read.

- **ECMAScript is algorithmic.** Behaviour is defined by numbered steps ("It performs the following steps when called"), organised as named **abstract operations** (`ToBoolean`, `OrdinaryGet`) and **syntax-directed operations** labelled **RS:** (runtime semantics) or **SS:** (static semantics). Control flow is explicit: **Completion Records** carry `[[Type]]`, `[[Value]]` and `[[Target]]`; `?` propagates an abrupt completion and `!` asserts a normal one. The reader can, in principle, execute the spec.
- **C++ is definitional prose.** Requirements are "shall" statements addressed to programs and implementations, backed by a vocabulary of defined terms (well-formed, ill-formed, undefined behaviour, …) and the "as if" rule. The core language is prose; the library adds a fixed element vocabulary per function: *Constraints*, *Mandates*, *Constant When*, *Preconditions*, *Hardened preconditions*, *Effects*, *Synchronization*, *Postconditions*, *Result*, *Returns*, *Throws*, *Complexity*, *Remarks*, *Error conditions*. "Equivalent to" introduces normative code.
- **C# is rule-and-example prose.** The pattern is: definition paragraph → normative rule → an *Example* block illustrating the edge cases → cross-references. Compile-time rules are stated as "A compile-time error occurs if…". Informative regions are fenced explicitly ("This clause/text is informative" … "End of informative text").

### 5.4 Specification-only concepts

| | JavaScript | C++ | C# |
|---|---|---|---|
| Specification types | Yes — Enum, List, Record, Set, Relation, Completion Record, Reference Record, Property Descriptor, Environment Record, Abstract Closure, Data Block, Private Names, … (6.2); "specification values" need not exist in an implementation | Not a named category; the abstract machine and defined terms play the role | Not a named category |
| Internal slots and methods | `[[Prototype]]`, `[[Get]]`, `[[Call]]`, … (6.1.7.2); essential internal methods that every object has; ordinary vs exotic objects | — | — |
| Well-known intrinsics | `%Array.prototype%`, `%Object%`, … (6.1.7.4) | — | — |
| Value notation | Language values in bold (**null**, **true**); `𝔽` for Number, `ℤ` for BigInt | — | — |

---

## 6. Type systems and execution models, as the specs describe them

| | JavaScript | C++ | C# |
|---|---|---|---|
| **Typing** | Dynamic: seven language types — Undefined, Null, Boolean, String, Symbol, Numeric (Number and BigInt), Object | Static, with templates and concepts; value categories (lvalue, xvalue, prvalue) and standard conversions | Static, nominal: reference types (class, interface, array, delegate, `dynamic`, constrained type parameters) and value types (struct, enum); nullable value types, boxing/unboxing |
| **Where types are defined** | Clause 6 (language types) and 6.2 (specification types) | 6.9 Types; 7.3 Standard conversions; 7.4 Usual arithmetic conversions | Chapter 8 Types; chapter 10 Conversions |
| **Objects** | Prototype-based: ordinary and exotic objects, Proxy, property descriptors, well-known symbols | Classes (chapter 11), unions, inheritance, access control | Classes (chapter 15), structs (16), interfaces (19), records |
| **Functions** | Function objects with `[[Call]]`/`[[Construct]]`; arrow functions, generators, async generators, async functions, classes (clause 15) | Functions, overload resolution, operator overloading (12), templates (13), lambdas, coroutines (17.13) | Methods, delegates (21), anonymous functions, expression trees, iterators, async functions (15) |
| **Errors** | `throw` / `try` / `catch` / `finally` with arbitrary thrown values; early errors for static violations | Exceptions with stack unwinding and exception specifications (14) | Exceptions (22); `System.Exception` is a library type the language depends on |
| **Generics / metaprogramming** | None in the language (TypeScript is a separate, non-Ecma project) | Templates, concepts, `constexpr` evaluation, reflection library `<meta>` in C++26 | Generics with type parameters and constraints (8.4–8.5, 15.2.5); no prescribed runtime representation |
| **Concurrency** | Agents and agent clusters; jobs and host job queues (9.5–9.7) | Threads, atomics, mutexes, condition variables (32); execution control library (33) | Not in the language spec: §9.6 says reads and writes of certain types "shall be atomic" and that there is no guarantee of atomic read-modify-write |
| **Memory model** | Clause 29: a formal memory model for `SharedArrayBuffer` and `Atomics` — agent events, candidate executions, races, data-race freedom | An abstract machine with observable behaviour; atomic operations are specified in 32.5. cpp.md does not walk through the memory-model text **[unverified]** | **None in the C# spec** — threading and memory-model guarantees come from the platform (.NET runtime; for CLI implementations, ECMA-335) |
| **Memory management** | Garbage collection implied; `WeakRef` and `FinalizationRegistry` (clause 26) | Deterministic: objects with lifetime, RAII, smart pointers (20.4), allocators | Automatic memory management (§7); `IDisposable`/`using`; unsafe code and pointers (24) |

**Why this matters for converters.** A JavaScript-to-C#/C++ converter cannot map the ECMAScript object model onto C# or C++ types directly: it must carry a runtime that implements prototypes, property descriptors, internal slots, proxies, the completion-record-based control flow, the job queue and the memory model. The converter documents in [`converters/`](converters/) describe, for each target, how existing projects do this.

---

## 7. The library, and where each language's specification ends

All three documents specify a library in the same document as the language, but the boundary is drawn very differently.

| | JavaScript | C++ | C# |
|---|---|---|---|
| **Library in the spec** | Clauses 18–28: the global object and every standard built-in (`Object`, `Array`, `String`, `RegExp`, `Promise`, `Proxy`, typed arrays, `Atomics`, `JSON`, …), specified to the same algorithmic level as the language | Clauses 16–33 and Annex D: the complete standard library — concepts, diagnostics, memory, metaprogramming, utilities, containers, iterators, ranges, algorithms, strings, text, numerics, time, I/O, concurrency, execution | **Annex C only**: the minimal set of types the compiler needs (`System.Exception`, `System.String`, `System.Int32`, `System.Index`, `System.Range`, `System.ValueTuple`, …), partly by reference to ISO/IEC 23271 |
| **Library outside the spec** | `Intl` → **ECMA-402** (13th edition, June 2026); JSON syntax → **ECMA-404** (3rd edition, December 2026); DOM, HTML, timers, `console`, `fetch`, encodings → **WHATWG**; Node.js APIs → Node.js documentation | The C standard library is incorporated by reference (ISO/IEC 9899:2024). The **ABI is not in the standard** — Itanium C++ ABI and the Microsoft C++ ABI are separate, de facto conventions | The **.NET runtime and Base Class Library** are separate products; IL, metadata and assembly formats are ECMA-335; the spec does not define the emitted binary format |
| **Language depends on library for** | Little: the built-ins are part of the language spec | Library types used by language features (coroutines, `std::initializer_list`, `std::compare`, contract-violation handling) | A great deal: `foreach` needs enumerator patterns, `throw`/`catch` need `System.Exception`, `async` needs builders, `Span<T>` conversions, `Index`/`Range`. This is why a C# version is supported only on the matching .NET version or newer |
| **Host concept** | **Explicit**: hosts, host hooks, host-defined facilities, and Annex D "Host Layering Points" — the spec is designed to be embedded in a browser or server | **Freestanding implementations** (16.4): a conforming implementation may support a reduced library | None; the spec assumes a runtime with the Annex C library |

**Practical consequence.** "Does JavaScript have X?" is answered entirely inside ECMA-262 (or ECMA-402/404). "Does C++ have X?" is usually answered in a library clause of the same standard. "Does C# have X?" is often answered in the .NET BCL, which is not part of the C# specification at all — and, for C# 8 and later, not even in the standard's draft.

---

## 8. Conformance and implementations

| | JavaScript | C++ | C# |
|---|---|---|---|
| **Who must conform** | Implementations (engines, or anything that evaluates ECMAScript) | Implementations (compilers and standard libraries) | Implementations (compilers) |
| **What conformance means** | Provide and support all types, values, objects, properties, functions, syntax and semantics described; no forbidden extensions | Emulate the observable behaviour of the abstract machine; issue at least one diagnostic for violated diagnosable rules; document implementation-defined behaviour and unsupported conditionally-supported constructs | Diagnose violations of "shall" requirements; support the Annex C class library; a *strictly conforming program* is one that any conforming implementation accepts |
| **Objective test** | Test262 | None recorded **[unverified]** | None recorded **[unverified]** |
| **Implementations** | V8, SpiderMonkey, JavaScriptCore, QuickJS, Hermes, Boa, goja, Jint, and many more (see the `converters/` documents) | GCC, Clang, MSVC and others; cpp.md does not enumerate them | Roslyn (the .NET SDK compiler) is the practical implementation; the spec names none |

The availability of Test262 is the single biggest practical difference for anyone building or evaluating a JavaScript implementation: conformance claims can be checked against a public suite. That is why almost every document in [`converters/`](converters/) quotes a test262 figure.

---

## 9. Related specifications, side by side

| Role | JavaScript | C++ | C# |
|---|---|---|---|
| Core language | ECMA-262 | ISO/IEC 14882 | ECMA-334 |
| Companion standards | ECMA-402 (Intl), ECMA-404 (JSON), ECMA-414 (suite) | Technical Specifications (e.g. Library Fundamentals) | ECMA-335 (CLI) |
| ISO/IEC equivalents | ISO/IEC 16262 (1st–5.1 editions); later editions are Ecma-only | ISO/IEC 14882 itself | ISO/IEC 23270 (C# 1, 2, 5), ISO/IEC 20619:2023 (includes ECMA-334 7th edition by reference) |
| Runtime / binary format | Not specified — host-defined | Not specified — ABI is outside the standard | ECMA-335 Partitions II (metadata), III (CIL), V (debug format) |
| Normative references | IEEE 754-2019; The Unicode Standard; ISO/IEC 10646; ECMA-402; ECMA-404 | ISO/IEC 9899:2024 (C); POSIX; ISO/IEC 60559 (floating point); ISO 80000-2; ISO 8601-1:2019; ISO/IEC 2382; **ECMA-262 3rd edition (1999)**; Unicode 15.1 | ISO/IEC 23271:2012 (CLI, Partition IV); ISO/IEC 60559:2020; ISO 80000-2; ISO/IEC 2382; The Unicode Standard |
| Host / platform | WHATWG HTML, DOM, Console, Fetch, Encoding, Web IDL; Node.js | Operating system APIs (POSIX), C library | .NET runtime and BCL |

**A direct link between two of the three:** the C++ standard's normative references include *ECMA-262, 3rd edition, 1999* — the ECMAScript spec is a normative reference of the C++ standard (used for `std::regex`, whose grammar and semantics derive from JavaScript's regular expressions).

---

## 10. Reading the three documents — what to expect

| If you are… | JavaScript | C++ | C# |
|---|---|---|---|
| Looking up a built-in function | Find the clause (18–28), then read the numbered algorithm; abstract operations are in clause 7 | Find the library clause (16–33), read the synopsis, then *Constraints* → *Preconditions* → *Effects*/*Returns* → *Throws*/*Complexity* | Often not in the spec: check the .NET API reference; the spec only lists what the compiler itself needs (Annex C) |
| Checking a syntax rule | Lexical grammar in clause 12, syntactic grammar in clauses 13–16; early errors are SS: sections | Clause 5 (lexical) and the clause for the construct; ambiguity rules in 8.11 | §6 (lexical structure) and the chapter for the construct; Annex A collects the grammar |
| Citing a rule | Clause number + abstract operation name | Stable name `[x.y.z]` + paragraph | Edition + section number |
| Checking whether a feature is standard | `finished-proposals.md` (stage 4, with expected publication year) and the living draft | The working draft (eel.is/c++draft) and the latest N-numbered draft | `csharplang` proposals, Roslyn's Language Feature Status, Learn feature specifications |
| Checking an implementation's conformance | Run or read its Test262 results | No standard suite **[unverified]** | No standard suite **[unverified]** |

---

## 11. Summary of the main differences

1. **Currency.** ECMAScript's published spec is the current language. C++'s published spec is one cycle behind the draft, and C++26 is not yet ratified. C#'s published spec is eight versions behind the shipped language; the draft is one version behind.
2. **Who leads.** ECMAScript and C++ are committee documents with explicit gates (Test262 at stage 4; ISO ballots). C# is led by the implementation (Roslyn), with the standard following.
3. **Style.** ECMAScript specifies behaviour as executable-looking numbered algorithms with abstract operations and completion records. C++ specifies it as "shall" prose over an abstract machine, with undefined behaviour as a deliberate category. C# specifies it as rules with compile-time diagnostics and worked examples.
4. **Citation.** C++ has stable names that survive renumbering; ECMAScript's clause numbers have been stable since ES2015; C# section numbers are not stable and must be qualified by edition.
5. **Undefined behaviour.** A defining feature of C++; a marginal term in C#; absent from ECMAScript, which uses early errors and thrown exceptions instead.
6. **Memory model.** Formal and in the language spec for ECMAScript (clause 29); absent from the C# language spec (left to the platform); present in C++ but not walked through in cpp.md.
7. **Library boundary.** ECMAScript's built-ins are part of the language spec, with Intl and JSON split into sibling Ecma standards. C++'s whole standard library is in the same document. C#'s spec requires only a minimal library; the real BCL and the runtime are outside it.
8. **Embedding.** Only ECMAScript has a first-class notion of a host — host hooks, host-defined facilities and Annex D layering points — because it is defined to run inside other systems.
9. **Access.** ECMAScript's normative text is free HTML under a permissive licence; C#'s standard is a free PDF and the draft is free; the published C++ standard must be purchased, though the drafts are free.
10. **Conformance evidence.** Test262 exists only for ECMAScript, which is why implementation claims in the converter research can be compared on a common scale.

---

## 12. Unverified / could not confirm

- **Conformance test suites for C++ and C#.** Neither cpp.md nor csharp.md records an official suite comparable to Test262; the statement that none exists is general knowledge, not sourced from those documents.
- **The C++ memory model.** cpp.md lists "6.10 Program execution" and "32.5 Atomic operations" but does not walk through the memory-model text, so this comparison does not describe it.
- **Status of Annex A in the C# draft** (normative or informative) is not recorded in csharp.md.
- **ECMAScript publication month.** javascript.md notes that the TC39 process document describes General Assembly approval in July while published editions are dated June; the discrepancy is unresolved.
- **C++26 feature list.** Provisional until the second DIS ballot and publication; the C++26 headline features in cpp.md come from cppreference and Wikipedia, not from the ballot documents.
- **ECMA-334 8th edition.** csharp.md could not confirm which C# version the forthcoming 8th edition will cover or when it will be published; the draft's foreword says it "replaces ECMA-334:2026".
- **ISO catalogue pages.** iso.org returned HTTP 403 to automated fetches, so C++ edition labels and dates come from isocpp.org, open-std.org, cppreference and search snippets rather than from ISO directly.
- **The claim that ISO/IEC 14882 was split into 14882-1 (language) and 14882-2 (library).** cpp.md searched for it and found no evidence; the library remains part of the single 14882 document.
- Everything else in this comparison is drawn from the three language documents, whose own source lists and unverified items are in javascript.md, cpp.md and csharp.md.
