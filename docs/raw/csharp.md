# The C# Language Specification — Structure Overview

*Research date: 2026-12-20. All version numbers, dates, chapter lists and links below were taken from live pages fetched on that date; anything that could not be verified is marked `[unverified]` or collected in the closing section.*

**Status at a glance**

| Question | Answer (verified 2026-12-20) |
|---|---|
| Latest released C# version | **C# 15**, released November 2026 with .NET 11 and Visual Studio 2026 18.8 |
| Previous release | C# 14, released November 2025 with .NET 10 (LTS) |
| Preview in flight | No C# 16 preview ships yet. The only preview feature in the C# 15 release is the *memory safety* preview (`LangVersion` set to `preview`). The C# 16 cycle is being planned in `dotnet/csharplang` |
| Latest published ECMA-334 edition | **7th edition, December 2023** (ECMA-334:2023), mapped by Ecma to "Microsoft Visual C# Version V7" |
| ECMA-334 8th edition | Not listed on Ecma's website as of 2026-12-20. Microsoft's overview page says the committee "is currently finalizing version 8 of the standard", and the Learn draft's Foreword says "This specification replaces ECMA-334:2026." |
| Spec on learn.microsoft.com | A working draft described by Microsoft as an "early alpha draft of C# 14" (page updated 2026-12-15); chapters 1–24 plus Annexes A–E |

> **Correction to the starting assumption:** the brief expected C# 14 to be the latest release. Live sources show C# 15 was released in November 2026; C# 14 is now the previous release.

---

## 1. Overview

### 1.1 What the C# specification is

The C# language specification is the document that defines the form of C# programs and how they are interpreted. Its Scope clause says it "describes the form and establishes the interpretation of programs" written in C# — the representation of programs, the syntax and constraints, the semantic rules, and the limits a conforming implementation may impose. It explicitly does **not** describe how programs are transformed, invoked, or fed input/output, nor the capacity of any particular machine.

The C# specification is a *language* specification with a small *standard library* requirement attached. It requires a minimal set of types (Annex C), which it includes partly by reference to ISO/IEC 23271 (the CLI's library). It does not specify the .NET runtime or the .NET Base Class Library (BCL) as a whole — those are far larger, are specified separately, and are documented as .NET documentation, not as the C# spec.

### 1.2 The three artefacts and how they relate

| Artefact | Maintained by | What it is | How current it is |
|---|---|---|---|
| **ECMA-334**, *C# Language Specification* | Ecma International, Technical Committee 49, Task Group 2 (TC49-TG2); the Introduction notes the task group began as TC39 TG2 in September 2000 | The formal international standard. A free PDF is published by Ecma. The 7th edition (December 2023) is the latest edition listed on Ecma's site and is mapped to "Microsoft Visual C# Version V7". | Lags the language by many versions (C# 7 vs. C# 15). |
| **"C# language specification"** on learn.microsoft.com, sourced from **github.com/dotnet/csharpstandard** | Microsoft docs + the ECMA TC49-TG2 working repo | A working draft of the same specification text, rendered chapter by chapter on Microsoft Learn. Microsoft's specification overview calls the published text "an early alpha draft of C# 14 based on the committee's initial work" and says the early drafts "haven't been reviewed or adopted by the committee yet". | Tracks the standard committee's current draft; page timestamps show 2026-12-15. Still behind the released language (it is a C# 14 draft while C# 15 shipped in November 2026). |
| **`dotnet/csharplang`** and **`dotnet/roslyn`** design artefacts | The C# Language Design Team (Microsoft) and the Roslyn compiler team | `csharplang` holds proposals, LDM (Language Design Meeting) notes, and the Language Version History; `roslyn` holds the compiler's **Language Feature Status** document. | Always the most current record: shows features in the working set, merged features, and which C# milestone each feature shipped in. |

The relationship is a pipeline:

1. An idea becomes a **proposal** in `csharplang` (the proposal doubles as the **feature specification**).
2. Language Design Meetings decide on it; the decision is recorded in `meetings/` notes.
3. It is implemented in **Roslyn** and ships in a C# release; Roslyn's *Language Feature Status* records the milestone.
4. The feature specification is published on learn.microsoft.com under "Feature specifications" for features "not yet incorporated into the standard".
5. Eventually the ECMA committee folds it into the standard text (`csharpstandard`) and the feature specification is "replaced" by the standard (the feature-spec page says the standard replaces feature specs as the committee works on newer versions).

Microsoft states plainly that "the committee works to update the C# language specification, but it fell behind the current implementation" (Standard specification page). That is why, for anything newer than the draft, the csharplang proposal and the Learn feature specification are the authoritative description.

### 1.3 Language versus runtime/BCL

- **In the spec:** the language (syntax, types, conversions, statements, classes, etc.) plus Annex C's minimal **standard library** — the types the compiler needs to exist (for example `System.Exception`, `System.String`, `System.Int32`, `System.Index`, `System.Range`, `System.ValueTuple`).
- **Not in the spec:** the .NET runtime and the full .NET BCL. Those are separate products with their own specifications and release cycles. Annex C notes that adopting a subset of the CLI library API "does not create a dependency on the CLI itself"; a conforming C# implementation need not target the CLI.
- Microsoft's documentation adds an important practical rule: because language features compile into calls to library types, "C# versions are supported only for the corresponding .NET version and newer" (relationships-between-language-and-library page). That is also why the compiler picks a default `LangVersion` from the target framework.

### 1.4 Licensing

- **ECMA-334 (Ecma site):** free to download. Under Ecma's text copyright policy, the default copyright notice permits copying/distribution for annotation, explanation, accessibility, translation and implementation in conforming products, with the notice included; the text "may not be modified in any way" except for translation or format changes. An alternative notice (with GA approval) allows modification for any purpose without fee.
- **`dotnet/csharpstandard`:** the repository lists **CC-BY-4.0** for the specification text and **MIT** for the tool code. The README says the text is under the Creative Commons licence and the tools under MIT.
- **`dotnet/docs`** (the repo behind learn.microsoft.com): GitHub lists **CC-BY-4.0** and **MIT**.
- **`dotnet/roslyn`:** **MIT**, part of the .NET Foundation.

---

## 2. Where to find it

All URLs below resolved when fetched on 2026-12-20.

| Resource | URL | Notes |
|---|---|---|
| ECMA-334 standards page | https://ecma-international.org/publications-and-standards/standards/ecma-334/ | Current edition, edition archive, C#-version mapping table, PDF link. |
| ECMA-334 7th edition PDF (Dec 2023) | https://ecma-international.org/wp-content/uploads/ECMA-334_7th_edition_december_2023.pdf | 7.3 MB PDF; only PDF format is offered. |
| Ecma TC49-TG2 task group page | https://ecma-international.org/task-groups/tc49-tg2/ | Committee contacts and the same version-mapping table. |
| Ecma text copyright policy | https://ecma-international.org/policies/by-ipr/ecma-text-copyright-policy/ | Licence terms for Ecma standards. |
| ECMA-335 (CLI) standards page | https://ecma-international.org/publications-and-standards/standards/ecma-335/ | 6th edition (June 2012), Partitions I–VI. |
| csharpstandard repository | https://github.com/dotnet/csharpstandard | Working repo of ECMA TC49-TG2. Default branch is `draft-v8`; branches up to `draft-v14` and `alpha-v14` exist. |
| Draft spec on learn.microsoft.com — table of contents | https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/readme | Full clause-by-clause table of contents for chapters 1–24 and Annexes A–E. |
| Draft spec landing page | https://learn.microsoft.com/en-us/dotnet/csharp/specification/ | "Specifications" hub: specification process, detailed ECMA specification contents, latest feature specifications. |
| Specification process | https://learn.microsoft.com/en-us/dotnet/csharp/specification/overview | Explains the ECMA committee, the draft, and the lag behind implementation. |
| Feature specifications overview | https://learn.microsoft.com/en-us/dotnet/csharp/specification/feature-spec-overview | Explains the Microsoft feature specs used for features not yet in the standard. |
| Feature spec example (C# 15 unions) | https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/proposals/csharp-15.0/unions | Published at `/language-reference/proposals/csharp-15.0/…`. |
| csharplang repository | https://github.com/dotnet/csharplang | `proposals/` (folders `csharp-6.0` … `csharp-15.0`), `meetings/`, `Design-Process.md`, `Language-Version-History.md`. |
| C# language version history (csharplang) | https://github.com/dotnet/csharplang/blob/main/Language-Version-History.md | Version → .NET/Visual Studio mapping. |
| Roslyn language feature status | https://github.com/dotnet/roslyn/blob/main/docs/Language%20Feature%20Status.md | Working Set and per-version feature tables. |
| C# version history (Learn) | https://learn.microsoft.com/en-us/dotnet/csharp/whats-new/csharp-version-history | Every version with release date and headline features. |
| C# language versioning | https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-versioning | Default C# version per target framework; supported-version rules. |
| Configure language version | https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/configure-language-version | `LangVersion` values (`preview`, `latest`, `latestMajor`, `15.0` … `1`). |
| .NET releases and support | https://learn.microsoft.com/en-us/dotnet/core/releases-and-support | Release types, support periods, .NET 11 STS and .NET 10 LTS. |
| .NET support policy | https://dotnet.microsoft.com/en-us/platform/support/policy/dotnet-core | Annual November cadence; even = LTS, odd = STS; release dates. |
| Relationships between language and library | https://learn.microsoft.com/en-us/dotnet/csharp/whats-new/relationships-between-language-and-library | Why language versions depend on .NET versions. |

**Notes on access:** the ECMA-334 7th edition PDF is binary and was not text-extracted during this research; its chapter list below is taken from the `standard-v7` branch of `csharpstandard`, which the repo README describes as the "ECMA C# 7 standard text, in Markdown format". The Learn draft TOC is the authoritative list for the section 3 walkthrough.

---

## 3. Document structure

### 3.1 Which edition this walkthrough uses

The walkthrough in §3.2 uses the **learn.microsoft.com draft table of contents** (fetched 2026-12-20; page updated 2026-12-15), described in the spec overview as an "early alpha draft of C# 14". It has **24 chapters and Annexes A–E**, preceded by Foreword and Introduction.

Chapter numbering differs across editions because new chapters have been inserted over time. The table in §3.4 shows the shifts. In short:

- ECMA 5th edition (C# 5): 23 chapters (includes §4 *Acronyms and abbreviations*).
- ECMA 6th edition (C# 6): 22 chapters (the acronyms chapter was dropped).
- ECMA 7th edition (C# 7): 23 chapters (added §11 *Patterns and pattern matching*, shifting everything after it by one).
- Learn draft (C# 14 alpha): 24 chapters (added §18 *Extended indexing and slicing*, shifting Interfaces through Unsafe code by one).

### 3.2 Chapter-by-chapter walkthrough (learn.microsoft.com draft, C# 14 alpha)

Descriptions are derived from each chapter's own subheadings as listed in the fetched table of contents and, where noted, from the chapter text.

| # | Title | What it covers |
|---|---|---|
| — | **Foreword** | Notes that the text replaces ECMA-334:2026 and lists features added since the previous edition (record structs, file-scoped namespaces, global using directives, interpolated string handlers, `CallerArgumentExpression`, improved definite assignment, lambda improvements, etc. — all C# 10-era features). |
| — | **Introduction** | Provenance of C# (Hewlett-Packard, Intel, Microsoft submission; Anders Hejlsberg, Scott Wiltamuth, Peter Golde; July 2000), the formation of TC39 TG2/TC49 TG2, and the language's design goals. The page description notes this chapter was removed from the official specification in version 5. |
| 1 | **Scope** | What the specification describes (program representation, syntax and constraints, semantic rules, limits of conforming implementations) and what it does not (transformation, invocation, I/O, machine capacity). |
| 2 | **Normative references** | The documents referenced normatively: ISO/IEC 23271:2012 (CLI, Partition IV), ISO 80000-2, ISO/IEC 2382, ISO/IEC 60559:2020 (floating point), and the Unicode Standard. |
| 3 | **Terms and definitions** | Definitions used throughout: *application*, *application domain*, *argument*, *assembly*, *behavior* (implementation-defined, implementation-specific, undefined, unspecified), *class library*, *compilation unit*, *diagnostic message*, *compile-time error*, *exception*, *implementation*, *module*, *namespace*, *parameter*, *program*, *unsafe code*, *compile-time warning*. |
| 4 | **General description** | Informative overview of how the document is organised (front matter; syntax, constraints and semantics; annexes) and how informative text is marked (informative-clause delimiters, *Example*/*end example*, *Note*/*end note*). |
| 5 | **Conformance** | Normative vs. informative text; required and conditionally normative text; *strictly conforming program*; *conforming implementation* and *conforming program*; diagnostic requirements; the requirement to support the Annex C class library. |
| 6 | **Lexical structure** | Programs and compilation units; grammars (general, grammar notation, lexical grammar, syntactic grammar, grammar ambiguities); lexical analysis (line terminators, comments, white space); tokens (Unicode escapes, identifiers, keywords, literals, operators and punctuators); pre-processing directives. |
| 7 | **Basic concepts** | Application startup and termination; declarations; members; member access; signatures and overloading; scopes; namespace and type names; automatic memory management; execution order. |
| 8 | **Types** | Reference types; value types (including nullable value types, boxing and unboxing); constructed types; type parameters; expression tree types; the `dynamic` type; unmanaged types; reference types and nullability (nullable reference types, nullable context). |
| 9 | **Variables** | Variable categories; default values; definite assignment; variable references; atomicity of variable references (no guarantee of atomic read-modify-write); reference variables and returns. |
| 10 | **Conversions** | Implicit conversions; explicit conversions; standard conversions; user-defined conversions; conversions involving nullable types; anonymous function conversions; method group conversions. |
| 11 | **Patterns and pattern matching** | General; pattern forms: declaration, constant, `var`, positional, property, discard, type, relational, logical, list and slice patterns. |
| 12 | **Expressions** | Expression classifications; static and dynamic binding; operators (precedence, overload resolution, numeric promotions, lifted operators); member lookup; function members (argument lists, type inference, overload resolution); deconstruction; primary expressions; unary operators; `with` expressions; range operator; switch expressions; arithmetic, shift, relational/type-testing, logical, conditional-logical and null-coalescing operators; throw expressions; declaration expressions; conditional operator; anonymous function expressions; query expressions; assignment operators; constant and boolean expressions. |
| 13 | **Statements** | End points and reachability; blocks; empty, labeled, declaration and expression statements; selection and iteration statements; jump statements; `try`; `checked`/`unchecked`; `lock`; `using`; `yield`. |
| 14 | **Namespaces** | Compilation units; namespace declarations; extern alias directives; global using directives; using directives; namespace member declarations; type declarations; qualified alias member. |
| 15 | **Classes** | Class declarations and members; constants, fields, methods, properties, events, indexers, operators; instance and static constructors; finalizers; extension members; async functions; synchronous and asynchronous iterators; record classes; declaring a collection type; record class vs. non-record class differences. |
| 16 | **Structs** | Struct declarations and members; primary constructors; record structs; inline arrays; record struct vs. struct differences; class vs. struct differences. |
| 17 | **Arrays** | Array types; creation; element access; array members; array covariance; array initializers. |
| 18 | **Extended indexing and slicing** | The `Index` and `Range` types, and pattern-based implicit support for them (the C# 8 ranges/indexing feature). |
| 19 | **Interfaces** | Interface declarations; interface body; interface members; qualified interface member names; interface implementations. |
| 20 | **Enums** | Enum declarations; modifiers; members; the `System.Enum` type; enum values and operations. |
| 21 | **Delegates** | Delegate declarations; members; compatibility; instantiation; invocation. |
| 22 | **Exceptions** | Causes of exceptions; the `System.Exception` class; how exceptions are handled; common exception classes. |
| 23 | **Attributes** | Attribute classes; attribute specification; attribute instances; reserved attributes (e.g. `AttributeUsage`, `Conditional`, `Obsolete`, `AsyncMethodBuilder`, caller-info attributes); attributes for interoperation. |
| 24 | **Unsafe code** | Unsafe contexts; pointer types; fixed and moveable variables; pointer conversions; pointers in expressions; the `fixed` statement; fixed-size buffers; stack allocation. The chapter is marked conditionally normative: an implementation that does not support unsafe code must diagnose any use of it. |

**Annexes**

| Annex | Title | What it covers |
|---|---|---|
| A | **Grammar** | General; lexical grammar; syntactic grammar; grammar extensions for unsafe code — a consolidated listing of the productions that also appear inline in the chapters. |
| B | **Portability issues** | Undefined behavior, implementation-defined behavior, implementation-specific behavior, unspecified behavior, other issues. |
| C | **Standard library** | General; standard library types defined in ISO/IEC 23271; types not defined in ISO/IEC 23271; format specifications (from `System.IFormattable`); library type abbreviations. |
| D | **Documentation comments** | Introduction; recommended XML tags (`<c>`, `<code>`, `<example>`, `<exception>`, `<include>`, `<list>`, `<para>`, `<param>`, `<paramref>`, `<permission>`, `<remarks>`, `<returns>`, `<see>`, `<seealso>`, `<summary>`, `<typeparam>`, `<typeparamref>`, `<value>`); processing the documentation file; a worked example. |
| E | **Bibliography** | Reference list. |

### 3.3 What is missing from the draft

Because the draft is a C# 14 alpha and the shipped language is C# 15, the newest features are not in the chapter list above. They are documented as **feature specifications** instead, for example `…/language-reference/proposals/csharp-15.0/unions`. The chapters do already contain earlier post-ECMA features (for example §10.2.24 implicit span conversions, §12.8.26 collection expressions, §15.14 extension members), and the TOC reflects C# 8–14 additions such as §18 *Extended indexing and slicing* and §15.15–15.17 on async functions, iterators and records.

### 3.4 Chapter numbering across editions

Derived from the fetched tables of contents: `standard-v5` README (5th edition, C# 5), `standard-v6` README (6th edition, C# 6), `standard-v7` README (7th edition, C# 7), and the Learn draft TOC. `—` means the chapter does not exist in that edition.

| Topic | ECMA 5th (C# 5) | ECMA 6th (C# 6) | ECMA 7th (C# 7) | Learn draft (C# 14 alpha) |
|---|---|---|---|---|
| Scope | 1 | 1 | 1 | 1 |
| Normative references | 2 | 2 | 2 | 2 |
| Terms and definitions | 3 | 3 | 3 | 3 |
| Acronyms and abbreviations | 4 | — | — | — |
| General description | 5 | 4 | 4 | 4 |
| Conformance | 6 | 5 | 5 | 5 |
| Lexical structure | 7 | 6 | 6 | 6 |
| Basic concepts | 8 | 7 | 7 | 7 |
| Types | 9 | 8 | 8 | 8 |
| Variables | 10 | 9 | 9 | 9 |
| Conversions | 11 | 10 | 10 | 10 |
| Patterns and pattern matching | — | — | 11 | 11 |
| Expressions | 12 | 11 | 12 | 12 |
| Statements | 13 | 12 | 13 | 13 |
| Namespaces | 14 | 13 | 14 | 14 |
| Classes | 15 | 14 | 15 | 15 |
| Structs | 16 | 15 | 16 | 16 |
| Arrays | 17 | 16 | 17 | 17 |
| Extended indexing and slicing | — | — | — | 18 |
| Interfaces | 18 | 17 | 18 | 19 |
| Enums | 19 | 18 | 19 | 20 |
| Delegates | 20 | 19 | 20 | 21 |
| Exceptions | 21 | 20 | 21 | 22 |
| Attributes | 22 | 21 | 22 | 23 |
| Unsafe code | 23 | 22 | 23 | 24 |
| Annexes | A–E | A–E | A–E | A–E |

Practical consequence: a section reference such as "§15.7" means *Properties* in the 7th edition and the draft but *Struct members* in the 6th edition. Always check which edition a citation refers to.

---

## 4. How the spec is written

### 4.1 Normative versus informative text

The Conformance chapter (§5) says the text that specifies requirements is *normative*; all other text is *informative*. "Unless stated otherwise, all text is normative." Normative text splits into *required* and *conditionally normative*: a conditionally normative feature is optional, but if an implementation provides it, its syntax and semantics must match exactly. Unsafe code is the largest conditionally normative area.

The General description chapter (§4) explains the markup conventions:

- Informative regions are fenced by "This clause/text is informative" and "End of informative text".
- Examples are bracketed by *Example*: … *end example*.
- Advice is bracketed by *Note*: … *end note*.

The Introduction and General description themselves are informative; Annex C's overview text is marked informative while the type requirements are normative.

### 4.2 Grammar notation

§6.2.1 states that C# syntax is given in **two grammars**: a *lexical grammar* (Unicode characters → line terminators, white space, comments, tokens, pre-processing directives) and a *syntactic grammar* (tokens → programs).

§6.2.2 says the grammars are "presented in the ANTLR grammar tool's Extended Backus-Naur form". Key points for readers:

- Lexical rules start with an **uppercase** letter; parser (syntactic) rules start with a **lowercase** letter, following ANTLR's convention.
- Literal strings in the grammar (keywords, operators) act as implicit lexical tokens, so many tokens have no separate name.
- It is deliberately **not** a complete ANTLR-ready reference grammar — writing a lexer or parser is outside the scope of a language specification.
- The spec notes a small mismatch: some ANTLR "parser rules" appear in the C# lexical grammar.
- Productions are written **inline** in the section that introduces the construct (for example the `value_type` production in §8.3.1, or the `reference_type` production in §8.2.1). **Annex A** collects the lexical grammar, syntactic grammar and the grammar extensions for unsafe code in one place. (In the 6th edition, the foreword notes that all grammar moved to ANTLR notation.)

§6.2.5, *Grammar ambiguities*, is worth reading once: it defines the disambiguation rule for `identifier type_argument_list?` (the classic `F(G<A, B>(7))` problem) and gives a list of tokens that force the type-argument interpretation.

### 4.3 "shall", "should", "may"

- **"shall" / "shall not"** express requirements. §5 defines a *negative requirement* as a "shall", "shall not", "error" or "warning" requirement, and requires a conforming implementation to "produce at least one diagnostic message" when one is violated, unless marked "no diagnostic is required".
- **"may"** is used to grant permission or describe implementation freedom (for example "an implementation may choose…", "implementations are free to…"). It is not a requirement.
- **"should"** appears in advice and notes rather than as a testable requirement. `[unverified]` No formal definition of "should" or "may" was found in the Conformance chapter; only "shall", "shall not", "error" and "warning" are defined as negative requirements.

### 4.4 Compile-time error, warning, diagnostic

Chapter 3 defines the vocabulary:

- **compile-time error** — an "error reported during program translation".
- **compile-time warning** — an "informational message reported during program translation" intended to flag potentially questionable usage.
- **diagnostic message** — a "message belonging to an implementation-defined subset of the implementation's output messages".

A conforming implementation must *diagnose* violations; it does not have to use particular error codes or wording. The `csharpstandard` README is explicit that Microsoft compiler error codes appearing in examples are tooling, not compliance checks, and "no comments should be regarded as being part of the standard itself".

### 4.5 Language versus library in the text

The spec systematically separates *keywords and built-in types* from *library types*:

- `int` is a C# keyword naming a predefined struct type (§8.3); `System.Int32` is the library type it maps to.
- `string` maps to `System.String`; `object` maps to `System.Object`.
- Constructs such as `throw`/`catch` and `foreach` require library types (`System.Exception`, `System.IDisposable`, enumerator patterns) — Annex C lists the minimum.
- `Span<T>` / `ReadOnlySpan<T>` are library types (`System.Span<T>`), but C# 14 added first-class language support via implicit span conversions (§10.2.24) — a clear example of the language and library moving together.

The "relationships" page on Learn explains the dependency: "The C# language definition requires a standard library to have certain types and certain accessible members on those types," and lists `Exception`, `String`, `Int32`, `ValueTuple`, `System.Index`/`System.Range` as examples of compiler dependencies.

### 4.6 How the type system is described

- **§8.2 Reference types:** "A reference type is a class type, an interface type, an array type, a delegate type, the dynamic type, or any type parameter that is constrained to be a reference type."
- **§8.3 Value types:** "A value type is either a struct type or an enumeration type." The chapter then covers simple types, nullable value types (§8.3.12), and boxing/unboxing (§8.3.13).
- **§8.4 Constructed types:** a generic type declaration is an *unbound generic type* used "as a 'blueprint' to form many different types" by applying type arguments; a type with at least one type argument is a *constructed type*.
- **§8.5 Type parameters**, **§8.6 expression tree types**, **§8.7 the dynamic type**, **§8.8 unmanaged types**, **§8.9 reference types and nullability** (nullable reference types are a compile-time annotation; §8.9.3 says "A compiler can recognize these intents to issue warnings").
- **Conversions (§10):** implicit conversions (§10.2), explicit conversions (§10.3), standard conversions (§10.4), user-defined conversions (§10.5), nullable-type conversions (§10.6), anonymous function conversions (§10.7), method group conversions (§10.8). Boxing is an implicit conversion (§10.2.9); unboxing is an explicit conversion (§10.3.7).
- **§9.4 Definite assignment** gives the static flow analysis that decides whether a local variable is "definitely assigned" before use — the formal basis for "use of unassigned local variable" errors.

### 4.7 Unsafe code, unmanaged types, and what the spec leaves to the runtime

- **Unmanaged types (§8.8):** any type that is not a reference type and contains only unmanaged fields — the predefined numeric/`bool`/`char` types, any enum type, structs of unmanaged fields only, and type parameters constrained to `unmanaged`.
- **Unsafe code (§24):** "conditionally normative". It covers `unsafe` contexts, pointer types, fixed/moveable variables, pointer conversions, pointer expressions, `fixed`, fixed-size buffers and `stackalloc`.
- **C# 15 preview:** the .NET 11 SDK adds a *memory safety* preview that begins "a multirelease effort to redefine memory safety in the language", tying `unsafe` to the operations that actually access unmanaged memory, adding an `unsafe(expression)` form and a `safe` contextual keyword (requires `LangVersion` `preview`).

What the spec does **not** do:

- It does not define a threading **memory model**. Section 9.6 says reads/writes of certain types "shall be atomic" and that "there is no guarantee of atomic read-modify-write". No mention of a "memory model" was found in the chapters examined. Threading and memory-model guarantees therefore come from the platform (the .NET runtime, and for CLI implementations the CLI specification ECMA-335), not from the C# spec. `[unverified]` The exact ECMA-335 clause covering the CLI memory model was not fetched.
- It leaves runtime representation largely open: for example §8.3.11.3 notes the runtime representation of tuple types uses `System.ValueTuple<…>` but that the representation of these generic value types "remains implementation defined".
- Generics are specified at the language level (§8.4, §8.5, constraints in §15.2.5) without prescribing how a runtime implements them.
- Annex C references ISO/IEC 23271 (the CLI library) for definitions of types listed in C.2, while stressing that this creates no dependency on the CLI itself.

### 4.8 Worked example: reading §7.5 "Signatures and overloading"

**Section cited:** C# language specification (learn.microsoft.com draft, updated 2026-12-15), §7.5 *Signatures and overloading*, in Chapter 7 *Basic concepts*.

**Step 1 — read the definition.** The section first defines the *signature* of each overloadable member kind (methods, instance constructors, indexers, operators, conversion operators). The key sentence for a method is: "The signature of a method specifically does not include the return type" (quoted from §7.5). The bullet goes on to exclude parameter names, type-parameter names, constraints, `params`, `scoped` and `this`, and optionality, while including the method name, number of type parameters, and the type and parameter-passing mode of each parameter in order.

**Step 2 — connect the definition to the next paragraph.** The spec then says "Signatures are the enabling mechanism for overloading of members" (quoted from §7.5): overloading means declaring multiple methods (or constructors, indexers, operators) with the same name but unique signatures in one type.

**Step 3 — read the Example block as a worked test.** The *Example* in §7.5 declares an interface `ITest` with several `F` methods and comments on each line showing its signature (`F(int)`, `F(ref int)`, `F<string[]>`, `F<0>(0)`, …) or `error`. It demonstrates, among other things, that `F(int)` and `F(string)` can coexist with `int F(string s)` (return type is not part of the signature) but that `int F(int x)` clashes with `void F(int x)`. Because the block is bracketed by *Example* … *end example*, it is informative illustration, while the surrounding rules are normative.

**Step 4 — follow the cross-references.** §7.5 links to §10.2.2 (identity conversion, used to decide whether two parameter types are "the same"), §15.6.2 (parameter-passing modes), and §15.6.9 (partial methods). Overload *selection* is a separate mechanism defined in §12.6.4: "Overload resolution is a binding-time mechanism for selecting the best function member to invoke" (quoted from §12.6.4).

**Pattern to reuse:** definition paragraph → normative rule → *Example* illustrating edge cases → cross-references to supporting sections. Error cases in the text ("A compile-time error occurs if…") tell you what a conforming compiler must reject.

---

## 5. Versions and evolution

### 5.1 Version history

From the Learn *history of C#* page (updated 2026-12-15) and the `csharplang` Language-Version-History file. "Platform" is what the sources give: Visual Studio for the early versions, .NET for recent ones.

| Version | Released | Platform | Headline |
|---|---|---|---|
| 1.0 | January 2002 | Visual Studio .NET 2002 | Initial release: classes, structs, interfaces, events, properties, delegates, operators, statements, attributes. |
| 1.2 | April 2003 | Visual Studio .NET 2003 | Small enhancements, notably `foreach` calling `Dispose` on an `IEnumerator` that implements `IDisposable`. |
| 2.0 | November 2005 | Visual Studio 2005 | Generics, partial types, anonymous methods, nullable value types, iterators, covariance/contravariance, static classes. |
| 3.0 | November 2007 | Visual Studio 2008 (.NET Framework 3.5) | LINQ / query expressions, lambda expressions, extension methods, anonymous types, expression trees, `var`, auto-implemented properties, object/collection initializers. |
| 4.0 | April 2010 | Visual Studio 2010 | `dynamic` binding, named and optional arguments, generic variance, embedded interop types. |
| 5.0 | August 2012 | Visual Studio 2012 | `async`/`await`, caller-info attributes. |
| 6.0 | July 2015 | Visual Studio 2015 | Roslyn compiler-as-a-service; string interpolation, `nameof`, null-conditional operators, expression-bodied members, auto-property initializers, exception filters, `using static`. |
| 7.0 | March 2017 | Visual Studio 2017 | Pattern matching, tuples and deconstruction, local functions, `out` variables, `ref` locals and returns, `throw` expressions, binary literals and digit separators. |
| 7.1 | August 2017 | Visual Studio 2017 15.3 | `async Main`, `default` literal, inferred tuple element names, pattern matching on generic type parameters; language-version selection introduced. |
| 7.2 | November 2017 | Visual Studio 2017 15.5 | `in` parameters, `ref readonly`, `readonly struct`, `ref struct`, `private protected`, non-trailing named arguments, leading underscores in numeric literals, conditional `ref`. |
| 7.3 | May 2018 | Visual Studio 2017 15.7 | Safe-code performance features, more generic constraints, tuple `==`/`!=`, attributes on auto-property backing fields, `-publicsign`, `-pathmap`. |
| 8.0 | September 2019 | .NET Core 3.0 | Nullable reference types, async streams, indices and ranges, default interface members, switch expressions, using declarations, static local functions, readonly members, disposable `ref` structs. |
| 9.0 | November 2020 | .NET 5 | Records, init-only setters, top-level statements, relational and logical patterns, target-typed `new`, native-sized integers, function pointers, module initializers, covariant return types. |
| 10 | November 2021 | .NET 6 | Record structs, global using directives, file-scoped namespaces, lambda improvements (natural type, return types, attributes), interpolated string handlers, `CallerArgumentExpression`, extended property patterns. |
| 11 | November 2022 | .NET 7 | Raw string literals, generic math (static abstract/virtual interface members), generic attributes, UTF-8 string literals, list patterns, file-local types, required members, `ref` fields, `nint`/`nuint` keywords. |
| 12 | November 2023 | .NET 8 | Primary constructors, collection expressions, inline arrays, optional parameters in lambdas, `ref readonly` parameters, alias any type, `ExperimentalAttribute`. |
| 13 | November 2024 | .NET 9 | `params` collections, new `lock` semantics with `System.Threading.Lock`, `\e` escape, `ref`/`unsafe` in iterators and async methods, `ref struct` interfaces and generic arguments, partial properties and indexers, overload resolution priority. |
| 14 | November 2025 | .NET 10 (LTS) | Extension members, null-conditional assignment, `field`-backed properties, implicit span conversions, partial events and constructors, user-defined compound assignment operators, `nameof` with unbound generic types, modifiers on simple lambda parameters. |
| 15 | November 2026 | .NET 11 (STS) | Union types, closed hierarchies, collection expression arguments, extension indexers, labeled `break`/`continue`, non-virtual static interface members on older runtimes, memory-safety preview. |

### 5.2 How C# evolves

1. **Ideas and proposals.** Ideas are raised as GitHub Discussions in `dotnet/csharplang`. A feature only proceeds if a Language Design Team member "champions" it and a proposal (from `proposal-template.md`) is checked in.
2. **Design meetings (LDM).** Champions bring proposals to Language Design Meetings; notes are published in `csharplang/meetings/`. Straightforward questions can use an asynchronous unanimous-consent process; otherwise a full LDM decides.
3. **Milestones.** After LDM approval, issues get a milestone: *Working Set* (active), *Backlog* (approved but inactive), *Needs More Work*, *Any Time* (community-contributable), or a numbered version such as C# 15.
4. **Implementation and shipping.** A feature is implemented in Roslyn, ships in a C# release, and its proposal moves into the release folder (for example `proposals/csharp-15.0/`). The issue is labelled "Implemented Needs ECMA Specification".
5. **Standardisation.** When ECMA-334 incorporates the feature, the issue is closed — the final state in the process.
6. **Rejection.** Rejected features are closed with the "Likely Never" milestone; reconsideration is possible but rare.

Roslyn's **Language Feature Status** mirrors the compiler side: a *Working Set C#* table for in-progress work and a table per version (C# 15.0, C# 14.0, …). The *What's new* pages add features "when they're available in public preview releases".

### 5.3 Preview features and `LangVersion`

- **`LangVersion`** can be set in the `.csproj` (`<LangVersion>15.0</LangVersion>`) or in `Directory.Build.props`. Values include `preview`, `latest`, `latestMajor`/`default`, `15.0`, `14.0`, … down to `1`/`ISO-1` and `2`/`ISO-2`.
- **Defaults are tied to the target framework:** .NET 11 → C# 15, .NET 10 → C# 14, .NET 9 → C# 13, .NET 8 → C# 12, .NET 7 → C# 11, .NET 6 → C# 10, .NET 5 → C# 9.0, .NET Core 3.x → C# 8.0, .NET Core 2.x / .NET Standard 2.0–1.x / .NET Framework → C# 7.3.
- Microsoft warns against `LangVersion` `latest` in production because its value changes from machine to machine, and notes that a C# version newer than the one associated with the target framework is unsupported.
- `preview` enables the latest preview syntax. Microsoft: preview features "are not recommended for production environments".
- **C# 15:** the release is the default for `net11.0`; only the memory safety feature needs `preview` (plus the `updated-memory-safety-rules` feature flag for the updated rules).

### 5.4 The latest version: C# 15 (November 2026, .NET 11)

From the *What's new in C# 15* page:

| Feature | What it does |
|---|---|
| **Collection expression arguments** | A `with(...)` first element passes arguments (capacity, comparer, …) to the collection's constructor or factory, e.g. `[with(capacity: n), .. items]`. |
| **Union types** | Declared with `union`, e.g. `public union Pet(Cat, Dog, Bird);` — a value that can be one of several *case types*, with implicit conversions from each case type and exhaustiveness checking in `switch` expressions. |
| **Closed hierarchies** | The contextual `closed` modifier on a class restricts derivation to the declaring assembly, so the compiler knows all direct descendants and can check exhaustive `switch` expressions without a default arm. |
| **Extension indexers** | Indexers declared inside an `extension` block, letting you index a receiver as if the indexer were on the receiver type. |
| **Labeled `break` and `continue`** | `break label;` / `continue label;` name an enclosing loop or `switch`, replacing flag or `goto` workarounds. |
| **Non-virtual static interface members on older runtimes** | Static interface helpers (not `abstract`/`virtual`) can be declared and used even when the runtime lacks default interface member support. |
| **Memory safety (preview)** | A multirelease effort to tie `unsafe` to actual unmanaged-memory access; adds pointer relaxations (declaring pointers, `&`, `fixed`, `stackalloc`→pointer, `sizeof` no longer need `unsafe` in preview), an `unsafe(expression)` form, and the `safe` contextual keyword. Requires `LangVersion` `preview` and `AllowUnsafeBlocks`. |

Roslyn's feature status for C# 15.0 additionally lists **ExtendedLayoutAttribute** and **Runtime Async** (the latter merged with an opt-in flag), which are not in the *What's new* list.

### 5.5 C# 14 (November 2025, .NET 10)

Headline features, for comparison: **extension members** (extension properties, static extension members and operators in `extension` blocks), **null-conditional assignment** (`customer?.Order = …`), **`nameof` with unbound generic types** (`nameof(List<>)`), **more implicit conversions for `Span<T>`/`ReadOnlySpan<T>`**, **modifiers on simple lambda parameters**, **`field`-backed properties**, **partial events and constructors**, **user-defined compound assignment operators**, and new preprocessor directives for file-based apps.

### 5.6 ECMA-334 editions and how they map to C# versions

From the ECMA-334 standards page and the TC49-TG2 page:

**Published editions**

| Edition | Publication date | PDF |
|---|---|---|
| 1st | December 2001 | `ECMA-334_1st_edition_december_2001.pdf` |
| 2nd | December 2002 | `ECMA-334_2nd_edition_december_2002.pdf` |
| 3rd | June 2005 | `ECMA-334_3rd_edition_june_2005.pdf` |
| 4th | June 2006 | `ECMA-334_4th_edition_june_2006.pdf` |
| 5th | December 2017 | `ECMA-334_5th_edition_december_2017.pdf` |
| 6th | June 2022 | `ECMA-334_6th_edition_june_2022.pdf` |
| 7th | December 2023 | `ECMA-334_7th_edition_december_2023.pdf` |

**C# version mapping (Ecma's table)**

| C# version | Ecma standard | ISO/IEC standard |
|---|---|---|
| V1 | ECMA-334:2003 | ISO/IEC 23270:2003 |
| V2 | ECMA-334:2006 | ISO/IEC 23270:2006 |
| V3 | none | none |
| V4 | none | none |
| V5 | ECMA-334:2017 | ISO/IEC 23270:2018 |
| V6 | ECMA-334:2022 | none |
| V7 | ECMA-334:2023 | ISO/IEC 20619:2023 (includes by reference the latest edition of ECMA-334) |

Reading the mapping: the 5th edition (December 2017) is the C# 5 standard; the 6th edition (June 2022) is C# 6; the 7th edition (December 2023) is C# 7. The forewords in `csharpstandard` confirm the chain: the 5th edition "replaces ECMA-334:2006", the 6th "replaces ECMA-334:2017", the 7th "replaces ECMA-334:2022". (The 1st–4th editions predate this chain and correspond to C# 1.0/1.2 and 2.0 per Ecma's table.)

**Newer versions are documented by Microsoft, not Ecma.** There is no Ecma standard for C# 8 through C# 15. Microsoft's draft on Learn incorporates C# 8–14 features (the learn TOC has 24 chapters, including *Extended indexing and slicing* and *Extension members*), and the C# 15 features exist only as Microsoft feature specifications. Microsoft's overview says the committee "is currently finalizing version 8 of the standard", and the draft's Foreword says "This specification replaces ECMA-334:2026". Meanwhile the ECMA-334 page (fetched 2026-12-20) still shows the 7th edition as current and lists no 8th edition or 2026 edition. `[unverified]` The exact C# version that ECMA-334:2026 (8th edition) will cover, and its publication date, could not be confirmed.

### 5.7 The C# 16 cycle

No C# 16 preview exists yet: the `LangVersion` reference stops at `15.0`, Roslyn's feature status has no C# 16.0 section, and the *What's new in C# 15* page notes only the memory safety preview. Planning is under way, however:

- csharplang discussion **#10276, "Feature focus in the C# 16 cycle"** (opened 2026-07-21, discussed in LDM 2026-08-05) lists: **Unsafe v2**, **dictionary expressions** (intended for C# 15 but "won't quite make it"), **closed enums** ("the last of a trio of features focused on exhaustiveness"), and **type inference improvements**; **declarative UI construction** is exploratory and "likely wouldn't be candidates for the C# 16 time frame".
- Roslyn's *Working Set C#* lists in-progress items without a version milestone: dictionary expressions, null-conditional await, chained relational comparison, target-typed static member access, relaxed modifier ordering, compound assignment in initializers, extension members on typeless receivers, runtime async streams, extension constants, type parameter inference from constraints.
- The C# 15 memory safety preview is explicitly a multirelease effort and its rules/syntax may change.

---

## 6. Related specifications

| Specification / product | Relationship to the C# spec |
|---|---|
| **ECMA-335, Common Language Infrastructure (CLI)** — 6th edition, June 2012; ISO/IEC 23271 | Defines the CLI: Partitions I (Concepts and Architecture, including the CTS, VES and CLS), II (Metadata Definition and Semantics — file format, tables, IL assembly), III (CIL Instruction Set), IV (Profiles and Libraries, with the CLILibrary.xml definitions), V (Debug Interchange Format) and VI (Annexes). C# does not require the CLI (Annex C says so), but Microsoft's implementation runs on it and Annex C incorporates ISO/IEC 23271:2012 types by reference. |
| **ISO/IEC 23271:2012** (CLI) | Listed as a normative reference in C# §2 and used by Annex C.2 for standard-library type definitions. |
| **ISO/IEC 20619:2023** | The ISO/IEC standard that includes by reference the latest edition of ECMA-334 (mapped to C# V7). |
| **ISO/IEC 23270:2003 / 2006** | Older ISO/IEC standards for C# V1 and V2 per Ecma's table. |
| **.NET runtime and BCL** | The platform that Microsoft's C# compiler targets. The BCL is far larger than the spec's Annex C standard library and is documented as .NET API reference, not as the C# specification. Language features depend on library types (e.g. `System.ValueTuple`, `System.Index`, `System.Range`, `System.Runtime.CompilerServices` attributes), which is why each C# version requires a minimum .NET version. |
| **IL / assembly formats** | Defined by ECMA-335 Partition II (metadata and file format), Partition III (CIL instruction set) and Partition V (debug information). The C# spec does not define the emitted binary format. |
| **Roslyn (`dotnet/roslyn`)** | Microsoft's open-source C# (and Visual Basic) compiler platform, MIT-licensed and part of the .NET Foundation, exposing compiler APIs for building code-analysis tools. It is the compiler shipped in the .NET SDK and the implementation that practically all C# code is built with; the C# specification itself is implementation-neutral and does not name a reference implementation. |
| **`dotnet/csharpstandard` tools** | `GetGrammar` extracts grammar blocks into `grammar.md`; `MarkdownConverter` produces Word submissions for Ecma/ISO; `StandardAnchorTags` maintains outline numbering; `ExampleExtractor`/`ExampleTester` test the spec's examples. |

---

## 7. Glossary

Definitions marked with a section number are paraphrased from (or quoted briefly from) the draft specification; the section is the learn.microsoft.com draft numbering (see §3.4 for other editions).

| Term | Definition | Where defined |
|---|---|---|
| **Assembly** | "one or more files output by the compiler as a result of program compilation" | §3 |
| **Compilation unit** | "ordered sequence of Unicode characters that is input to a compiler" | §3 |
| **Namespace** | "logical organizational system grouping related program elements" | §3; §14 |
| **Diagnostic message** | "message belonging to an implementation-defined subset of the implementation's output messages" | §3 |
| **Compile-time error** | Error reported during program translation; the text says "A compile-time error occurs if…" for rules a conforming compiler must reject | §3 |
| **Compile-time warning** | Informational message reported during translation, flagging potentially questionable usage | §3 |
| **Signature** | For a method: name, number of type parameters, and the types and passing modes of its parameters in order; excludes the return type | §7.5 |
| **Overload resolution** | "a binding-time mechanism for selecting the best function member to invoke" | §12.6.4 |
| **Scope** | The region of program text in which a name or declaration is visible | §7.6 |
| **Accessibility domain** | The set of program locations from which a member is accessible, determined by its declared accessibility and enclosing types | §7.4.3 |
| **Type parameter** | "an identifier designating a value type or reference type that the parameter is bound to at run-time" | §8.5 |
| **Constructed type** | A type formed by applying type arguments to a generic type declaration; the declaration alone is an *unbound generic type* | §8.4 |
| **Value type** | "either a struct type or an enumeration type"; includes the predefined simple types and nullable value types | §8.3 |
| **Reference type** | A class type, interface type, array type, delegate type, the dynamic type, or a reference-constrained type parameter | §8.2 |
| **Boxing** | Implicit conversion (§10.2.9) of a value type to `object` (or an interface), creating a boxed object; the bridge between value and reference types | §8.3.13 |
| **Unboxing** | Explicit conversion (§10.3.7) from a reference type back to a value type, checking the boxed type | §8.3.13, §10.3.7 |
| **Implicit conversion** | A conversion that the language permits without a cast (identity, numeric, boxing, reference, span, etc.) | §10.2 |
| **Explicit conversion** | A conversion that requires an explicit cast (including unboxing and explicit reference conversions) | §10.3 |
| **User-defined conversion** | A conversion implemented by an operator declared by a class or struct | §10.5 |
| **Nullable value type** | A value type of the form `T?` that can also represent `null` | §8.3.12 |
| **Nullable reference type** | A reference type annotated `T?` to express null intent; the compiler uses annotations to issue warnings | §8.9.3 |
| **Definite assignment** | Static flow analysis proving a variable has been assigned before it is read | §9.4 |
| **Unmanaged type** | A non-reference type with no reference-type fields: predefined numeric/`bool`/`char`, enums, structs of unmanaged fields, and `unmanaged`-constrained type parameters | §8.8 |
| **`ref struct`** | A struct declared with the `ref` modifier (§16.2.3), restricted to stack-only usage; cannot be boxed or used as an array element | §16.2.3, §8.5 |
| **Unsafe code** | "code that is permitted to perform such lower-level operations as declaring and operating on pointers" and pointer/integer conversions; conditionally normative | §3, §24 |
| **Pointer type** | A type `T*` usable only in unsafe contexts; it holds an address of a variable of type `T` | §24.3 |
| **`stackalloc`** | Stack allocation of a block of memory, usable in unsafe contexts and, for certain types, in safe code | §24.9 |
| **Finalizer** | The member that runs when an object is collected; the spec notes it was formerly called a destructor | §15.13 |
| **Extension method** | A static method whose first parameter has the `this` modifier, callable with instance syntax; C# 14 adds extension blocks and extension members | §15.6.10, §15.14 |
| **Anonymous function / lambda** | An expression (e.g. `x => x + 1`) that produces a function value; converted to a delegate or expression tree | §12.22, §10.7 |
| **Closure (captured outer variable)** | When an anonymous function references an outer variable, the variable is "captured" and its lifetime is extended | §12.22.6.2 |
| **Delegate** | A type that represents references to methods; a delegate instance encapsulates a method and receiver | §21, §8.2.8 |
| **Event** | A member that exposes notifications through add/remove accessors backed by a delegate | §15.8 |
| **Property** | A member providing access to a value through `get`/`set` accessors; a field-backed property uses the `field` keyword (C# 14) | §15.7, §15.7.5 |
| **Indexer** | A member that allows an instance to be indexed with `[...]` like an array | §15.9 |
| **Attribute** | Metadata attached to a declaration via an attribute class | §23 |
| **Partial type / partial member** | A type or member declared across multiple declarations with the `partial` modifier | §15.2.7, §15.6.9 |
| **Pattern** | A syntactic form tested against a value (declaration, constant, `var`, positional, property, discard, type, relational, logical, list, slice) | §11.2 |
| **Interpolated string** | A string literal beginning with `$` containing `{…}` interpolation holes | §12.8.3 |
| **Iterator** | A function member or local function implemented with an iterator block (using `yield`), producing an enumerable or enumerator sequence | §15.16, §13.15 |
| **Async function** | A method, anonymous function or local function with the `async` modifier | §15.15 |
| **Task-type builder pattern** | The pattern of members a task builder type must provide to implement an async function's semantics | §15.15.2 |
| **Awaiter** | The object an `await` expression uses to arrange continuation (obtained from the task/awaited value; `GetAwaiter`, completion notification and result retrieval) | §15.15.2–15.15.3 (described via the task builder pattern) |
| **`Span<T>` / `ReadOnlySpan<T>`** | Library types (`System.Span<T>`, `System.ReadOnlySpan<T>`) for contiguous memory; C# 14 adds implicit span conversions to the language | §10.2.24 |

---

## 8. Sources

Every URL below was fetched during this research (2026-12-20). Grouped by what each supports.

**ECMA**
- https://ecma-international.org/publications-and-standards/standards/ecma-334/ — ECMA-334 current edition (7th, December 2023), edition archive and dates, C#-to-Ecma/ISO mapping table, PDF link, title.
- https://ecma-international.org/task-groups/tc49-tg2/ — TC49-TG2 page; corroborates the mapping table (V7 → ECMA-334:2023 → ISO/IEC 20619:2023); convenor/secretary names.
- https://ecma-international.org/wp-content/uploads/ECMA-334_7th_edition_december_2023.pdf — PDF exists (7.3 MB); binary, not text-extracted.
- https://ecma-international.org/policies/by-ipr/ecma-text-copyright-policy/ — Ecma text copyright policy (default and alternative notices; free download; no-modification rule).
- https://ecma-international.org/publications-and-standards/standards/ecma-335/ — ECMA-335 6th edition (June 2012), partitions I–VI, edition history, ISO/IEC 23271 classification.

**csharpstandard repository (raw files via raw.githubusercontent.com)**
- https://github.com/dotnet/csharpstandard — repo description, default branch `draft-v8`, licence (CC-BY-4.0, MIT), tooling summary.
- https://github.com/dotnet/csharpstandard/branches/all — branch list including `draft-v8`, `draft-v10`, `draft-v11`, `draft-v12`, `draft-v14`, `alpha-v14`, `v9-*`, `v14-*`.
- https://raw.githubusercontent.com/dotnet/csharpstandard/draft-v8/README.md — branch guide, licence statements.
- https://raw.githubusercontent.com/dotnet/csharpstandard/standard-v5/README.md — 5th edition (C# 5) TOC, 23 chapters.
- https://raw.githubusercontent.com/dotnet/csharpstandard/standard-v5/standard/foreword.md — 5th ed. replaces ECMA-334:2006; list of changes.
- https://raw.githubusercontent.com/dotnet/csharpstandard/standard-v6/standard/README.md and `…/standard-v6/standard/foreword.md` — 6th edition (C# 6) TOC, 22 chapters; "All grammar is now expressed using ANTLR notation"; replaces ECMA-334:2017.
- https://raw.githubusercontent.com/dotnet/csharpstandard/standard-v7/standard/README.md and `…/standard-v7/standard/foreword.md` — 7th edition (C# 7) TOC, 23 chapters; replaces ECMA-334:2022.
- https://raw.githubusercontent.com/dotnet/csharpstandard/alpha-v14/standard/foreword.md — "This specification replaces ECMA-334:2026."

**Microsoft Learn — specification**
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/readme — full draft TOC (chapters 1–24, Annexes A–E), updated 2026-12-15.
- https://learn.microsoft.com/en-us/dotnet/csharp/specification/ — specification hub; groups chapters as "Draft C# ECMA specification".
- https://learn.microsoft.com/en-us/dotnet/csharp/specification/overview — "finalizing version 8", "early alpha draft of C# 14", committee's use of Microsoft specs and LDM notes, "fell behind the current implementation".
- https://learn.microsoft.com/en-us/dotnet/csharp/specification/feature-spec-overview — feature specifications for features not yet in the standard.
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/ — links "C# language specification - C# 14 early alpha draft".
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/foreword — replaces ECMA-334:2026; list of changes (C# 10 features).
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/introduction — history of the submission and TC39/TC49 TG2; note that the chapter was removed from the official specification in version 5.
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/scope — scope and exclusions.
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/normative-references — normative references list.
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/terms-and-definitions — defined terms including error/warning/diagnostic/assembly/namespace.
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/general-description — informative text conventions.
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/conformance — normative/informative, strictly conforming program, diagnostic requirement, Annex C library support.
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/lexical-structure — §6.1–6.2 text (ANTLR EBNF, grammar notation, lexical/syntactic grammar, ambiguities).
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/basic-concepts — §7.5 text and Example (signatures and overloading).
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/types — §8.2–8.5, §8.8 text; §8.3.13 boxing/unboxing; §8.9.3 nullable reference types; §8.3.11.3 runtime representation note.
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/variables — §9.4 definite assignment; §9.6 atomicity of variable references.
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/expressions — chapter 12 structure; §12.6.4, §12.8.3, §12.22.6.2 text.
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/classes — §15.6.10, §15.13, §15.15.1–15.15.3, §15.16 text.
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/structs — §16.2.3 *Ref modifier* heading.
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/unsafe-code — chapter 24 structure, §24.1 conditionally normative text.
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-specification/standard-library — Annex C structure, §C.1 text and CLI note.
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/proposals/csharp-15.0/unions — example of a published C# 15 feature specification.

**Microsoft Learn — versions and evolution**
- https://learn.microsoft.com/en-us/dotnet/csharp/whats-new/csharp-version-history — every version with release date, platform and features; C# 15 released November 2026; C# 14 November 2025.
- https://learn.microsoft.com/en-us/dotnet/csharp/whats-new/csharp-15 — C# 15 feature list and descriptions; .NET 11 SDK; memory safety preview.
- https://learn.microsoft.com/en-us/dotnet/csharp/whats-new/csharp-14 — C# 14 feature list and descriptions; .NET 10.
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/language-versioning — default C# version per TFM; C# 15 on .NET 11; C# 14 on .NET 10.
- https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/configure-language-version — `LangVersion` values and table (`preview`, `15.0` … `ISO-1`); preview warning.
- https://learn.microsoft.com/en-us/dotnet/csharp/whats-new/relationships-between-language-and-library — language/library dependency.
- https://learn.microsoft.com/en-us/dotnet/core/releases-and-support — .NET 11 STS (Nov 2026), .NET 10 LTS (Nov 2025), support ends November 2028.
- https://dotnet.microsoft.com/en-us/platform/support/policy/dotnet-core — annual November cadence; even = LTS (3 years), odd = STS (2 years); release dates (.NET 11: 2026-11-10; .NET 10: 2025-11-11).

**csharplang and Roslyn**
- https://github.com/dotnet/csharplang — repository purpose, folders, design workflow, links.
- https://raw.githubusercontent.com/dotnet/csharplang/main/Design-Process.md — lifecycle stages, milestones, LDM process.
- https://raw.githubusercontent.com/dotnet/csharplang/main/Language-Version-History.md — version/platform list (C# 15.0 — .NET 11, VS 2026 18.8; C# 14.0 — .NET 10, VS 2026 18.0).
- https://github.com/dotnet/csharplang/tree/main/proposals — proposal folders `csharp-6.0` … `csharp-15.0`.
- https://github.com/dotnet/csharplang/issues/10276 — "Feature focus in the C# 16 cycle" (2026-07-21; LDM 2026-08-05).
- https://raw.githubusercontent.com/dotnet/roslyn/main/docs/Language%20Feature%20Status.md — Working Set C#, C# 15.0 and 14.0 tables, no C# 16.0 section.
- https://github.com/dotnet/roslyn — Roslyn overview, MIT licence, .NET Foundation, supported platforms.
- https://github.com/dotnet/docs — CC-BY-4.0 and MIT licences.

---

## Unverified / could not confirm

1. **ECMA-334 8th edition (ECMA-334:2026):** not listed on Ecma's ECMA-334 page or TC49-TG2 page as of 2026-12-20; probing likely PDF URLs returned 404. Microsoft's overview says the committee is "currently finalizing version 8", and the Learn draft Foreword says it "replaces ECMA-334:2026". Neither the publication date nor the exact C# version the 8th edition will cover could be confirmed. The Foreword's change list contains C# 10 features, but the document does not state a version number for the 2026 edition.
2. **ECMA-334 7th edition content beyond the TOC:** the PDF is binary and was not text-extracted. Its chapter list was taken from the `standard-v7` branch of `csharpstandard` (which the repo describes as the ECMA C# 7 text in Markdown). Whether the 7th edition includes all C# 7.1–7.3 features (the foreword lists 7.1–7.3 items) was not separately confirmed against the PDF.
3. **"should" and "may":** no formal definitions were found in the Conformance chapter; only "shall", "shall not", "error" and "warning" are defined as negative requirements.
4. **Memory model in ECMA-335:** the C# spec chapters examined contain no "memory model" text and §9.6 gives only atomicity guarantees. The claim that ECMA-335 specifies the CLI memory model was not verified by fetching ECMA-335 text.
5. **C# 15 Roslyn items:** ExtendedLayoutAttribute and Runtime Async appear in Roslyn's C# 15.0 feature table but not in the Learn *What's new in C# 15* feature list; their user-facing descriptions were not researched.
6. **C# 16:** no preview, no `LangVersion` value, and no Roslyn version section exist; the only evidence of the cycle is the csharplang planning discussion and the Roslyn Working Set.
7. **Documentation inconsistency observed:** the C# 14 *What's new* page (updated 2026-11-25) still says "C# 14 is the latest C# release", while the version history page, the C# 15 page, and the language-versioning table (all updated November–December 2026) treat C# 15 as released and C# 14 as previous. This document follows the latter.
8. **5th edition text body:** only the 5th edition TOC and foreword were fetched; its chapter contents were not re-read.