---
title: C# specification (ECMA-334)
type: source
summary: Structure, notation and versions of the C# language specification; the shipped language is C# 15 but the published standard is C# 7.
tags: [spec, csharp]
sources: [raw/csharp.md]
updated: 2026-12-20
---

# C# specification (ECMA-334)

A structure overview of the C# language specification and of the three artefacts that together describe the language. The raw document has eight numbered sections and an unverified list.

## Key facts (as of 2026-12-20)

| Item | Value |
|---|---|
| Latest released language version | **C# 15**, November 2026, with .NET 11 (released 2026-11-10) and Visual Studio 2026 18.8 |
| Previous release | C# 14, November 2025, with .NET 10 (LTS) |
| Latest published standard | **ECMA-334 7th edition, December 2023** — mapped by Ecma to C# 7 |
| 8th edition | Not listed on Ecma's site; Microsoft says the committee is "finalizing version 8" |
| Public working draft | learn.microsoft.com: an "early alpha draft of C# 14" (page updated 2026-12-15), 24 chapters + Annexes A–E |
| C# 16 | No preview exists; planning is under way in `dotnet/csharplang` |
| Body | Ecma TC49-TG2, with Microsoft as the implementing partner |

The gap between the standard (C# 7), the draft (C# 14) and the language (C# 15) is the defining fact about the C# specification. See [Spec currency](../analyses/spec-currency.md).

## The three artefacts

| Artefact | Maintained by | What it is |
|---|---|---|
| **ECMA-334** | Ecma TC49-TG2 | The formal standard; a free PDF. Latest: 7th edition (C# 7). |
| **The draft on Microsoft Learn** | `dotnet/csharpstandard` | The committee's working text, rendered chapter by chapter. A C# 14 alpha. |
| **`dotnet/csharplang` and `dotnet/roslyn`** | Microsoft's language design team | Proposals, Language Design Meeting notes, the Language Version History and Roslyn's Language Feature Status. |

A feature moves: proposal → LDM decision → Roslyn implementation and release → feature specification on Learn → eventually the standard text. Microsoft states that the committee "fell behind the current implementation".

## Structure of the draft (24 chapters)

| Chapters | Content |
|---|---|
| 1–5 | Scope, normative references, terms and definitions, general description, conformance |
| 6–7 | Lexical structure; basic concepts (declarations, members, signatures, scopes, memory management, execution order) |
| 8–10 | Types; variables (definite assignment); conversions |
| 11–13 | Patterns and pattern matching; expressions; statements |
| 14–18 | Namespaces; classes; structs; arrays; extended indexing and slicing |
| 19–24 | Interfaces; enums; delegates; exceptions; attributes; unsafe code |
| Annex A–E | Grammar; portability issues; standard library; documentation comments; bibliography |

Chapter numbers are not stable across editions: Patterns was inserted as chapter 11 in the 7th edition and Extended indexing and slicing as chapter 18 in the draft. A citation must name the edition.

## How it is written

- **"Shall" / "shall not"** for requirements; a conforming implementation must produce at least one diagnostic when one is violated. "May" grants permission.
- **Normative vs informative.** "Unless stated otherwise, all text is normative." Informative regions are fenced; examples and notes are bracketed.
- **Conditionally normative** text: unsafe code is the largest area.
- **Grammar** in ANTLR-style EBNF: uppercase lexical rules, lowercase parser rules; productions appear inline and are collected in Annex A.
- **Language vs library.** `int` is a keyword naming `System.Int32`; `throw`, `foreach` and `async` depend on library types. Annex C lists the minimum library. This is why a C# version requires the matching .NET version or newer.
- **No memory model** in the language spec: §9.6 gives atomicity guarantees only; threading guarantees come from the platform.

## Versions

- **C# 15** (November 2026): collection expression arguments, union types, closed hierarchies, extension indexers, labeled `break`/`continue`, non-virtual static interface members on older runtimes, and a memory-safety preview.
- **C# 14** (November 2025): extension members, null-conditional assignment, `field`-backed properties, implicit span conversions, partial events and constructors, user-defined compound assignment operators.
- **History**: 1.0 (2002) through 15 (2026); annual November releases since C# 9 with .NET 5.
- **ECMA-334 editions**: 1st (2001) to 7th (2023). ISO/IEC equivalents: 23270 for C# 1, 2 and 5; 20619:2023 includes the 7th edition by reference.

## Related pages

- [Spec currency](../analyses/spec-currency.md) · [Spec comparison](../analyses/spec-comparison.md)
- [How specifications are written](../concepts/spec-writing-styles.md) · [Standardisation processes](../concepts/standardization-processes.md)
- [Standards documents](../entities/standards-documents.md) · [Specification bodies](../entities/specification-bodies.md)
- [JavaScript to C#](js-to-csharp.md) — what runs JavaScript on .NET.

## Sources

- [raw/csharp.md](../../raw/csharp.md) — status table, §1 the three artefacts, §3 structure, §4 notation, §5 versions, §6 related, "Unverified".

## Unverified

- **ECMA-334 8th edition (ECMA-334:2026)**: neither its publication date nor the C# version it covers could be confirmed.
- **The 7th edition PDF** was not text-extracted; its chapter list comes from the `standard-v7` branch of `csharpstandard`.
- **"Should" and "may"** have no formal definition in the Conformance chapter.
- **The CLI memory model in ECMA-335** was not fetched.
- **A documentation inconsistency**: the C# 14 "What's new" page still called C# 14 the latest release; the version-history, C# 15 and language-versioning pages treat C# 15 as released.
