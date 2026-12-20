---
title: Specification comparison (JavaScript, C++, C#)
type: source
summary: The cross-language comparison of the three specifications: currency, governance, structure, writing style, type and memory models, and library boundary.
tags: [spec, javascript, cpp, csharp]
sources: [raw/comparison.md]
updated: 2026-12-20
---

# Specification comparison (JavaScript, C++, C#)

A side-by-side comparison of ECMA-262, ISO/IEC 14882 and ECMA-334, derived entirely from the three specification documents in `raw/`. It has twelve sections. This page summarises it; the raw document holds the full tables.

## What it compares

| Dimension | Sections in the raw document |
|---|---|
| Currency and access | §2 At a glance |
| Governance and evolution | §3 Who writes it, and how it evolves |
| Layout, annexes, numbering stability | §4 Document structure |
| Normative language, grammar, semantics style | §5 How the spec is written |
| Types, objects, errors, concurrency, memory model | §6 Type systems and execution models |
| What the library is, and where the spec ends | §7 The library |
| Conformance and implementations | §8 Conformance |
| Companion and normative standards | §9 Related specifications |
| How to look things up in each | §10 Reading the three documents |
| The ten main differences | §11 Summary |

## The ten differences, in brief

1. **Currency.** ECMAScript's published spec is the current language; C++'s is one cycle behind the draft; C#'s is eight versions behind the shipped language.
2. **Who leads.** ECMAScript and C++ are committee documents with explicit gates (Test262 at stage 4; ISO ballots). C# is led by the implementation (Roslyn), with the standard following.
3. **Style.** ECMAScript uses numbered algorithms with abstract operations and completion records. C++ uses "shall" prose over an abstract machine, with undefined behaviour as a deliberate category. C# uses rules with compile-time diagnostics and worked examples.
4. **Citation.** C++ has stable names that survive renumbering; ECMAScript's clause numbers have been stable since ES2015; C# section numbers must be qualified by edition.
5. **Undefined behaviour.** Central to C++; marginal in C#; absent from ECMAScript, which uses early errors and thrown exceptions.
6. **Memory model.** Formal and in the language spec for ECMAScript (clause 29); absent from the C# language spec; present in C++ but not walked through in the raw C++ document.
7. **Library boundary.** ECMAScript's built-ins are in the language spec, with Intl and JSON in sibling Ecma standards. C++'s whole standard library is in the same document. C#'s spec requires only a minimal library.
8. **Embedding.** Only ECMAScript has a first-class notion of a host (host hooks, host-defined facilities, Annex D).
9. **Access.** ECMAScript's normative text is free HTML under a permissive licence; C#'s standard is a free PDF; the published C++ standard must be purchased.
10. **Conformance evidence.** Test262 exists only for ECMAScript.

## Related pages

- [Spec comparison (analysis)](../analyses/spec-comparison.md) — the wiki's condensed version.
- [Spec currency](../analyses/spec-currency.md) · [How specifications are written](../concepts/spec-writing-styles.md) · [Standardisation processes](../concepts/standardization-processes.md)
- The three source pages: [ECMAScript](ecmascript-spec.md) · [C++](cpp-standard.md) · [C#](csharp-spec.md)

## Sources

- [raw/comparison.md](../../raw/comparison.md) — the whole document; §11 is the list above.

## Unverified

- No official conformance suite is recorded for C++ or C#; that neither exists is general knowledge, not sourced.
- The C++ memory model is not described, because the raw C++ document does not walk through it.
- The normative status of Annex A in the C# draft is not recorded.
- The remaining items are the unverified lists of the three specification documents.
