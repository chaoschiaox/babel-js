---
title: C++ standard (ISO/IEC 14882)
type: source
summary: Structure, notation and editions of the C++ standard; C++23 is the latest published edition and C++26 is not yet ratified.
tags: [spec, cpp]
sources: [raw/cpp.md]
updated: 2026-12-20
---

# C++ standard (ISO/IEC 14882)

A structure overview of the C++ standard, written from the committee's working drafts because the published standard is not free. The raw document has nine numbered sections.

## Key facts (as of 2026-12-20)

| Item | Value |
|---|---|
| Latest published edition | **ISO/IEC 14882:2024**, 7th edition, October 2024 — "C++23" |
| How that was confirmed | The official ISO/IEC preview PDF (cover: "Seventh edition", "2024-10"), plus isocpp.org and open-std.org |
| Next edition | C++26, the 8th edition ("Ed 8") — **not published** |
| Latest working draft | N5070, 15 December 2026 |
| Size of the current draft | Clauses 1–33 + Annexes A–G |
| Body | ISO/IEC JTC 1/SC 22/WG 21 (WG21) |
| Access | The published standard is paid; drafts are free on open-std.org, GitHub (`cplusplus/draft`) and eel.is |

## C++26 status

| Date (2026) | Event |
|---|---|
| 23–28 March | Technical work completed at Croydon (finalisation vote 114–12–3) |
| 23 October | ISO DIS ballot on ISO/IEC DIS 14882 (Ed 8) closed — **disapproved** (12 of 20 in favour; 9 of 22 against), chiefly over contracts |
| 16–21 November | Búzios meeting; contracts retained; technical work "completed for a second time" on 21 November (vote 111–9–8) with P4451R2 and three other papers |
| Next | A second DIS approval ballot, then publication; no dates announced |

## Structure of the standard

| Clauses | Content |
|---|---|
| 1–4 | Scope, normative references, terms and definitions, general principles |
| 5–15 | Core language: lexical conventions, basics, expressions, statements, declarations, modules, classes, overloading, templates, exception handling, preprocessing |
| 16–33 | Library: introduction, language support, concepts, diagnostics, memory, metaprogramming, utilities, containers, iterators, ranges, algorithms, strings, text, numerics, time, I/O, concurrency, execution control |
| Annex A | Grammar summary (informative; accepts a superset of valid C++) |
| Annex B | Implementation quantities (informative in the current draft; normative before) |
| Annex C | Compatibility with C and earlier C++ |
| Annex D | Compatibility features (**normative**) |
| Annex E–G | UAX #31 identifiers; core undefined behaviour; ill-formed, no diagnostic required (F and G new in the current draft; E added in C++23) |

The library is part of the same document. Core clause numbers 1–15 are stable; library clause numbers have shifted in every recent edition. Cite the bracketed **stable names** (`[basic.def.odr]`, `[optional.observe]`), which exist to survive renumbering.

## How it is written

- **"Shall" prose** addressed to programs and implementations, over an abstract machine; the "as if" rule requires only observable behaviour to be preserved.
- **Defined terms**: well-formed, ill-formed, undefined behaviour, unspecified behaviour, implementation-defined behaviour, conditionally-supported, diagnostic message.
- **Diagnostics**: violating a diagnosable rule requires at least one diagnostic; "no diagnostic is required" rules (IFNDR) are catalogued in Annex G, undefined behaviour in Annex F.
- **Library elements**: each function is specified with a fixed vocabulary — Constraints, Mandates, Preconditions, Hardened preconditions, Effects, Postconditions, Returns, Throws, Complexity, Remarks and others. "Equivalent to" introduces normative code.
- **Grammar**: EBNF-style notation defined in 4.3.

## Editions

C++98 (1998), C++03 (2003), C++11 (2011), C++14 (2014), C++17 (2017), C++20 (2020), C++23 (ISO/IEC 14882:2024). The marketing name is the year the technical work finished; the ISO designation is the publication year.

## Related specifications

- **ISO/IEC 9899:2024** (C) is the primary normative reference; the C library is incorporated by reference.
- **ECMA-262, 3rd edition (1999)** is a normative reference (the basis of `std::regex`).
- **The ABI is not in the standard.** The Itanium C++ ABI and Microsoft's C++ ABI are separate de facto conventions.

## Related pages

- [Spec currency](../analyses/spec-currency.md) · [Spec comparison](../analyses/spec-comparison.md)
- [How specifications are written](../concepts/spec-writing-styles.md) · [Standardisation processes](../concepts/standardization-processes.md)
- [Standards documents](../entities/standards-documents.md) · [Specification bodies](../entities/specification-bodies.md)

## Sources

- [raw/cpp.md](../../raw/cpp.md) — §1.3 the split claim, §1.5 status, §3 structure, §4 notation, §5 editions, §6 related, §9 unverified.

## Unverified

- **The "2023 library split" into ISO/IEC 14882-1 and 14882-2.** Searched for; no evidence found. The evidence points the other way (a single standard, "Seventh edition", "DIS 14882 (Ed 8)", the library clauses in N5070).
- **DIS ballot close date.** 23 October 2026 (Train IT, antoniocortes.com, the P4433R1 title) vs 13 October 2026 (Wikipedia). The document uses 23 October.
- **Second ballot and publication dates** for C++26 are not announced.
- **The C++26 feature list** comes from cppreference and Wikipedia and may change in the second ballot.
- **ISO catalogue pages** (iso.org) returned HTTP 403 to every fetch.
- **Clause 33.2–33.5** were not retrieved; annex designations rest on eel.is alone.
