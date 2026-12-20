---
title: Standards documents
type: entity
summary: The published standards, drafts and companion specifications for the three languages and for WebAssembly, with their status as of 20 December 2026.
tags: [spec, javascript, cpp, csharp, wasm]
sources: [raw/javascript.md, raw/cpp.md, raw/csharp.md, raw/comparison.md, raw/converters/js-to-wasm.md]
updated: 2026-12-20
---

# Standards documents

Every normative document the research mentions, with its status as fetched on 20 December 2026. The language specifications are summarised on their own source pages; this page is the map.

## ECMAScript family (Ecma International)

| Document | Subject | Status (2026-12-20) |
|---|---|---|
| **ECMA-262** | ECMAScript language | 17th edition, June 2026 (ECMAScript 2026); HTML is the normative copy; living draft is the 2027 edition |
| **ECMA-402** | Internationalization API (`Intl`) | 13th edition, June 2026; living draft is the 14th edition |
| **ECMA-404** | JSON syntax | 3rd edition, December 2026 (syntax only; the `JSON` object is in ECMA-262 clause 25.5) |
| **ECMA-414** | ECMAScript Specification Suite | 3rd edition, December 2017 (ISO/IEC 22275) |
| ISO/IEC 16262 | ECMAScript (ISO equivalent) | Covers the 1st to 5.1 editions; later editions are Ecma-only |

## C++ (ISO/IEC)

| Document | Subject | Status (2026-12-20) |
|---|---|---|
| **ISO/IEC 14882:2024** | C++ language and library | 7th edition, October 2024 ("C++23"); the latest published edition; paid |
| ISO/IEC DIS 14882 (Ed 8) | C++26 | First DIS ballot disapproved 23 October 2026; second ballot pending; not published |
| N5070 | C++ working draft | 15 December 2026; free on open-std.org |
| ISO/IEC 9899:2024 | C | 5th edition (C23); the primary normative reference of the C++ standard |
| ISO/IEC TS 19568 | C++ Extensions for Library Fundamentals | Editions 2015, 2017, 2024; a Technical Specification, not a split of 14882 |
| Itanium C++ ABI; Microsoft C++ ABI | Binary interface | Not part of ISO/IEC 14882; de facto conventions |

## C# and the CLI (Ecma International, ISO/IEC)

| Document | Subject | Status (2026-12-20) |
|---|---|---|
| **ECMA-334** | C# language | 7th edition, December 2023 (C# 7); the latest published edition; free PDF |
| ECMA-334 8th edition | C# language | Not listed on Ecma's site; Microsoft says the committee is "finalizing version 8"; the draft foreword says it "replaces ECMA-334:2026" |
| `dotnet/csharpstandard` draft | C# language | "Early alpha draft of C# 14" on Microsoft Learn; default branch `draft-v8`; CC-BY-4.0 |
| **ECMA-335** | Common Language Infrastructure | 6th edition, June 2012; Partitions I–VI |
| ISO/IEC 23271:2012 | CLI | Normative reference of the C# draft; Annex C.2 incorporates its library types by reference |
| ISO/IEC 23270 | C# | 2003, 2006, 2018 editions (C# 1, 2, 5) |
| ISO/IEC 20619:2023 | C# | Includes the 7th edition of ECMA-334 by reference |

## WebAssembly (W3C and the WebAssembly Community Group)

| Document | Subject | Status (2026-12-20) |
|---|---|---|
| WebAssembly Core 1.0 | Core specification | W3C Recommendation, 5 December 2019; the only W3C "Standard" |
| WebAssembly Core 2.0 | Core specification | W3C Candidate Recommendation Draft, 16 June 2025 |
| WebAssembly Core 3.0 | Core specification | Living spec "Release 3.0 (2026-12-11)"; listed in the W3C TR index as Candidate Standard |
| WebAssembly JavaScript Interface | JS API | `wasm-js-api-2`, Candidate Recommendation Draft, 11 December 2026 |
| WASI 0.1 / 0.2 / 0.3 | System interface | Previews; 0.3.3 released 8 December 2026; not a W3C Recommendation |
| Component Model | Component linking and WIT | Listed as a Phase 1 proposal on the tracker, although WASI previews ship on it |

## Normative references that cross the three languages

- The **C++ standard** cites **ECMA-262, 3rd edition (1999)** — the ECMAScript specification is a normative reference of the C++ standard (the basis of `std::regex`).
- **ECMA-262** cites IEEE 754-2019, The Unicode Standard, ISO/IEC 10646, ECMA-402 and ECMA-404.
- **ISO/IEC 14882** cites ISO/IEC 9899:2024, POSIX, ISO/IEC 60559, ISO 80000-2, ISO/IEC 2382, ECMA-262 and Unicode 15.1.
- **ECMA-334** cites ISO/IEC 23271:2012, ISO 80000-2, ISO/IEC 2382, ISO/IEC 60559:2020 and The Unicode Standard.

## Related pages

- [Specification bodies](specification-bodies.md) · [Standardisation processes](../concepts/standardization-processes.md)
- [Spec currency](../analyses/spec-currency.md) · [Spec comparison](../analyses/spec-comparison.md)
- Source pages: [ECMAScript](../sources/ecmascript-spec.md) · [C++](../sources/cpp-standard.md) · [C#](../sources/csharp-spec.md) · [WebAssembly](../sources/js-to-wasm.md)

## Sources

- [raw/javascript.md §1.3, §2, §6](../../raw/javascript.md) — the ECMAScript family.
- [raw/cpp.md §1.3–1.5, §2, §5.1, §6](../../raw/cpp.md) — ISO/IEC 14882, the C standard, TS 19568, the ABIs.
- [raw/csharp.md §1.2, §2, §5.6, §6](../../raw/csharp.md) — ECMA-334, ECMA-335, the ISO equivalents.
- [raw/converters/js-to-wasm.md §4](../../raw/converters/js-to-wasm.md) — Wasm and WASI statuses.
- [raw/comparison.md §9](../../raw/comparison.md) — the side-by-side table.

## Unverified

- iso.org returns HTTP 403 to automated fetches; C++ edition facts come from isocpp.org, open-std.org, cppreference and the official ISO/IEC preview PDF.
- The C++26 second-ballot and publication dates are not announced.
- The ECMA-334 8th edition's C# version and publication date are unconfirmed.
- Whether Wasm 3.0 is a formal W3C Recommendation was not confirmed.
