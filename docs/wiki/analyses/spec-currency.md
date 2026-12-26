---
title: Spec currency
type: analysis
summary: Which edition of each specification is current, what is pending, and how far each published document lags the language it describes.
tags: [spec, javascript, cpp, csharp]
sources: [raw/javascript.md, raw/cpp.md, raw/csharp.md, raw/comparison.md, raw/lifetime-management/javascript-lifetime-management.md, raw/lifetime-management/ecmascript-lifetime-semantics.md]
updated: 2026-12-26
---

# Spec currency

The three specifications are at very different points in their cycles. This page is the single place to check "what is the current edition" and "what is about to change".

## The current edition of each

| | ECMAScript | C++ | C# |
|---|---|---|---|
| Latest published | 17th edition, June 2026 (ECMAScript 2026) | ISO/IEC 14882:2024, 7th edition, October 2024 (C++23) | ECMA-334 7th edition, December 2023 (C# 7) |
| Latest shipped language | ECMAScript 2026 | C++23 | C# 15, November 2026 (.NET 11) |
| Working draft | 2027 edition, dated 17 December 2026 | N5070, 15 December 2026 | "Early alpha draft of C# 14" on Microsoft Learn |
| Gap between standard and language | None | None in practice | Eight versions |
| What is pending | The 2027 edition | C++26: second DIS ballot and publication | ECMA-334 8th edition |
| Access to the normative text | Free HTML and PDF | Paid; drafts free | Free PDF; draft free |

## ECMAScript: the published edition is the language

The 17th edition (June 2026) is current, and the living draft is the 2027 edition in progress. A feature cannot reach TC39 stage 4 without two compatible implementations passing its Test262 acceptance tests, so the published spec is effectively the reference.

In the 2027 draft but not in the published edition: Temporal, Explicit Resource Management, `Atomics.pause`, joint iteration, iterator chunking, `Iterator` includes and join, dynamic code brand checks.

## C++: C++26 is not published

The timeline, all 2026:

| Date | Event |
|---|---|
| 23–28 March | Technical work on C++26 completed at Croydon (finalisation vote 114–12–3) |
| 1 June | N5050, listed by cppreference as the C++26 "final draft" |
| 23 October | ISO DIS ballot on ISO/IEC DIS 14882 (Ed 8) closed — **disapproved**: 12 of 20 in favour (two-thirds needed), 9 of 22 against (25% allowed). The dominant objection was contracts. |
| 16–21 November | Búzios meeting. A poll to remove contracts did not reach consensus. On 21 November WG21 "completed technical work on C++26 for a second time" (111–9–8), adding P4451R2 (an always-enforced contract label) and three other papers (P4466R2, P4453R1, P3861R1). |
| 15 December | N5070, the latest working draft |
| Next | A second DIS approval ballot, then publication; no dates announced |

Until that happens, ISO/IEC 14882:2024 (C++23) is the standard. Any C++26 feature list is provisional; the headline features in [the C++ source page](../sources/cpp-standard.md) come from cppreference and Wikipedia, not from the ballot documents.

## C#: the standard is eight versions behind

| Artefact | Version | Date |
|---|---|---|
| Shipped language | C# 15 | November 2026, with .NET 11 (released 2026-11-10) |
| Previous release | C# 14 | November 2025, with .NET 10 (LTS) |
| Public draft | C# 14 alpha | Page updated 2026-12-15 |
| Published standard | C# 7 | December 2023 |

There is no Ecma standard for C# 8 through C# 15. Those features exist as Microsoft "feature specifications" and `dotnet/csharplang` proposals. Microsoft states that the committee "fell behind the current implementation".

C# 15's features: collection expression arguments, union types, closed hierarchies, extension indexers, labeled `break`/`continue`, non-virtual static interface members on older runtimes, and a memory-safety preview. No C# 16 preview exists.

## Why the three differ

See [Standardisation processes](../concepts/standardization-processes.md). In short: ECMAScript has a test-suite gate before a feature enters the spec, C++ has an ISO ballot after the committee finishes, and C# ships in Roslyn first and standardises later.

## What to re-check, and when

| Item | Why it goes stale |
|---|---|
| C++26 status | The second DIS ballot and publication can happen at any time; the raw documents say "in the near future" |
| The C++26 feature list | Subject to the second ballot |
| ECMA-334 8th edition | Not on Ecma's site as of 2026-12-20; Microsoft says "finalizing version 8" |
| ECMAScript 2027 | Temporal and Explicit Resource Management are expected in the 2027 edition |
| C# 16 | Only planning discussions exist |

The refresh workflow for any of these is in [SCHEMA.md](../../SCHEMA.md) §7.3: write a new raw document, then update this page with a dated "Update" note.

### Update (2026-12-26): ECMAScript items

The lifetime series read the state of several ECMA-262 items on 2026-12-26.

| Item | State on 2026-12-26 |
|---|---|
| Explicit Resource Management | TC39 recorded Stage 4 on 19 May 2026 and the specification text was merged on 24 June 2026. The feature is absent from ECMAScript 2026 and is listed for publication in 2027, as the table above expects. Issue tc39/ecma262 #4039 (disposers are not run for modules with top-level await) was open |
| The `WeakRef` kept-alive rule | Pull request tc39/ecma262 #3974, opened 2026-09-13, would make the kept-alive list track `WeakRef` objects instead of their targets; open and unmerged |
| Proper tail calls | Pull request tc39/ecma262 #3957, which would make them optional, has been open since August 2026 |
| `DataView.prototype.byteLength` on a detached buffer | Throws in ES2026; returns +0 in the ES2027 draft after a change merged on 2026-10-31 (tc39/ecma262 #3972) |

Source: [JavaScript lifetime management for compilers](../sources/javascript-lifetime-management.md).

## Related pages

- [JavaScript lifetime management for compilers](../sources/javascript-lifetime-management.md) — the ECMA-262 items that bear on object lifetime, as of 2026-12-26.
- [Spec comparison](spec-comparison.md) · [Choosing a JavaScript converter](choosing-a-js-converter.md)
- [Standardisation processes](../concepts/standardization-processes.md) · [Standards documents](../entities/standards-documents.md) · [Specification bodies](../entities/specification-bodies.md)
- Source pages: [ECMAScript](../sources/ecmascript-spec.md) · [C++](../sources/cpp-standard.md) · [C#](../sources/csharp-spec.md)

## Sources

- [raw/javascript.md §1.3, §5.3–5.4](../../raw/javascript.md) — editions, living draft, 2026 and 2027 features.
- [raw/cpp.md §1.5, §5.1, §5.3](../../raw/cpp.md) — the C++26 timeline and editions.
- [raw/csharp.md status table, §5.1, §5.4–5.7](../../raw/csharp.md) — C# versions and the standard's lag.
- [raw/comparison.md §2](../../raw/comparison.md) — the at-a-glance table.
- [raw/lifetime-management/javascript-lifetime-management.md](../../raw/lifetime-management/javascript-lifetime-management.md) — section "ECMA-262 sets a floor on what stays alive and no ceiling on what is kept"; [raw/lifetime-management/ecmascript-lifetime-semantics.md §1, §3, §5, §6](../../raw/lifetime-management/ecmascript-lifetime-semantics.md) — the kept-alive pull request, Explicit Resource Management, the `DataView` change and proper tail calls (the 2026-12-26 update).

## Unverified

- **C++ DIS ballot close date**: 23 October 2026 (Train IT, antoniocortes.com, P4433R1 title) vs 13 October 2026 (Wikipedia). The documents use 23 October.
- **C++26 second-ballot and publication dates**: not announced.
- **C++26 feature list**: from cppreference and Wikipedia; ballot-dependent.
- **ECMA-334 8th edition**: its C# version and publication date are unconfirmed.
- **ECMAScript publication month**: the process document says July approval; editions are dated June.
- **ISO catalogue pages** could not be fetched (HTTP 403).
- **TC39 outcomes for tc39/ecma262 #3974 and #3957** at the meeting of 29 September to 1 October 2026 could not be verified; the meeting notes were not published on 2026-12-26.
