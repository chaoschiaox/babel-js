---
title: Standardisation processes
type: concept
summary: How TC39, WG21 and the C# language design team turn a proposal into a standard, and where the gates are — Test262 at stage 4, ISO ballots, and for C# the shipped compiler.
tags: [spec, governance, javascript, cpp, csharp, conformance]
sources: [raw/javascript.md, raw/cpp.md, raw/csharp.md, raw/comparison.md]
updated: 2026-12-20
---

# Standardisation processes

The three languages are standardised by different bodies, with different ladders and different gates. The practical consequence is how current each specification is (see [Spec currency](../analyses/spec-currency.md)).

## At a glance

| | ECMAScript | C++ | C# |
|---|---|---|---|
| Body | Ecma International TC39 | ISO/IEC JTC 1/SC 22/WG 21 (WG21) | Ecma TC49-TG2, with Microsoft as the implementing partner |
| Proposals live in | `tc39/proposals` on GitHub; each has a champion | P-numbered papers on open-std.org, revised R0, R1, … | `dotnet/csharplang` proposals; a Language Design Team member must champion |
| Decisions | TC39 plenary, every two months | WG21 plenary, about three meetings a year; EWG/LEWG for design, CWG/LWG for wording | Language Design Meetings; notes in `csharplang/meetings/` |
| Ladder | Stages 0, 1, 2, 2.7, 3, 4 | Study group → design group → wording group → plenary → working draft → ISO ballot | Discussion → proposal → LDM approval → milestone → Roslyn implementation → release |
| Gate before standardisation | Stage 4 | Plenary adoption into the working draft, then national-body ballots | Shipped in Roslyn; folded into the standard text years later |
| Formal approval | Ecma General Assembly | ISO ballots: CD, DIS, FDIS | Ecma General Assembly |
| Reference implementation | None named | None | Roslyn in practice; the spec names none |

## ECMAScript: the TC39 stages

| Stage | Name | Entry criteria (summarised) |
|---|---|---|
| 0 | Ideation and exploration | None; assigned by authors |
| 1 | Designing a solution | A champion, a problem statement, the shape of a solution, a public repository |
| 2 | Refining the solution | A preferred solution or solution space, a proposal with API and syntax, initial spec text, reviewers |
| 2.7 | Testing and validation | Complete spec text, reviewer and editor sign-off, Test262 tests submitted |
| 3 | Gaining implementation experience | Sufficient testing and pre-implementation experience |
| 4 | Integration into the draft | Two compatible implementations passing the Test262 acceptance tests, significant field experience, merged spec text, editor sign-off |

The annual cycle: a Candidate Draft on 1 February, a 60-day royalty-free opt-out period, incorporation of stage 4 proposals at the March meeting, General Assembly approval (the process document says July; editions are dated June).

## C++: WG21 and ISO ballots

WG21 works as a three-stage pipeline of subgroups: study groups, then EWG (core language evolution) and LEWG (library evolution) for design, then CWG and LWG for wording. Plenary adopts changes into the working draft. Formal standardisation is inside ISO: national bodies vote on Committee Drafts and the Draft International Standard.

A DIS needs at least two-thirds of voting P-members in favour and no more than one quarter of all votes cast negative. C++26 is the first C++ DIS to fail: on 23 October 2026 it was disapproved (12 of 20 in favour; 9 of 22 against). After a failed DIS, ISO's options are a revised enquiry draft with an 8-week vote, a revised committee draft, a technical specification, or cancellation; the SC22 chair chooses among the first three. WG21 chose to revise and reship: technical work was "completed for a second time" on 21 November 2026 (111–9–8), and a second DIS approval ballot is pending.

## C#: implementation-led

1. An idea is raised as a GitHub Discussion and proceeds only if a Language Design Team member champions it.
2. The champion brings a proposal to a Language Design Meeting; notes are published.
3. Approved issues get a milestone (Working Set, Backlog, a numbered version).
4. The feature is implemented in Roslyn and ships in a C# release; its proposal moves to the release folder.
5. When ECMA-334 incorporates the feature, the issue is closed.

Because the gate is "shipped in Roslyn", the language is always ahead of the standard. Microsoft says plainly that the committee "fell behind the current implementation".

## The key structural difference

ECMAScript and C++ are committee-driven with a written gate: the spec text and a test suite (ECMAScript) or a ballot (C++) decide. C# is implementation-driven: Roslyn ships first, a feature specification documents it, and the standard catches up years later.

## Related pages

- [Spec currency](../analyses/spec-currency.md) — what each process has produced so far.
- [Specification bodies](../entities/specification-bodies.md) · [Standards documents](../entities/standards-documents.md)
- [Test262 and conformance claims](test262-and-conformance-claims.md) — the gate that makes ECMAScript different.

## Sources

- [raw/javascript.md §5.2–5.3](../../raw/javascript.md) — TC39 stages and the annual cycle.
- [raw/cpp.md §5.2](../../raw/cpp.md) — WG21 structure, the proposal pipeline, ISO ballots and the failed C++26 DIS.
- [raw/csharp.md §1.2, §5.2](../../raw/csharp.md) — the three artefacts and how C# evolves.
- [raw/comparison.md §3](../../raw/comparison.md) — the side-by-side table.

## Unverified

- ECMAScript's June-versus-July publication date is unresolved in the raw document.
- C++: the second-ballot and publication dates for C++26 are not announced.
- C#: the C# version and publication date of the ECMA-334 8th edition are unconfirmed.
