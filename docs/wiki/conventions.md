---
title: Conventions
type: meta
summary: How wiki pages cite the raw documents, label project claims and unverified items, and stay inside the snapshot date.
tags: [governance]
sources: [SCHEMA.md]
updated: 2026-12-26
---

# Conventions

The rules in [SCHEMA.md](../SCHEMA.md) apply to every page. This page explains how to apply them in practice. It is the place to look when you are about to write a sentence that states a fact.

## Three kinds of statement

The raw research mixes three kinds of statement, and the wiki keeps them apart.

| Kind | Example | How to write it |
|---|---|---|
| **Verified fact** | "The latest published ECMA-262 edition is the 17th, June 2026." | State it plainly, and cite the raw section. |
| **Project claim** | "Jint reports 99.9% (102,585 / 102,692) on its pinned test262 corpus." | Attribute it: "Jint reports…", "the project's README claims…". Never state a conformance or benchmark figure as a measured result. |
| **Unverified** | "The C++ library was split into ISO/IEC 14882-1 and 14882-2." | Mark it `[unverified]` and put it in the page's "Unverified" section with what was searched and what was found. |

Two labels are used in the raw documents and must be carried over as-is:

- **`[unverified]`** — the researcher looked and could not confirm it.
- **`[inference]`** — the researcher's reasoning from sources, not a source's own statement.

## What counts as a project claim

- test262 and ECMA-402 conformance percentages, pass counts and totals;
- benchmark tables and speed comparisons (for example "2.7× slower than C QuickJS");
- "supports ES2026", "full ECMAScript compatibility", "production-ready";
- "used in production by …";
- npm, PyPI or crate download counts.

No test suite was run and no project was built for this research. A wiki page must never imply otherwise.

## The snapshot date

Everything is as of **20 December 2026**, except what comes from the lifetime-management series (`raw/lifetime-management/`), which is as of **26 December 2026**. Write status in the frame of its source:

- Good: "Active as of 2026-12-20 (latest commit 2026-12-16)."
- Bad: "Active." — it will be read as current and is not.

Release dates, version numbers and "dormant" labels are the facts most likely to go stale first. The project's latest release is in the raw landscape table; the wiki page names the project and points there rather than copying every field.

## Citing

- Cite the raw document and its section: `[raw/cpp.md §1.5](../raw/cpp.md)`.
- Cite a wiki page when the fact is a synthesis: `[Spec currency](analyses/spec-currency.md)`.
- One citation per claim or per row is enough; do not cite the same document after every sentence.
- When two raw documents give different figures for the same thing, cite both and say which is which.

## Numbers and names

- Copy numbers exactly, including the denominator: "46,708 / 48,241", not "about 97%".
- Keep project names as the raw documents spell them: `quickjs-ng`, `QuickJS`, `QuickJS-NG`, `shermes`, `JROC (formerly js2il)`.
- Keep standard designations exact: `ISO/IEC 14882:2024`, `ECMA-262, 17th edition`, `ECMA-334 7th edition`.

## What not to do

- Do not state an unverified claim as fact, even when a secondary source says it confidently.
- Do not add facts from your own memory. If you know something the raw documents do not contain, put it in "Unverified" as a lead to check, not in the body.
- Do not merge two projects' figures into one sentence that hides which is which.
- Do not drop a caveat because the sentence reads better without it.

## Sources

- [SCHEMA.md](../SCHEMA.md) — the authoritative rules; this page is a practical guide to them.

## Unverified

- None. This page describes method, not facts about the research.
