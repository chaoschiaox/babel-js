---
title: Research index (original)
type: source
summary: The original one-page index of the twelve research documents, with the one-line finding for each and the corrections applied during review.
tags: [spec, converters]
sources: [raw/README.md]
updated: 2026-12-20
---

# Research index (original)

The README written for the research directory when it was first produced (then `docs/research`, now `docs/raw`). It is the shortest complete summary of the whole project and the best single raw page to read first.

## What it contains

- **A table of the documents**, each with a one-line finding: the current edition of each specification, and for each converter target the number of entries, the best source-to-source option and what dominates in practice.
- **The finding common to all seven converter documents**: no maintained, general-purpose tool translates modern JavaScript into idiomatic source in any surveyed target language. What exists falls into three groups — embedded engines and bindings, AOT compilers that ship a runtime, and subset transpilers.
- **How to read the research**: every document lists its sources; conformance and benchmark figures are project claims; each document ends with an "Unverified" section.
- **Three corrections applied during review**:
  - QuickJS is described as supporting ES2025 (per bellard.org/quickjs), not ES2020.
  - C++26 is not published, and its ballot history is recorded.
  - The ISO/IEC 14882-1/-2 library split is marked unverified.
- **What was not done**: nothing committed to git, nothing built or benchmarked, and ISO catalogue pages could not be fetched.

## Why it is kept

The wiki reorganises the research by concept and entity; this page preserves the original flat view. When a wiki page and this index disagree, check the raw document the index cites.

## Related pages

- [Overview](../overview.md) — the wiki's own synthesis.
- [Converter landscape](../analyses/converter-landscape.md) — the converter table, expanded.
- [Spec currency](../analyses/spec-currency.md) — the edition facts, expanded.

## Sources

- [raw/README.md](../../raw/README.md) — the whole document.

## Unverified

- None of its own. It relays the unverified items of the documents it indexes.
