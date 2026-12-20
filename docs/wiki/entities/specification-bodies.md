---
title: Specification bodies
type: entity
summary: The committees and organisations that write the three specifications — Ecma TC39, ISO/IEC WG21 and Ecma TC49-TG2 — plus the host standards bodies around ECMAScript.
tags: [spec, governance, javascript, cpp, csharp]
sources: [raw/javascript.md, raw/cpp.md, raw/csharp.md, raw/comparison.md]
updated: 2026-12-20
---

# Specification bodies

Who writes the three specifications, and who supplies the standards around them.

## The three language committees

| Body | Language | What it is | How it works |
|---|---|---|---|
| **Ecma International TC39** | ECMAScript | "a group of JavaScript developers, implementers, academics, and more" | Meets every two months. A staged proposal process (0 to 4) with a champion for each proposal; stage 4 requires two compatible implementations passing [Test262](../concepts/test262-and-conformance-claims.md) acceptance tests, significant in-the-field experience, an integrated spec PR, and editor sign-off. Agendas and notes are public on GitHub. |
| **ISO/IEC JTC 1/SC 22/WG 21 (WG21)** | C++ | The C++ committee: "accredited experts from member nations of ISO/IEC JTC1/SC22", formed 1990–91 | About three plenary meetings a year. Study groups, then EWG/LEWG for design and CWG/LWG for wording, then plenary adoption into the working draft. ISO national bodies vote on the CD, DIS and FDIS ballots. |
| **Ecma TC49-TG2** | C# | The C# standard task group; began as TC39 TG2 in September 2000 | Works on the standard text in `dotnet/csharpstandard`. Microsoft's Language Design Team and Roslyn team drive the language itself through `dotnet/csharplang` and `dotnet/roslyn`. |

## Ecma International

Publishes ECMA-262, ECMA-402, ECMA-404, ECMA-414, ECMA-334 and ECMA-335. Its text copyright policy allows free download and copying for annotation, explanation, accessibility, translation and implementation in conforming products, with the notice included; the text "may not be modified in any way" except for translation or format changes. ECMA-262 carries a more permissive alternative notice.

## ISO/IEC JTC 1/SC 22

The parent of WG21 (C++) and WG14 (C). SC22's chair chooses among the options after a failed DIS ballot (a revised enquiry draft, a revised committee draft, or a technical specification), with the secretariat and the WG21 convenor. WG14 is the C committee; SG22 is the WG21/WG14 liaison group.

## Around ECMAScript: host and companion bodies

| Body | What it specifies | Relationship to ECMA-262 |
|---|---|---|
| **WHATWG** | HTML, DOM, Console, Fetch, Encoding, Web IDL | The host environment ECMA-262 itself cites. Timers, `console`, `fetch` and the DOM are defined here, not in ECMA-262. |
| **W3C WebAssembly Community Group** and its WASI Subgroup | WebAssembly and WASI | A separate specification; WASI is "being developed for eventual standardization" and is not a W3C Recommendation. |
| **Node.js** (OpenJS Foundation) | Server runtime APIs | Documentation, not a standard; an example of a host runtime. |

## Around C#: the CLI and .NET

- **Ecma TC49** also maintains **ECMA-335**, the Common Language Infrastructure (6th edition, June 2012; ISO/IEC 23271).
- **Microsoft** maintains the .NET runtime and Base Class Library, which are outside the C# specification, and Roslyn, the compiler that practically all C# code is built with.

## Related pages

- [Standardisation processes](../concepts/standardization-processes.md) — the ladders and gates each body uses.
- [Standards documents](standards-documents.md) — what each body has published.
- [Spec currency](../analyses/spec-currency.md) — what the processes have produced.
- [How specifications are written](../concepts/spec-writing-styles.md)

## Sources

- [raw/javascript.md §1.2, §2, §5.2, §6](../../raw/javascript.md) — TC39, Ecma, WHATWG and Node.js.
- [raw/cpp.md §1.2, §5.2, §6](../../raw/cpp.md) — WG21, its officers, the subgroup pipeline and ISO ballots.
- [raw/csharp.md §1.2, §5.2, §6](../../raw/csharp.md) — TC49-TG2, the three artefacts, ECMA-335.
- [raw/comparison.md §3](../../raw/comparison.md) — the side-by-side table.

## Unverified

- WG21's officer list is as of January 2026, from isocpp.org.
- The C# specification says nothing about whether a C# implementation must target the CLI; Annex C says it need not.
- The claim that ECMA-335 specifies the CLI memory model was not verified by fetching ECMA-335 text.
