---
title: Spec comparison
type: analysis
summary: The differences between the JavaScript, C++ and C# specifications that matter in practice — governance, writing style, citation, undefined behaviour, memory model, library boundary and access.
tags: [spec, javascript, cpp, csharp]
sources: [raw/comparison.md, raw/javascript.md, raw/cpp.md, raw/csharp.md]
updated: 2026-12-20
---

# Spec comparison

The condensed comparison of ECMA-262, ISO/IEC 14882 and ECMA-334. The full tables are in [the specification comparison source page](../sources/spec-comparison.md) (summarising [`raw/comparison.md`](../../raw/comparison.md)); [Spec currency](spec-currency.md) covers which edition is current.

## At a glance

| | JavaScript (ECMA-262) | C++ (ISO/IEC 14882) | C# (ECMA-334) |
|---|---|---|---|
| Latest published | 17th edition, June 2026 | 7th edition, October 2024 (C++23) | 7th edition, December 2023 (C# 7) |
| Body | Ecma TC39 | ISO/IEC WG21 | Ecma TC49-TG2 with Microsoft |
| Cadence | Annual (June) | About three years | Annual language release; irregular standard |
| Size | 29 clauses + Annexes A–F | 33 clauses + Annexes A–G (draft) | 24 chapters + Annexes A–E (draft) |
| Free normative text | Yes (HTML is normative) | No (drafts are free) | Yes (PDF) |
| Conformance suite | Test262 | None recorded `[unverified]` | None recorded `[unverified]` |

## Governance

| | JavaScript | C++ | C# |
|---|---|---|---|
| Proposals | `tc39/proposals`, champion-led | P-numbered papers on open-std.org | `dotnet/csharplang`, champion-led |
| Gate | Stage 4: two implementations passing Test262 | Plenary adoption, then ISO ballots | Shipped in Roslyn |
| Reference implementation | None named | None | Roslyn in practice |

ECMAScript and C++ are committee documents with a written gate. C# is implementation-led, which is why its standard is eight versions behind. See [Standardisation processes](../concepts/standardization-processes.md).

## How they are written

| | JavaScript | C++ | C# |
|---|---|---|---|
| Semantics style | Numbered algorithms, abstract operations, Completion Records | "Shall" prose over an abstract machine; library element vocabulary | Rules with compile-time diagnostics and worked examples |
| Requirement words | "must" | "shall" | "shall" / "shall not" |
| Undefined behaviour | Absent (early errors, thrown exceptions) | Central; Annex F catalogues it | Marginal (Annex B) |
| Behaviour left open | implementation-defined, implementation-approximated, host-defined | implementation-defined (documented), unspecified | implementation-defined, implementation-specific, unspecified, undefined |
| Optional parts | Normative Optional and Legacy clauses | Conditionally-supported constructs | Conditionally normative text |
| Grammar | Four families by punctuation; Annex A | EBNF; Annex A accepts a superset | ANTLR-style EBNF; Annex A |

See [How specifications are written](../concepts/spec-writing-styles.md).

## Citation

| | JavaScript | C++ | C# |
|---|---|---|---|
| Are numbers stable? | Yes, clauses 1–29 since ES2015 | Core clauses yes; library clauses renumbered every edition | No; chapters have been inserted |
| How to cite | Clause number + abstract operation name | Bracketed stable name (`[basic.def.odr]`) + paragraph | Edition + section number |

## Type systems, memory and concurrency

| | JavaScript | C++ | C# |
|---|---|---|---|
| Typing | Dynamic; seven language types; prototypes | Static; templates and concepts; value categories | Static, nominal; reference and value types; boxing |
| Concurrency | Agents and agent clusters; jobs and host job queues | Threads, atomics, mutexes (clause 32); execution library (33) | Not in the language spec beyond atomicity guarantees (§9.6) |
| Memory model | Clause 29, formal, for `SharedArrayBuffer` and `Atomics` | Abstract machine with observable behaviour; atomics in 32.5 (not walked through in the raw document) | None in the language spec; left to the platform |
| Memory management | GC implied; `WeakRef`, `FinalizationRegistry` | Deterministic lifetime; RAII; smart pointers | Automatic; `IDisposable`; unsafe code and pointers |
| Generics / metaprogramming | None in the language | Templates, concepts, `constexpr`, reflection (C++26) | Generics with constraints; no prescribed runtime representation |

## The library, and where each specification ends

| | JavaScript | C++ | C# |
|---|---|---|---|
| Library in the spec | Clauses 18–28: every standard built-in, specified algorithmically | Clauses 16–33 and Annex D: the whole standard library | Annex C: the minimal types the compiler needs |
| Library outside the spec | `Intl` (ECMA-402), JSON syntax (ECMA-404), DOM/HTML/timers/`console`/`fetch` (WHATWG), Node.js | The C standard library (by reference); the ABI (Itanium, Microsoft) | The .NET runtime and BCL; IL, metadata and assembly formats (ECMA-335) |
| Host concept | Explicit: hosts, host hooks, Annex D | Freestanding implementations | None; a runtime with the Annex C library is assumed |

"Does C# have X?" is often answered in the .NET BCL, which is not part of the C# specification at all.

## The link between two of the three

The C++ standard's normative references include **ECMA-262, 3rd edition (1999)**. The ECMAScript specification is a normative reference of the C++ standard, the basis of `std::regex`.

## Why this matters for converters

A JavaScript-to-C# or JavaScript-to-C++ converter cannot map the ECMAScript object model onto the target's types directly. It must carry a runtime that implements prototypes, property descriptors, internal slots, proxies, completion-record control flow, the job queue and the memory model. The converter documents describe how existing projects do this; [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) collects the recurring items.

## Related pages

- [Spec currency](spec-currency.md) · [Converter landscape](converter-landscape.md) · [Choosing a JavaScript converter](choosing-a-js-converter.md)
- [How specifications are written](../concepts/spec-writing-styles.md) · [Standardisation processes](../concepts/standardization-processes.md)
- [Standards documents](../entities/standards-documents.md) · [Specification bodies](../entities/specification-bodies.md)
- [Specification comparison (raw)](../sources/spec-comparison.md) — the full tables.

## Sources

- [raw/comparison.md](../../raw/comparison.md) — §2 at a glance, §3 governance, §4 structure, §5 writing, §6 type systems, §7 library, §8 conformance, §9 related standards, §11 summary.
- [raw/javascript.md](../../raw/javascript.md) · [raw/cpp.md](../../raw/cpp.md) · [raw/csharp.md](../../raw/csharp.md) — the underlying documents.

## Unverified

- No official conformance suite is recorded for C++ or C#; that none exists is general knowledge.
- The C++ memory model is not described, because the raw C++ document does not walk through it.
- The normative status of Annex A in the C# draft is not recorded.
- The remaining items are on [Spec currency](spec-currency.md).
