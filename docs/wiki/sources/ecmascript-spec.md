---
title: ECMAScript specification (ECMA-262)
type: source
summary: Structure, notation, editions and boundaries of ECMA-262; the current edition is the 17th (June 2026) and the living draft is the 2027 edition.
tags: [spec, javascript]
sources: [raw/javascript.md]
updated: 2026-12-20
---

# ECMAScript specification (ECMA-262)

A structure and reading guide for ECMA-262, the specification behind JavaScript. The raw document has eight numbered sections and an unverified list.

## Key facts (as of 2026-12-20)

| Item | Value |
|---|---|
| Latest published edition | 17th edition, June 2026 — **ECMAScript 2026** |
| Normative copy | The HTML at `262.ecma-international.org/17.0/`; a free PDF also exists |
| Living draft | "ECMAScript® 2027 Language Specification", "Draft ECMA-262 / December 17, 2026", 18th edition, at `tc39.es/ecma262/` |
| Size | Introduction + clauses 1–29 + Annexes A–F + Bibliography, Colophon, Copyright & Software License |
| Body | Ecma International TC39 |
| Cadence | Annual; editions are dated June |
| Conformance suite | [Test262](../concepts/test262-and-conformance-claims.md) |
| Licence | Permissive: copy, modify and redistribute with notice; software parts under BSD |

## Structure of the specification

| Clauses | Content |
|---|---|
| 1–4 | Scope, conformance, normative references, overview (hosts and implementations) |
| 5 | Notational conventions: grammars and algorithm conventions |
| 6–8 | Data types and values, abstract operations, syntax-directed operations |
| 9–10 | Execution contexts, realms, jobs, agents; ordinary and exotic objects |
| 11–17 | The language: source text, lexical grammar, expressions, statements, functions and classes, scripts and modules, errors |
| 18–28 | The standard library: the global object and every built-in (`Object`, `Array`, `String`, `RegExp`, `Promise`, `Proxy`, typed arrays, `Atomics`, `JSON`, …) |
| 29 | Memory model for `SharedArrayBuffer` and `Atomics` |
| Annex A | Grammar summary (informative) |
| Annex B | Additional features for web browsers (**normative**) |
| Annex C–F | Strict mode, host layering points, corrections, incompatibilities (informative) |

## How it is written

- **Algorithms.** Behaviour is defined by numbered steps, organised as named abstract operations (`ToBoolean`, `OrdinaryGet`) and syntax-directed operations labelled RS (runtime semantics) or SS (static semantics).
- **Completion Records.** Control flow is explicit: a record carries `[[Type]]`, `[[Value]]` and `[[Target]]`; `?` propagates an abrupt completion, `!` asserts a normal one.
- **Grammars.** Four families distinguished by punctuation: `::` lexical and RegExp, `:` syntactic, `:::` numeric string.
- **Specification-only machinery.** Internal slots and methods (`[[Prototype]]`, `[[Get]]`), well-known intrinsics (`%Array.prototype%`), and specification types (List, Record, Property Descriptor, Environment Record, …).
- **Conformance vocabulary.** "Normative Optional" and "Legacy" clauses, and the distinction between implementation-defined, implementation-approximated and host-defined behaviour.

## Editions and evolution

- **TC39 stages** 0, 1, 2, 2.7, 3, 4. Stage 4 requires two compatible implementations passing the Test262 acceptance tests, field experience, merged spec text and editor sign-off.
- **ECMAScript 2026** (17th edition): `Math.sumPrecise`, `Iterator.concat`, `Array.fromAsync`, `Error.isError`, `Map`/`WeakMap` `getOrInsert`/`getOrInsertComputed`, `Uint8Array` base64/hex methods, `JSON.parse` reviver source access and `JSON.rawJSON`.
- **ECMAScript 2025**: iterator helpers, `Set` methods, JSON modules and import attributes, `RegExp.escape`, RegExp modifiers, `Promise.try`, `Float16Array`.
- **In the 2027 draft, not in the published edition**: Temporal, Explicit Resource Management, `Atomics.pause`, joint iteration, iterator chunking, `Iterator` includes and join, dynamic code brand checks.
- **History**: 1st edition 1997; 4th reserved but never published; 5th 2009; 5.1 2011; 6th (ES2015) 2015; annual since.

## Where the language ends

ECMA-262 defines the language, its built-ins, its execution model and its memory model, plus the hooks a host uses to supply everything else. Not in it: `Intl` (ECMA-402), JSON syntax (ECMA-404), the DOM, HTML, timers, `console`, `fetch` and encodings (WHATWG), and Node.js APIs.

## Related pages

- [Spec currency](../analyses/spec-currency.md) · [Spec comparison](../analyses/spec-comparison.md)
- [How specifications are written](../concepts/spec-writing-styles.md) · [Standardisation processes](../concepts/standardization-processes.md)
- [Standards documents](../entities/standards-documents.md) · [Specification bodies](../entities/specification-bodies.md)
- [JavaScript lifetime management for compilers](javascript-lifetime-management.md) — what ECMA-262 says about object lifetime, weak references and explicit resource management, as of 2026-12-26.

## Sources

- [raw/javascript.md](../../raw/javascript.md) — §1 status, §3 structure, §4 notation, §5 editions, §6 boundaries, "Unverified".

## Unverified

- **June vs July.** The TC39 process document describes General Assembly approval in July; published editions are dated June.
- **"Editor's draft".** The process document does not use the term; it says "Candidate Draft" and "editor group".
- **Cover titles** of the 1st–5th editions were not fetched.
- **Trademark.** "JavaScript" as a trademark of Oracle rests on Wikipedia.
