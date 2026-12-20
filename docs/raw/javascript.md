# The ECMAScript Specification (ECMA-262): A Structure and Reading Guide

> **Status verified against live sources on 20 December 2026.**
>
> - **Latest published edition:** ECMAScript 2026 — ECMA-262, **17th edition, June 2026** (published; confirmed on ecma-international.org and in the 17.0 HTML, whose header reads "17th edition, June 2026").
> - **Living draft:** `tc39.es/ecma262` currently serves the **ECMAScript 2027 Language Specification**, header "Draft ECMA-262 / December 17, 2026" (the draft calls itself the eighteenth edition).
> - Everything below was checked against the fetched pages listed in [Sources](#8-sources). Anything not confirmed is marked `[unverified]` and collected in [Unverified / could not confirm](#unverified--could-not-confirm).

---

## 1. Overview

### 1.1 What ECMAScript is

ECMA-262 is the standard that defines the **ECMAScript** programming language. Clause 1 (Scope) of the current edition reads, in full: "This Standard defines the ECMAScript 2026 general-purpose programming language." The document's title page and running header read **"ECMAScript® 2026 Language Specification"**, and the Ecma International catalogue entry describes it as "17th edition, June 2026" [S1, S2].

The standard is published by **Ecma International** (Geneva) and is developed by **Ecma Technical Committee 39 (TC39)**. The TC39 home page describes the committee as "a group of JavaScript developers, implementers, academics, and more" who collaborate with the community to maintain and evolve JavaScript; it says TC39 develops the ECMAScript specification on GitHub, meets every two months to discuss proposals, and follows a six-stage process (stages 0, 1, 2, 2.7, 3, 4) [S5, S4].

The spec's own Introduction traces the history: development of the ECMAScript Language Specification started in November 1996; the first edition was adopted by the Ecma General Assembly of June 1997; it was approved as ISO/IEC 16262 in April 1998; the third edition was published as ISO/IEC 16262:2002; edition 5.1 is the same text as ISO/IEC 16262:2011; and ECMAScript 2016 was the first edition released under TC39's yearly release cadence and open development process on GitHub [S2].

### 1.2 JavaScript vs. ECMAScript

- **ECMAScript is the specification; JavaScript is the name of the language as implemented** in web browsers and other runtimes. The spec's Introduction says ECMAScript is "based on several originating technologies", the best known being JavaScript (Netscape) and JScript (Microsoft), and that "the language was invented by Brendan Eich at Netscape" and first appeared in Navigator 2.0 [S2].
- ECMA-262 itself names the language it specifies **ECMAScript** and does not define the name "JavaScript". Wikipedia's JavaScript article states: "JavaScript" is a trademark of Oracle Corporation in the United States (issued to Sun in 1997 and transferred to Oracle in 2009) [S17] — `[unverified]` beyond Wikipedia; no primary trademark record was fetched.
- Wikipedia's ECMAScript article summarises the division of labour: ECMA-262 "only specifies language syntax and the semantics of the core application programming interface (API)" [S16]. Host environments (browsers, Node.js, etc.) supply everything else — see [Section 6](#6-related-specifications-and-where-the-language-ends).
- The spec's own clause 4.1 ("Web Scripting") notes that each web browser and server that supports ECMAScript "supplies its own host environment", completing the ECMAScript execution environment [S2].

### 1.3 Publication status as of 20 December 2026

| Document | Status | Edition / date | Where |
|---|---|---|---|
| **ECMA-262** (ECMAScript) | **Published (current)** | ECMAScript 2026, 17th edition, June 2026 | HTML: `262.ecma-international.org/17.0/index.html`; PDF on ecma-international.org [S1, S2] |
| ECMA-262 living draft | Draft (in development) | "ECMAScript® 2027 Language Specification", "Draft ECMA-262 / December 17, 2026", 18th edition | `tc39.es/ecma262/` [S3] |
| **ECMA-402** (Intl API) | Published (current) | ECMAScript 2026 Internationalization API Specification, 13th edition, June 2026 | `402.ecma-international.org/13.0/index.html` [S11] |
| ECMA-402 living draft | Draft | "ECMAScript® 2027 Internationalization API Specification", "Draft ECMA-402 / December 19, 2026", ECMA-402 14th edition | `tc39.es/ecma402/` [S12] |
| **ECMA-404** (JSON) | Published (current) | "The JSON data interchange syntax", 3rd edition, December 2026 | ecma-international.org [S14] |

The Ecma International ECMA-262 page says of the 17th edition that "the normative copy is the HTML version", and points to the latest drafts at `https://tc39.es/ecma262/` [S1]. The bare URL `https://262.ecma-international.org/` also serves the ECMAScript 2026 specification [S20].

### 1.4 Licence

The back matter of the 17th edition ("Copyright & Software License") carries an **"ALTERNATIVE COPYRIGHT NOTICE AND COPYRIGHT LICENSE"**, © 2026 Ecma International. Its terms, as printed in the spec [S2]:

- Permission is granted to copy, modify, prepare derivative works of, and distribute the work, with or without modification, "for any purpose and without fee or royalty", provided that:
  (i) the full copyright notice and licence text is included on all copies or portions,
  (ii) any pre-existing intellectual-property notices are kept, and
  (iii) modifications are noted (the notice gives sample wording crediting the source, e.g. "This document includes material copied from or derived from ECMAScript® 2026 Language Specification" plus "Copyright © Ecma International.").
- The document is provided "AS IS" without warranties; the names and trademarks of the copyright holders may not be used in advertising or publicity without prior written permission.
- **Software contained in the document is licensed under the BSD License** (the three-clause text is reproduced in the same section).

The source text of the living draft is maintained in the `tc39/ecma262` GitHub repository; the Colophon says the specification is authored on GitHub in **Ecmarkup** (with Grammarkdown for syntax and Ecmarkdown for algorithm steps; PDF renderings are produced via PrinceXML) [S2, S7].

---

## 2. Where to find it

All URLs below were fetched, or checked for an HTTP 200 response, on 20 December 2026.

| Resource | URL | Notes |
|---|---|---|
| ECMA-262 catalogue page | https://ecma-international.org/publications-and-standards/standards/ecma-262/ | Current edition, full list of editions with PDF/HTML links, "latest drafts" pointer [S1] |
| **ECMAScript 2026 HTML (17th edition, normative)** | https://262.ecma-international.org/17.0/index.html | Header "17th edition, June 2026" [S2] |
| ECMAScript 2026 PDF | https://ecma-international.org/wp-content/uploads/ECMA-262_17th_edition_june_2026.pdf | HTTP 200 |
| Latest published (root) | https://262.ecma-international.org/ | Serves the ECMAScript 2026 specification [S20] |
| **Living draft** | https://tc39.es/ecma262/ | "ECMAScript® 2027 Language Specification", "Draft ECMA-262 / December 17, 2026" [S3] |
| Living draft, multipage | https://tc39.es/ecma262/multipage/ | HTTP 200 |
| Earlier editions | `https://262.ecma-international.org/{5.1,6.0,7.0,…,16.0}/index.html` | E.g. 6.0, 7.0, 15.0, 16.0; all linked from [S1] |
| **TC39 process document** | https://tc39.es/process-document/ | Stage definitions 0–4 (including 2.7) and annual publication cycle [S4] |
| TC39 home | https://tc39.es/ | Committee description, links to specs, proposals, agendas, Discourse [S5] |
| TC39 on GitHub | https://github.com/tc39 | GitHub organisation [S5, S6] |
| tc39/ecma262 repository | https://github.com/tc39/ecma262 | Source of the current draft ("Status, process, and documents for ECMA-262") [S7] |
| tc39/proposals repository | https://github.com/tc39/proposals | Active proposals (stage 0, 1, 2, 2.7, 3) and finished proposals [S8] |
| Finished proposals table | https://github.com/tc39/proposals/blob/main/finished-proposals.md | Stage 4 proposals with "Expected Publication Year" [S9] |
| TC39 meeting agendas | https://github.com/tc39/agendas | Linked from tc39.es [S5, S23] |
| **Test262** | https://github.com/tc39/test262 | "Official ECMAScript Conformance Test Suite"; README: "over 50,000 individual test files"; covers ECMA-262, ECMA-402, ECMA-404 and the ECMA-414 suite [S10] |
| **ECMA-402** catalogue page | https://ecma-international.org/publications-and-standards/standards/ecma-402/ | 13th edition, June 2026; all editions listed [S11] |
| ECMA-402 published HTML | https://402.ecma-international.org/13.0/index.html | HTTP 200 |
| ECMA-402 living draft | https://tc39.es/ecma402/ | "ECMAScript® 2027 Internationalization API Specification", "Draft ECMA-402 / December 19, 2026", ECMA-402 14th edition [S12] |
| **ECMA-404** catalogue page | https://ecma-international.org/publications-and-standards/standards/ecma-404/ | 3rd edition, December 2026; 2nd December 2017; 1st October 2013 [S14] |
| ECMA-404 PDF (3rd ed.) | https://ecma-international.org/wp-content/uploads/ECMA-404_3rd_edition_december_2026.pdf | HTTP 200 |
| JSON website | https://www.json.org/json-en.html | HTTP 200 |
| **ECMA-414** (ECMAScript Specification Suite) | https://ecma-international.org/publications-and-standards/standards/ecma-414/ | 3rd edition, December 2017 (ISO/IEC 22275) [S15] |

---

## 3. Document structure

ECMA-262 is a single document made of numbered **clauses 1–29**, followed by **Annexes A–F** and back matter (Bibliography, Colophon, Copyright & Software License). An unnumbered **Introduction** precedes clause 1. The published 17th-edition HTML and the current living draft have the same 39 top-level table-of-contents entries as of 20 December 2026 (Introduction + 29 clauses + 6 annexes + Bibliography + Colophon + Copyright & Software License) [S2, S3].

The clause numbers and titles below are copied from the table of contents of the published 17th edition (`262.ecma-international.org/17.0/index.html`) [S2]; subclause titles listed in the descriptions are also from that TOC. Clauses are grouped here for readability, but the numbers run in order.

### 3.1 Front matter and general provisions (Introduction, clauses 1–4)

| Clause | Title | What it covers |
|---|---|---|
| — | Introduction | History of the standard, summary of each edition's additions, acknowledgements, and the list of project editors. The published 17th edition's Introduction summarises editions through ECMAScript 2025; the paragraph summarising ECMAScript 2026 appears in the living draft's Introduction [S2, S3]. |
| 1 | Scope | One sentence: the standard defines the ECMAScript 2026 general-purpose programming language. |
| 2 | Conformance | What a conforming implementation must provide; Unicode/ISO 10646 conformance; ECMA-402 requirement for implementations that expose internationalisation APIs; permitted extensions; the "Normative Optional" and "Legacy" clause conventions (illustrated by the example headings 2.1 "Example Normative Optional Clause Heading", 2.2 "Example Legacy Clause Heading", 2.3 "Example Legacy Normative Optional Clause Heading"); forbidden extensions (see 17.1). |
| 3 | Normative References | IEEE 754-2019 (floating-point arithmetic); The Unicode Standard; ISO/IEC 10646; ECMA-402 (the annual edition matching this ECMA-262 edition); ECMA-404 (JSON). |
| 4 | Overview | 4.1 Web Scripting; 4.2 Hosts and Implementations (definitions of *implementation*, *implementation-defined*, *implementation-approximated*, *host*, *host hook*, *host-defined*, *host environment*); 4.3 ECMAScript Overview (informal, "not part of the standard proper"); 4.4 Terms and Definitions; 4.5 Organization of This Specification. |

### 3.2 Notational conventions (clause 5)

| Clause | Title | What it covers |
|---|---|---|
| 5 | Notational Conventions | 5.1 Syntactic and Lexical Grammars (5.1.1 Context-Free Grammars; 5.1.2 The Lexical and RegExp Grammars; 5.1.3 The Numeric String Grammar; 5.1.4 The Syntactic Grammar; 5.1.5 Grammar Notation, with subsections 5.1.5.1–5.1.5.10). 5.2 Algorithm Conventions (5.2.1 Evaluation Order; 5.2.2 Abstract Operations; 5.2.3 Syntax-Directed Operations; 5.2.4 Runtime Semantics; 5.2.5 Static Semantics; 5.2.6 Mathematical Operations; 5.2.7 Value Notation; 5.2.8 Identity). See [Section 4](#4-how-the-spec-is-written). |

### 3.3 Values, types, and operations (clauses 6–8)

| Clause | Title | What it covers |
|---|---|---|
| 6 | ECMAScript Data Types and Values | 6.1 ECMAScript Language Types (Undefined, Null, Boolean, String, Symbol, Numeric Types, Object Type — with 6.1.5.1 Well-Known Symbols, 6.1.7.1 Property Attributes, 6.1.7.2 Object Internal Methods and Internal Slots, 6.1.7.3 Invariants of the Essential Internal Methods, 6.1.7.4 Well-Known Intrinsic Objects). 6.2 ECMAScript Specification Types (Enum; List and Record; Set and Relation; Completion Record; Reference Record; Property Descriptor; Environment Record; Abstract Closure; Data Blocks; PrivateElement; ClassFieldDefinition Record; Private Names; ClassStaticBlockDefinition Record). |
| 7 | Abstract Operations | 7.1 Type Conversion (e.g. ToPrimitive, ToBoolean, ToNumber, ToString, ToObject, ToPropertyKey, ToLength, ToIndex); 7.2 Testing and Comparison Operations (e.g. IsCallable, IsConstructor, SameValue, SameValueZero, IsLessThan, IsLooselyEqual, IsStrictlyEqual); 7.3 Operations on Objects (e.g. Get, Set, CreateDataProperty, DefinePropertyOrThrow, Call, Construct, GetFunctionRealm); 7.4 Operations on Iterator Objects (e.g. GetIterator, IteratorNext, IteratorClose, IteratorToList). |
| 8 | Syntax-Directed Operations | Operations defined over grammar productions: 8.1 RS: Evaluation; 8.2 Scope Analysis; 8.3 Labels; 8.4 Function Name Inference; 8.5 Contains; 8.6 Miscellaneous. |

### 3.4 Execution and object models (clauses 9–10)

| Clause | Title | What it covers |
|---|---|---|
| 9 | Executable Code and Execution Contexts | 9.1 Environment Records; 9.2 PrivateEnvironment Records; 9.3 Realms; 9.4 Execution Contexts; 9.5 Jobs and Host Operations to Enqueue Jobs (HostEnqueueGenericJob, HostEnqueuePromiseJob, HostEnqueueTimeoutJob, etc.); 9.6 Agents; 9.7 Agent Clusters; 9.8 Forward Progress; 9.9 Processing Model of WeakRef and FinalizationRegistry Targets; 9.10–9.13 supporting operations (ClearKeptObjects, AddToKeptObjects, CleanupFinalizationRegistry, CanBeHeldWeakly). |
| 10 | Ordinary and Exotic Objects Behaviours | 10.1 Ordinary Object Internal Methods and Internal Slots (10.1.1–10.1.11 the essential internal methods, e.g. [[GetPrototypeOf]], [[Get]], [[Set]], [[DefineOwnProperty]], [[OwnPropertyKeys]]); 10.2 ECMAScript Function Objects; 10.3 Built-in Function Objects; 10.4 Built-in Exotic Object Internal Methods and Slots (bound function, Array, String, arguments, TypedArray and Module Namespace exotic objects); 10.5 Proxy Object Internal Methods and Internal Slots. |

### 3.5 The ECMAScript language (clauses 11–17)

| Clause | Title | What it covers |
|---|---|---|
| 11 | ECMAScript Language: Source Text | 11.1 Source Text (Unicode/UTF-16 handling: UTF16EncodeCodePoint, CodePointsToString, ParseText, etc.); 11.2 Types of Source Code (11.2.1 Directive Prologues and the Use Strict Directive; 11.2.2 Strict Mode Code; 11.2.3 Non-ECMAScript Functions). |
| 12 | ECMAScript Language: Lexical Grammar | The lexical grammar (productions written with `::`): 12.1 Unicode Format-Control Characters; 12.2 White Space; 12.3 Line Terminators; 12.4 Comments; 12.5 Hashbang Comments; 12.6 Tokens; 12.7 Names and Keywords; 12.8 Punctuators; 12.9 Literals; 12.10 Automatic Semicolon Insertion. |
| 13 | ECMAScript Language: Expressions | Expression grammar and semantics: 13.1 Identifiers; 13.2 Primary Expression; 13.3 Left-Hand-Side Expressions; 13.4 Update Expressions; 13.5 Unary Operators; 13.6 Exponentiation Operator; 13.7 Multiplicative Operators; 13.8 Additive Operators; 13.9 Bitwise Shift Operators; 13.10 Relational Operators; 13.11 Equality Operators; 13.12 Binary Bitwise Operators; 13.13 Binary Logical Operators; 13.14 Conditional Operator ( ? : ); 13.15 Assignment Operators; 13.16 Comma Operator ( , ). |
| 14 | ECMAScript Language: Statements and Declarations | Statement grammar and semantics: 14.1 Statement Semantics; 14.2 Block; 14.3 Declarations and the Variable Statement; 14.4 Empty Statement; 14.5 Expression Statement; 14.6 The if Statement; 14.7 Iteration Statements; 14.8 The continue Statement; 14.9 The break Statement; 14.10 The return Statement; 14.11 The with Statement; 14.12 The switch Statement; 14.13 Labelled Statements; 14.14 The throw Statement; 14.15 The try Statement; 14.16 The debugger Statement. |
| 15 | ECMAScript Language: Functions and Classes | 15.1 Parameter Lists; 15.2 Function Definitions; 15.3 Arrow Function Definitions; 15.4 Method Definitions; 15.5 Generator Function Definitions; 15.6 Async Generator Function Definitions; 15.7 Class Definitions; 15.8 Async Function Definitions; 15.9 Async Arrow Function Definitions; 15.10 Tail Position Calls. |
| 16 | ECMAScript Language: Scripts and Modules | 16.1 Scripts (early errors, ScriptIsStrict, Evaluation, Script Records, ParseScript, ScriptEvaluation, GlobalDeclarationInstantiation); 16.2 Modules (16.2.1 Module Semantics, including Abstract Module Records at 16.2.1.5, Cyclic Module Records at 16.2.1.6 and Source Text Module Records at 16.2.1.7; 16.2.2 Imports; 16.2.3 Exports). |
| 17 | Error Handling and Language Extensions | Error reporting and early errors (an error detectable and reportable before any construct in the containing Script is evaluated); 17.1 Forbidden Extensions. |

### 3.6 The standard library (clauses 18–28)

| Clause | Title | What it covers |
|---|---|---|
| 18 | ECMAScript Standard Built-in Objects | General rules and conventions that apply to all the standard built-in objects (which are available whenever a Script or Module begins execution). |
| 19 | The Global Object | 19.1 Value Properties of the Global Object (globalThis, Infinity, NaN, undefined); 19.2 Function Properties (eval, isFinite, isNaN, parseFloat, parseInt, URI handling functions); 19.3 Constructor Properties (AggregateError, Array, ArrayBuffer, BigInt, the typed-array constructors, Boolean, DataView, Date, Error types, FinalizationRegistry, Function, Iterator, Map, Number, Object, Promise, Proxy, RegExp, Set, SharedArrayBuffer, String, Symbol, WeakMap, WeakRef, WeakSet); 19.4 Other Properties (Atomics, JSON, Math, Reflect). |
| 20 | Fundamental Objects | 20.1 Object Objects; 20.2 Function Objects; 20.3 Boolean Objects; 20.4 Symbol Objects; 20.5 Error Objects. |
| 21 | Numbers and Dates | 21.1 Number Objects; 21.2 BigInt Objects; 21.3 The Math Object; 21.4 Date Objects. |
| 22 | Text Processing | 22.1 String Objects; 22.2 RegExp (Regular Expression) Objects (including the RegExp grammar, goal symbol `Pattern`). |
| 23 | Indexed Collections | 23.1 Array Objects; 23.2 TypedArray Objects; 23.3 Uint8Array Objects. |
| 24 | Keyed Collections | 24.1 Map Objects; 24.2 Set Objects; 24.3 WeakMap Objects; 24.4 WeakSet Objects; 24.5 Abstract Operations for Keyed Collections. |
| 25 | Structured Data | 25.1 ArrayBuffer Objects; 25.2 SharedArrayBuffer Objects; 25.3 DataView Objects; 25.4 The Atomics Object; 25.5 The JSON Object. |
| 26 | Managing Memory | 26.1 WeakRef Objects; 26.2 FinalizationRegistry Objects. |
| 27 | Control Abstraction Objects | 27.1 Iteration; 27.2 Promise Objects; 27.3 GeneratorFunction Objects; 27.4 AsyncGeneratorFunction Objects; 27.5 Generator Objects; 27.6 AsyncGenerator Objects; 27.7 AsyncFunction Objects. |
| 28 | Reflection | 28.1 The Reflect Object; 28.2 Proxy Objects; 28.3 Module Namespace Objects. |

### 3.7 Memory model (clause 29)

| Clause | Title | What it covers |
|---|---|---|
| 29 | Memory Model | The memory consistency model for SharedArrayBuffer-backed memory and Atomics: 29.1 Memory Model Fundamentals; 29.2 Agent Events Records; 29.3 Chosen Value Records; 29.4 Candidate Executions; 29.5 Abstract Operations for the Memory Model; 29.6 Relations of Candidate Executions; 29.7 Properties of Valid Executions; 29.8 Races; 29.9 Data Races; 29.10 Data Race Freedom; 29.11 Shared Memory Guidelines. |

### 3.8 Annexes and back matter

| Annex | Title | What it covers |
|---|---|---|
| Annex A (informative) | Grammar Summary | Collected grammars: A.1 Lexical Grammar; A.2 Expressions; A.3 Statements; A.4 Functions and Classes; A.5 Scripts and Modules; A.6 Number Conversions; A.7 Time Zone Offset String Format; A.8 Regular Expressions. |
| Annex B (normative) | Additional ECMAScript Features for Web Browsers | Browser-oriented additions: B.1 Additional Syntax; B.2 Additional Built-in Properties; B.3 Other Additional Features (e.g. B.3.6 The [[IsHTMLDDA]] Internal Slot). |
| Annex C (informative) | The Strict Mode of ECMAScript | Summary of strict-mode behaviour. |
| Annex D (informative) | Host Layering Points | The places where hosts plug in: D.1 Host Hooks; D.2 Host-defined Fields; D.3 Host-defined Objects; D.4 Running Jobs; D.5 Internal Methods of Exotic Objects; D.6 Built-in Objects and Methods. |
| Annex E (informative) | Corrections and Clarifications in ECMAScript 2015 with Possible Compatibility Impact | Errata-style clarifications to the 2015 edition. |
| Annex F (informative) | Additions and Changes That Introduce Incompatibilities with Prior Editions | Compatibility notes across editions. |
| — | Bibliography | References cited by the spec (e.g. IEEE 754-2019). |
| — | Colophon | How the document is authored and rendered: Ecmarkup, Grammarkdown, Ecmarkdown, PrinceXML. |
| — | Copyright & Software License | Ecma copyright notice and licence; BSD software licence. |

---

## 4. How the spec is written

This section explains the conventions a reader needs in order to read ECMA-262 algorithms and grammar accurately.

### 4.1 Normative wording and status markers

- **Conformance language.** Clause 2 requires that a conforming implementation "must provide and support" all the types, values, objects, properties, functions, and program syntax and semantics described in the specification; it may provide additional facilities, and must not implement any "Forbidden Extension" (17.1).
- **"Normative Optional"** clauses are marked with a coloured box (see the example at 2.1). A conforming implementation may choose to implement them or not, but if any Normative Optional behaviour is implemented then all the behaviour in the containing Normative Optional clause must be implemented; web browsers are generally required to implement all normative optional subclauses (Annex B) [S2].
- **"Legacy"** subclauses must be implemented unless also marked Normative Optional; they describe features that are "not considered part of the core ECMAScript language" but remain for web compatibility (see 2.2, 2.3) [S2].
- **Host/implementation deferral vocabulary** (clause 4.2, mirrored in 4.4.1–4.4.3):
  - **implementation-defined** — a facility whose definition is deferred to an external source "without further qualification"; the spec makes no recommendation.
  - **implementation-approximated** — deferred, but with a recommended ideal behaviour (the spec cites `Math.exp` as an example).
  - **host-defined** — deferred and listed in Annex D; a **host** is an external source (often another specification, e.g. WHATWG HTML) that defines the facilities listed in Annex D; a **host hook** is an abstract operation defined in whole or in part by an external source — all host hooks must be listed in Annex D, and a host hook must return a normal or throw completion; a **host environment** is a particular choice of definitions for all host-defined facilities.
  - The spec says it always uses the most specific term: a host-defined facility is not called implementation-defined [S2].
- **"Assert:" steps** in algorithms state invariants "that would otherwise be implicit"; they add no semantic requirement and need not be checked by an implementation (5.2).
- **Notes** (e.g. "Note 1" in 5.1.4) are explanatory and not normative requirements.

### 4.2 Grammar notation (clause 5.1)

The spec uses context-free grammars (5.1.1): productions, nonterminals, terminals, and a distinguished **goal symbol**. There are four grammar families, distinguished by their punctuation:

| Grammar | Punctuation | Where | Goal symbols |
|---|---|---|---|
| Lexical grammar | `::` | Clause 12 | `InputElementDiv`, `InputElementTemplateTail`, `InputElementRegExp`, `InputElementRegExpOrTemplateTail`, `InputElementHashbangOrRegExp` |
| RegExp grammar | `::` | 22.2.1 | `Pattern` |
| Numeric string grammar | `:::` | 7.1.4.1 | `StringNumericLiteral` (used to convert Strings to numeric values; never used for parsing source text) |
| Syntactic grammar | `:` | Clauses 13–16 | `Script` and `Module` |

Key points (all from 5.1.2–5.1.5) [S2]:

- The lexical grammar turns code points into **input elements** (tokens, line terminators, comments, white space); tokens form the terminals of the syntactic grammar. Line terminators are not tokens but drive **automatic semicolon insertion** (12.10).
- The syntactic grammar is applied to the token stream starting from `Script` or `Module`; success builds a **parse tree** of Parse Nodes.
- Grammar notation is defined in 5.1.5.1–5.1.5.10: **Terminal Symbols** (fixed-width text), **Nonterminal Symbols and Productions**, **Optional Symbols** (`opt` suffix), **Grammatical Parameters** (e.g. `[+Return]` / `[~Return]`, `[?Yield]`), **`one of`**, **`[empty]`**, **Lookahead Restrictions**, **`[no LineTerminator here]`**, **`but not`**, and **Descriptive Phrases**.
- The syntactic grammar is supplemented by an early-error mechanism: where a production is deliberately permissive (e.g. for object literals/destructuring), a rule may require that a Parse Node "cover" a nonterminal from a more restrictive supplemental grammar (5.1.4); failure is an early Syntax Error.

### 4.3 Reading algorithms (clause 5.2)

- **Steps.** Algorithms are numbered lists ("It performs the following steps when called:"). Substeps are indented: first level `a.`, second level `i.`, then `1.`, `a.`, `i.` again if deeper (5.2).
- **Aliases.** "Let x be someValue" declares an alias (reference-like; "Let x be a copy of someValue" makes a shallow copy); "Set x to someOtherValue" modifies it. Aliases may only be referenced after their declaration.
- **Control flow wording.** Steps can begin with "If … then" and "Else" (the negation of the preceding "If" at the same level); "Assert:" states invariants; "Return" ends the algorithm.
- **Evaluation order** (5.2.1): expressions in steps are evaluated left-to-right, inside-to-outside.
- **Abstract operations** (5.2.2) are named, parameterised algorithms referenced by name, e.g. `OperationName(arg1, arg2)`, or method-style `someValue.OperationName(arg1, arg2)`. They "are not a part of the ECMAScript language" but exist to specify its semantics (clause 7).
- **Syntax-directed operations** (5.2.3) are defined by algorithms attached to grammar productions. In the table of contents such operations are labelled **RS:** (runtime semantics) or **SS:** (static semantics); e.g. "8.1 RS: Evaluation", "11.1.1 SS: UTF16EncodeCodePoint", "16.1.1 SS: Early Errors".
- **Runtime semantics** (5.2.4) are semantics invoked at runtime; **static semantics** (5.2.5) cover compile-time constraints such as early errors. Also in clause 5.2: **Mathematical Operations** (5.2.6), **Value Notation** (5.2.7 — ECMAScript language values are displayed in bold, e.g. **null**, **true**), and **Identity** (5.2.8).
- **Completion Records and the `?` / `!` shorthands.** Completion Records (6.2.4) have fields `[[Type]]` (normal, break, continue, return, or throw), `[[Value]]` and `[[Target]]`. An **abrupt completion** is any Completion Record whose `[[Type]]` is other than normal. In algorithm steps (5.2.4.3):
  - `? record` propagates an abrupt completion to the caller, otherwise unwraps the normal completion;
  - `! record` asserts the record is a normal completion and unwraps it.
  - 5.2.4.4 ("Implicit Normal Completion") explains that within abstract operations declared to return a Completion Record, and within all built-in functions, a returned value is passed through `NormalCompletion` automatically.

### 4.4 Language values vs. specification values (clause 6)

- **ECMAScript language types** (6.1) are the types "directly manipulated by an ECMAScript programmer": **Undefined, Null, Boolean, String, Symbol, Numeric Types (Number and BigInt), and Object**. The spec defines an "ECMAScript language value" as a value characterised by an ECMAScript language type.
- **ECMAScript specification types** (6.2) are "specification artefacts" used to describe semantics; specification type values need not correspond to any specific entity within an ECMAScript implementation. They are: Enum, List, Record, Set, Relation, **Completion Record**, **Reference Record**, **Property Descriptor**, **Environment Record**, **Abstract Closure**, **Data Blocks**, PrivateElement, ClassFieldDefinition Record, Private Names, and ClassStaticBlockDefinition Record.
- Clause 5.2.8 ("Identity") explains that "both specification values and ECMAScript language values are compared for equality", dividing values into those with and without *identity* (e.g. Lists, Records and Parse Nodes have identity; numbers do not).
- **Terminology note:** the 17th-edition text uses the phrases "ECMAScript language value" and "specification value(s)"/"specification types"; the capitalised proper nouns "Language Value" and "Specification Value" are not terms used in the 17th edition [S2] (a search of the 17.0 HTML finds 0 occurrences of "Language Type" and only the lowercase forms).

### 4.5 Internal slots and internal methods (6.1.7.2)

- Internal methods and internal slots are named using text "enclosed in double square brackets" — `[[ ]]` (6.1.7.2). Examples: `[[Prototype]]`, `[[Extensible]]`, `[[Call]]`, `[[Construct]]`, `[[IsHTMLDDA]]`, `[[Description]]`.
- Every object has the **essential internal methods** summarised in Table 4; clause 10.1.1–10.1.11 gives the ordinary-object algorithms for `[[GetPrototypeOf]]`, `[[SetPrototypeOf]]`, `[[IsExtensible]]`, `[[PreventExtensions]]`, `[[GetOwnProperty]]`, `[[DefineOwnProperty]]`, `[[HasProperty]]`, `[[Get]]`, `[[Set]]`, `[[Delete]]`, `[[OwnPropertyKeys]]`; `[[Call]]` and `[[Construct]]` are defined for function objects (10.2, 10.3).
- **Ordinary object** (6.1.7.2): an object that satisfies criteria such as using the internal methods defined in 10.1 and, if callable/constructible, the methods defined in 10.2.1/10.3.1 or 10.2.2/10.3.2. **Exotic object**: "An exotic object is an object that is not an ordinary object." Built-in exotic objects (10.4) include bound functions, Array, String, arguments, TypedArray and Module Namespace objects; Proxy objects are covered in 10.5.
- **Well-known intrinsics** (6.1.7.4) are built-in objects explicitly referenced by the algorithms, written `%name%` (e.g. `%Array.prototype%`); they usually have realm-specific identities.

### 4.6 Worked example: reading clause 7.1.2, ToBoolean

The heading reads `7.1.2 ToBoolean ( argument )`. The parenthesised name is the parameter. The lead sentence says the abstract operation takes `argument` (an ECMAScript language value) and returns a Boolean; the phrase "It performs the following steps when called:" introduces the numbered algorithm [S2]:

1. "If argument is a Boolean, return argument." — the first step returns immediately for Boolean inputs.
2. The second step lists the values that produce false: `undefined`, `null`, `+0𝔽`, `-0𝔽`, `NaN`, `0ℤ`, or the empty String, and returns false for them. The `𝔽` and `ℤ` suffixes are the spec's notation for Number and BigInt values respectively (value notation, 5.2.7).
3. The third step is boxed **Normative Optional**: it applies only to hosts that are web browsers or that support the `[[IsHTMLDDA]]` internal slot (defined in Annex B.3.6).
4. "Return true." — the fall-through case.

Reading notes: steps are imperative and are read top to bottom; an early `Return` ends the operation; the "Normative Optional" box changes the step's conformance status, not its logic; and ToBoolean itself is never called from JavaScript — it is an abstract operation (5.2.2) invoked by other algorithms, such as the evaluation of conditions and the `Boolean` constructor.

---

## 5. Editions and evolution

### 5.1 List of editions

From the Ecma International ECMA-262 catalogue page [S1], the edition HTML titles [S21], and the 17th edition's Introduction [S2]:

| Edition | Date | ECMA-262 designation | Name / notes |
|---|---|---|---|
| 1st | June 1997 | ECMA-262, 1st edition | ECMAScript Language Specification. Adopted by the Ecma General Assembly of June 1997; approved as ISO/IEC 16262 in April 1998 [S2]. |
| 2nd | August 1998 | ECMA-262, 2nd edition | Aligned with ISO/IEC 16262; changes were editorial [S2]. |
| 3rd | December 1999 | ECMA-262, 3rd edition | Regular expressions, better string handling, new control statements, try/catch, tighter error definitions; published as ISO/IEC 16262:2002 in June 2002 [S2]. |
| 4th | — | — | Not published: the Ecma page says the edition number was "reserved but not used". Work on it was not completed; some of it fed into the 6th edition [S1, S2]. |
| 5th | December 2009 | ECMA-262, 5th edition | Accessor properties, reflective object creation/inspection, property attributes, array functions, JSON, strict mode [S2]. |
| 5.1 | June 2011 | ECMA-262, 5.1 edition | "ECMAScript Language Specification - ECMA-262 Edition 5.1"; same text as ISO/IEC 16262:2011 [S2, S21]. |
| 6th | June 2015 | ECMA-262, 6th edition | **ECMAScript 2015 Language Specification**. Major revision: modules, class declarations, lexical block scoping, iterators and generators, promises, destructuring, proper tail calls, plus expanded built-ins (Map, Set, typed arrays, Unicode support) and subclassing [S2, S21]. |
| 7th | June 2016 | ECMA-262, 7th edition | **ECMAScript® 2016 Language Specification**. First annual release; exponentiation operator; `Array.prototype.includes` [S2, S21]. |
| 8th | June 2017 | ECMA-262, 8th edition | ECMAScript 2017: async functions; SharedArrayBuffer and Atomics; `Object.values`/`entries`/`getOwnPropertyDescriptors`. |
| 9th | June 2018 | ECMA-262, 9th edition | ECMAScript 2018: async iteration and async generators; RegExp `dotAll`, named capture groups, Unicode property escapes, lookbehind; object rest/spread. |
| 10th | June 2019 | ECMA-262, 10th edition | ECMAScript 2019: `flat`/`flatMap`, `Object.fromEntries`, `trimStart`/`trimEnd`, optional catch binding, stable `Array.prototype.sort`, well-formed JSON.stringify. |
| 11th | June 2020 | ECMA-262, 11th edition | ECMAScript 2020: `matchAll`, `import()`, BigInt, `Promise.allSettled`, `globalThis`, `export * as ns`, `import.meta`, nullish coalescing, optional chaining. |
| 12th | June 2021 | ECMA-262, 12th edition | ECMAScript 2021: `replaceAll`, `Promise.any`, AggregateError, logical assignment operators, WeakRef and FinalizationRegistry, numeric separators. |
| 13th | June 2022 | ECMA-262, 13th edition | ECMAScript 2022: top-level await, class fields and private methods/accessors, static blocks, ergonomic brand checks, RegExp `/d` indices, Error `cause`, `.at()`, `Object.hasOwn`. |
| 14th | June 2023 | ECMA-262, 14th edition | ECMAScript 2023: `toSorted`, `toReversed`, `with`, `findLast`, `findLastIndex`, `toSpliced`, hashbang comments, Symbols as weak-collection keys. |
| 15th | June 2024 | ECMA-262, 15th edition | ECMAScript 2024: resizable/transferable ArrayBuffers, RegExp `/v` flag, `Promise.withResolvers`, `Object.groupBy`/`Map.groupBy`, `Atomics.waitAsync`, `String.prototype.isWellFormed`/`toWellFormed`. |
| 16th | June 2025 | ECMA-262, 16th edition | ECMAScript 2025: see [5.4](#54-headline-features-of-the-latest-two-editions). |
| **17th** | **June 2026** | **ECMA-262, 17th edition** | **ECMAScript 2026 — current published edition**; see [5.4](#54-headline-features-of-the-latest-two-editions). |

Notes: From the 6th edition (ECMAScript 2015) onward the standard is named "ECMAScript® <year>", so the edition number and year are offset by nine (6th = 2015 … 17th = 2026) [S1, S21]. The feature summaries for editions 2016–2025 are taken from the 17th edition's Introduction [S2]. Exact cover titles of the 1st–5th editions were not fetched `[unverified]`.

### 5.2 The TC39 process

TC39 develops the language through a staged proposal process, described in the TC39 Process Document [S4]. The document calls stage 0 a "strawperson stage" and describes "five maturity stages" after it (stages 1, 2, 2.7, 3, 4); the tc39.es home page summarises this as a "six-stage process" [S5].

| Stage | Name (from the process document) | Meaning and entry criteria (summarised from [S4]) |
|---|---|---|
| **0** | Ideation and exploration | "a new proposal … not currently being considered by the committee"; no entrance criteria; assigned by authors outside the normal process. |
| **1** | Designing a solution | "under consideration"; requires an identified **champion** (or champion group), prose outlining the problem and general shape of a solution, discussion of key algorithms/abstractions/semantics, identification of cross-cutting concerns, and a public repository. |
| **2** | Refining the solution | The committee chooses a "preferred solution or solution space"; the design is a draft and may still change significantly. Requires a proposal document describing all high-level APIs and syntax, illustrative examples, and initial spec text; designated reviewers are identified. |
| **2.7** | Testing and validation | "approved in principle and undergoing validation"; requires complete spec text, sign-off by assigned reviewers and the relevant editor group, and Test262 tests authored and submitted via pull request. |
| **3** | Gaining implementation experience and discovering any web compatibility or integration issues | "recommended for implementation"; entrance criterion is sufficient testing and appropriate pre-implementation experience. |
| **4** | Integration into the draft specification and eventual inclusion in a yearly standard publication | "complete and ready to be included in the standard"; requires two compatible implementations passing the Test262 acceptance tests, significant in-the-field experience, a pull request to `tc39/ecma262` (or `tc39/ecma402`) with the integrated spec text, and sign-off by the relevant editor group. |

- **Champion.** A proposal author/editor (often a group) who guides a proposal from stage 0 to stage 4, administers the repository, makes the proposal reviewable, and explains its contents; after stage 4, maintenance transfers to the editor group [S4].
- **Editors.** Editors safeguard the spec's "overall structure and coherence", advise spec-text authors, and integrate finished stage 4 additions [S4].
- **Meetings.** The TC39 home page says TC39 "meets every two months to discuss proposals"; agendas and notes are kept in the `tc39/agendas` repository [S5, S23]. The process document refers to plenary meetings (for example a "March TC39 Meeting").
- **Annual publication cycle** (from the process document [S4]): a "Candidate Draft" is produced on **February 1**; a **60-day royalty-free opt-out period** runs February–March; at the **March TC39 meeting** stage 4 proposals are incorporated, final semantics are approved, and the new spec version is branched from `main` (after which only editorial changes are accepted); April–June is ExeCom and General Assembly review; and in **July** the General Assembly approves the new standard. (The published editions are dated "June <year>" on ecma-international.org [S1] — see [Unverified](#unverified--could-not-confirm) about this apparent discrepancy.)
- **Where proposals live.** The `tc39/proposals` repository tracks active proposals in `stage-0-proposals.md`, `stage-1-proposals.md`, stage 2/2.7/3 tables in the README, and `finished-proposals.md` (stage 4) with an "Expected Publication Year" column [S8, S9]. Proposals at stage 1 and above must be transferred to the TC39 GitHub organisation [S8].

### 5.3 Living draft vs. annual edition

- **Living draft.** `https://tc39.es/ecma262/` is the continuously updated draft produced from the `tc39/ecma262` repository (`main` branch); the repository's README calls it the "current draft of ECMA-262" [S3, S7]. The Ecma International catalogue page calls it "the latest drafts" [S1]. As of 20 December 2026 it is titled **"ECMAScript® 2027 Language Specification"**, "Draft ECMA-262 / December 17, 2026", and its Introduction calls itself the eighteenth edition [S3]. Note: the fetched process document does not use the term "editor's draft"; it refers to the editor group and to a "Candidate Draft" [S4] `[unverified]` as to whether "editor's draft" is an official term.
- **Annual edition.** A frozen snapshot published by Ecma International once a year: the 17th edition, **ECMAScript 2026**, dated June 2026, is the latest published edition [S1, S2]. Stage 4 proposals are integrated into the draft and "eventual inclusion in a yearly standard publication" depends on the publication year listed in `finished-proposals.md` [S4, S9].
- **Practical implication.** Features in the living draft may not be in the latest published edition. As of 20 December 2026, the draft contains work expected in the 2027 edition (see below).

### 5.4 Headline features of the latest two editions

**ECMAScript 2026 (17th edition, June 2026).** The living draft's Introduction contains a paragraph describing the additions of the 17th edition [S3]; each feature below was confirmed present in the published 17.0 HTML text (by section heading or name) [S2]. The `finished-proposals.md` table lists seven proposals with "Expected Publication Year" 2026 [S9].

| Feature | Detail (verified in the 17th edition text) |
|---|---|
| `Math.sumPrecise` | "Math.sumPrecise ( items )" — sums an iterable of Numbers while minimising precision loss [S2, S3]. |
| `Iterator.concat` | "Iterator.concat ( ...items )" — sequences iterators (the "Iterator Sequencing" proposal) [S2, S3, S9]. |
| `Array.fromAsync` | "Array.fromAsync ( items [ , mapper [ , thisArg ] ] )" — constructs Arrays from async iterables and other async sources [S2, S3]. |
| `Error.isError` | "Error.isError ( arg )" — identifies error objects [S2, S3]. |
| `Map.prototype.getOrInsert`, `Map.prototype.getOrInsertComputed`, `WeakMap.prototype.getOrInsert`, `WeakMap.prototype.getOrInsertComputed` | Methods providing a default value during retrieval when a key is not already present (the "Upsert" proposal) [S2, S3, S9]. |
| `Uint8Array` base64/hex methods | `fromBase64`, `toBase64`, `fromHex`, `toHex`, `setFromBase64`, `setFromHex` — converting to and from Strings of hexadecimal- and base64-encoded binary data [S2, S3]. |
| `JSON.parse` reviver source access and `JSON.rawJSON` | A parameter to `JSON.parse` revivers to access the matched segment of JSON source; `JSON.rawJSON ( text )` for fine control over `JSON.stringify` output for primitive values (the "JSON.parse source text access" proposal) [S2, S3, S9]. |

**ECMAScript 2025 (16th edition, June 2025).** Summarised in the 17th edition's Introduction [S2]:

- a new `Iterator` global with static and prototype methods for working with iterators;
- methods on `Set.prototype` for common set operations;
- support for importing JSON modules and syntax for declaring attributes of imported modules;
- `RegExp.escape`;
- syntax for enabling and disabling modifier flags inline within regular expressions;
- `Promise.try`;
- a new `Float16Array` TypedArray kind, with `DataView.prototype.getFloat16`, `DataView.prototype.setFloat16` and `Math.f16round`.

**In the living draft but not in the published 2026 edition.** `finished-proposals.md` lists eight proposals with "Expected Publication Year" 2027: Temporal, Explicit Resource Management, `Atomics.pause`, Joint Iteration, iterator chunking, Iterator Includes, Iterator Join, and Dynamic Code Brand Checks [S9]. Searching the published 17.0 HTML finds no occurrences of `DisposableStack`, `AsyncDisposableStack`, `Atomics.pause`, `Iterator.zip`, `Iterator.prototype.chunks`, `Iterator.prototype.includes` or `Iterator.prototype.join`, while the living draft contains them [S2, S3] — so these are 2027-draft material, not part of ECMAScript 2026.

---

## 6. Related specifications and where the language ends

ECMAScript defines the core language and its standard built-in objects, plus the **hooks** through which a host environment supplies everything else. Clause 4.2 says: "A host is often an external specification, such as WHATWG HTML (https://html.spec.whatwg.org/)". Clause 3 lists the normative references: IEEE 754-2019, The Unicode Standard, ISO/IEC 10646, ECMA-402 and ECMA-404 [S2]. Clause 4.1 ("Web Scripting") and 4.2 make clear that browsers and servers supply their own host environments [S2].

**Defined by ECMAScript (ECMA-262):** syntax and semantics of the language (clauses 11–17); the standard built-in objects and the global object (clauses 18–28): `Object`, `Function`, `Array`, `String`, `RegExp`, `Number`, `BigInt`, `Math`, `Date`, `Map`, `Set`, `WeakMap`, `WeakSet`, `WeakRef`, `FinalizationRegistry`, `ArrayBuffer`, `SharedArrayBuffer`, `DataView`, `Atomics`, `JSON`, `Promise`, generators/async functions, `Reflect`, `Proxy`, `Symbol`, `Error` types, `Iterator`, etc.; the memory model (clause 29); and the host layering points (Annex D). Annex B adds normative, browser-oriented features.

**Not defined by ECMAScript** (they live in host or companion specifications):

| Area / facility | Specification | URL | Notes |
|---|---|---|---|
| Internationalisation API (`Intl`: locale selection, collation, case conversion, pluralisation, segmentation, formatting of numbers, dates/times, durations, lists) | **ECMA-402**, ECMAScript Internationalization API Specification | https://ecma-international.org/publications-and-standards/standards/ecma-402/ ; published HTML: https://402.ecma-international.org/13.0/index.html ; draft: https://tc39.es/ecma402/ | Current edition: 2026, 13th edition, June 2026 [S11, S12]. ECMA-262 clause 3 and clause 2 tie conformance to the matching annual edition [S2]. |
| JSON syntax | **ECMA-404**, The JSON data interchange syntax | https://ecma-international.org/publications-and-standards/standards/ecma-404/ | 3rd edition, December 2026; defines the syntax only ("a lightweight, text-based, language-independent syntax"), leaving semantics and language mappings to other specifications such as ECMA-262 [S14]. The `JSON` object itself is specified in ECMA-262 clause 25.5 [S2]. |
| ECMAScript Specification Suite | **ECMA-414** | https://ecma-international.org/publications-and-standards/standards/ecma-414/ | 3rd edition, December 2017 (ISO/IEC 22275); "defines the ECMAScript Specification Suite" covering the language and its required and optional built-in libraries [S15]. |
| Web page scripting: `window`, `document`, events, and **Timers** (`setTimeout`, `setInterval`, `clearTimeout`, `clearInterval`) | **WHATWG HTML Living Standard** | https://html.spec.whatwg.org/ ; timers: https://html.spec.whatwg.org/multipage/timers-and-user-prompts.html | The HTML standard is the host environment the ECMAScript spec itself cites [S2]; its timers section: "The setTimeout() and setInterval() methods allow authors to schedule timer-based callbacks." [S18] |
| DOM (`document`, nodes, events) | **WHATWG DOM Standard** | https://dom.spec.whatwg.org/ | HTTP 200 [S24] |
| `console` | **Console Living Standard** (WHATWG) | https://console.spec.whatwg.org/ | "This specification defines APIs for console debugging facilities." [S19] |
| `fetch`, `Request`, `Response`, `Headers` | **WHATWG Fetch Standard** | https://fetch.spec.whatwg.org/ | HTTP 200 [S24] |
| `TextEncoder`, `TextDecoder`, character encodings | **WHATWG Encoding Standard** | https://encoding.spec.whatwg.org/ | HTTP 200 [S24] |
| Web IDL (interface-definition language used by web specs) | **WHATWG Web IDL** | https://webidl.spec.whatwg.org/ | HTTP 200 [S24] |
| WebAssembly | **WebAssembly specification** | https://webassembly.github.io/spec/ | Separate specification; HTTP 200 [S26] |
| JSON website (community reference) | json.org | https://www.json.org/json-en.html | HTTP 200 [S27] |
| Server runtime APIs (e.g. `fs`, `http`, `process`) | Node.js documentation | https://nodejs.org/api/ | A host runtime example; API reference, not an Ecma standard; HTTP 200 [S25] |

In short: if a feature is about the browser page, the DOM, timers, networking, the console, or a runtime's I/O, it is **not** in ECMA-262 — look in WHATWG/WHATWG-adjacent standards or runtime documentation. If it is about the language's syntax, its built-in objects, its execution model or its memory model, it is in ECMA-262 (with internationalisation in ECMA-402 and JSON syntax in ECMA-404).

---

## 7. Glossary

Definitions are paraphrased from the 17th edition (clause references in brackets) unless noted.

| Term | Definition |
|---|---|
| **Realm** (9.3) | Conceptually a set of intrinsic objects, an ECMAScript global environment, all ECMAScript code loaded in that global environment's scope, and associated state and resources; represented by a Realm Record. |
| **Agent** (9.6) | A set of ECMAScript execution contexts, an execution context stack, a running execution context, an Agent Record, and an executing thread. |
| **Job** (9.5) | "A Job is an Abstract Closure with no parameters" that initiates an ECMAScript computation when no other computation is in progress; jobs are scheduled by host hooks (e.g. `HostEnqueuePromiseJob`). |
| **Environment Record** (9.1) | Specification type that defines the association of identifiers to variables and functions based on the lexical nesting structure of ECMAScript code. |
| **Execution context** (9.4) | Specification device used to track the runtime evaluation of code; the *running execution context* is the top of the execution context stack. |
| **Prototype** (4.4.8) | "object that provides shared properties for other objects". |
| **Ordinary object** (6.1.7.2) | "An ordinary object is an object that satisfies all of the following criteria" — notably, it uses the ordinary internal methods defined in 10.1 (and 10.2.1/10.3.1 for `[[Call]]`, 10.2.2/10.3.2 for `[[Construct]]`). |
| **Exotic object** (6.1.7.2) | "An exotic object is an object that is not an ordinary object" — e.g. Array, String, arguments, TypedArray, bound function, Module Namespace, and Proxy objects. |
| **Completion Record** (6.2.4) | Specification type used to explain propagation of values and control flow; fields `[[Type]]` (normal, break, continue, return, throw), `[[Value]]`, `[[Target]]`. |
| **Abrupt completion** (6.2.4) | Any Completion Record whose `[[Type]]` is other than `normal` (a *normal completion* has `[[Type]]` = normal). |
| **Reference Record** (6.2.5) | Specification type used to explain `delete`, `typeof`, assignment, `super`, etc.; a resolved name or (possibly not-yet-resolved) property binding with fields `[[Base]]`, `[[ReferencedName]]`, `[[Strict]]`, `[[ThisValue]]`. |
| **Property key** (6.1.7) | "A property key is either a String or a Symbol." |
| **Property Descriptor** (6.2.6) | Specification type (a Record) used to explain manipulation and reification of property attributes; data descriptors use `[[Value]]`/`[[Writable]]`, accessor descriptors use `[[Get]]`/`[[Set]]`, and any descriptor may have `[[Enumerable]]`/`[[Configurable]]`. |
| **Well-known symbol** (6.1.5.1) | Built-in Symbol values explicitly referenced by spec algorithms (e.g. `Symbol.iterator`), typically used as keys of extension-point properties; shared by all realms unless otherwise specified. |
| **Well-known intrinsic** (6.1.7.4) | Built-in object explicitly referenced by the algorithms, written `%name%` (e.g. `%Array.prototype%`); usually one per realm. |
| **Internal slot** (6.1.7.2) | An internal data field of an object, symbol or private name, named in double square brackets (`[[Prototype]]`, `[[Extensible]]`, …); not directly accessible to ECMAScript code. |
| **Internal method** (6.1.7.2) | One of the essential algorithms every object must have (`[[Get]]`, `[[Set]]`, `[[Call]]`, `[[Construct]]`, …); exotic objects override some of them. |
| **Module Record** (16.2.1.5) | Encapsulates structural information about the imports and exports of a single module; an abstract specification-type class with subclasses Cyclic Module Record and Source Text Module Record. |
| **Host hook** (4.2) | An abstract operation defined in whole or in part by an external source; all host hooks must be listed in Annex D and must return a normal or throw completion. |
| **Host / host environment** (4.2) | A host is an external source (often another specification) that further defines the facilities listed in Annex D; a host environment is a particular choice of definitions for all host-defined facilities. |
| **implementation-defined** (4.2, 4.4.2) | A facility whose definition is deferred to an external source without further qualification or recommendation. |
| **implementation-approximated** (4.2, 4.4.1) | A facility deferred to an external source but with a recommended ideal behaviour (e.g. `Math.exp`). |
| **Abstract operation** (5.2.2) | A named, parameterised algorithm defined to aid the specification and referenced by name from other algorithms (e.g. `ToBoolean`, `Get`, `Call`). |
| **Syntax-directed operation** (5.2.3) | A named operation whose definition consists of algorithms associated with grammar productions (labelled RS: or SS: in the TOC). |
| **Abstract Closure** (6.2.8) | Specification type referring to algorithm steps together with a collection of values; invoked function-style. |
| **Data Block** (6.2.9) | Specification type describing a distinct, mutable sequence of byte-sized (8-bit) values; a *Shared Data Block* is one that can be referenced from multiple agents concurrently. |
| **Early error** (clause 17) | An error detectable and reportable before any construct in the containing Script is evaluated; its presence prevents evaluation. |
| **Intrinsic object** (6.1.7.4) | See *Well-known intrinsic*. |

---

## 8. Sources

All pages were fetched (via WebFetch) or retrieved/checked directly on 20 December 2026. "Fetched" means the page content was read; "HTTP 200" means only URL resolution was confirmed.

| Ref | URL | What it supports |
|---|---|---|
| S1 | https://ecma-international.org/publications-and-standards/standards/ecma-262/ | ECMA-262 catalogue page: 17th edition June 2026; "the normative copy is the HTML version"; list of all editions with dates and HTML/PDF links; 4th edition "reserved but not used"; "latest drafts" pointer; PDF links |
| S2 | https://262.ecma-international.org/17.0/index.html | Published ECMAScript 2026 specification (downloaded and parsed): header "17th edition, June 2026"; full table of contents (clauses 1–29, Annexes A–F, Bibliography, Colophon, Copyright); Introduction text; clauses 1–5 text; 6.1/6.2, 7.1.2 ToBoolean, 9.x, 10.x, 16.2.1.5, licence, colophon; presence of ES2026 feature names |
| S3 | https://tc39.es/ecma262/ | Living draft: "ECMAScript® 2027 Language Specification", "Draft ECMA-262 / December 17, 2026", eighteenth edition; same top-level TOC; draft Introduction paragraph on ECMAScript 2026 additions; presence of 2027-expected features |
| S4 | https://tc39.es/process-document/ | TC39 process: stages 0, 1, 2, 2.7, 3, 4 and their criteria; champion and editor roles; annual cycle (Candidate Draft Feb 1, opt-out period, March meeting, July General Assembly) |
| S5 | https://tc39.es/ | TC39 description ("Ecma International's TC39 is a group of JavaScript developers, implementers, academics, and more"); "meets every two months"; "six stages"; links to specs, proposals, agendas, GitHub |
| S6 | https://github.com/tc39 | TC39 GitHub organisation (HTTP 200) |
| S7 | https://github.com/tc39/ecma262 | Repository README: source of the "current draft of ECMA-262"; build instructions (HTTP 200) |
| S8 | https://github.com/tc39/proposals | Proposals repository structure (stage 0/1 files, README stage 2/2.7/3 tables, finished-proposals.md, ecma402 folder); how proposals are tracked |
| S9 | https://raw.githubusercontent.com/tc39/proposals/main/finished-proposals.md | Finished (stage 4) proposals table with "Expected Publication Year": 7 proposals for 2026, 8 for 2027, 10 for 2025 |
| S10 | https://github.com/tc39/test262 | "Official ECMAScript Conformance Test Suite"; "over 50,000 individual test files"; covers ECMA-262, ECMA-402, ECMA-404, ECMA-414 suite |
| S11 | https://ecma-international.org/publications-and-standards/standards/ecma-402/ | ECMA-402 13th edition June 2026; editions list; HTML/PDF links |
| S12 | https://tc39.es/ecma402/ | ECMA-402 living draft: "ECMAScript® 2027 Internationalization API Specification", "Draft ECMA-402 / December 19, 2026", ECMA-402 14th Edition; description of Intl |
| S13 | https://402.ecma-international.org/13.0/index.html | Published ECMA-402 13.0 HTML (HTTP 200) |
| S14 | https://ecma-international.org/publications-and-standards/standards/ecma-404/ | ECMA-404 3rd edition December 2026; editions (2013, 2017, 2026); scope |
| S15 | https://ecma-international.org/publications-and-standards/standards/ecma-414/ | ECMA-414 ECMAScript Specification Suite, 3rd edition December 2017 (ISO/IEC 22275) |
| S16 | https://en.wikipedia.org/wiki/ECMAScript | ECMAScript/JavaScript relationship; notes that ECMA-262 "only specifies language syntax and the semantics of the core application programming interface (API)" |
| S17 | https://en.wikipedia.org/wiki/JavaScript | "JavaScript" is a trademark of Oracle Corporation in the United States |
| S18 | https://html.spec.whatwg.org/multipage/timers-and-user-prompts.html | HTML Standard timers: "The setTimeout() and setInterval() methods allow authors to schedule timer-based callbacks." |
| S19 | https://console.spec.whatwg.org/ | Console Living Standard (WHATWG): "This specification defines APIs for console debugging facilities." |
| S20 | https://262.ecma-international.org/ | Resolves to the ECMAScript 2026 Language Specification |
| S21 | https://262.ecma-international.org/6.0/index.html, /7.0/index.html, /15.0/index.html, /16.0/index.html, /5.1/index.html | Edition titles ("ECMAScript 2015 Language Specification – ECMA-262 6th Edition", "ECMAScript® 2016 Language Specification", "ECMAScript® 2024 Language Specification", "ECMAScript Language Specification - ECMA-262 Edition 5.1") |
| S22 | https://tc39.es/ecma262/multipage/ | Multipage rendering of the living draft (HTTP 200) |
| S23 | https://github.com/tc39/agendas | TC39 meeting agendas repository (HTTP 200; linked from S5) |
| S24 | https://html.spec.whatwg.org/, https://dom.spec.whatwg.org/, https://fetch.spec.whatwg.org/, https://encoding.spec.whatwg.org/, https://webidl.spec.whatwg.org/ | WHATWG specifications (HTTP 200) |
| S25 | https://nodejs.org/api/ | Node.js API documentation (HTTP 200) |
| S26 | https://webassembly.github.io/spec/ | WebAssembly specification (HTTP 200) |
| S27 | https://www.json.org/json-en.html | JSON website (HTTP 200) |
| S28 | https://ecma-international.org/wp-content/uploads/ECMA-262_17th_edition_june_2026.pdf, …/ECMA-402_13th_edition_june_2026.pdf, …/ECMA-404_3rd_edition_december_2026.pdf, …/ECMA-262_16th_edition_june_2025.pdf | PDF files linked from the catalogue pages (HTTP 200; contents not downloaded/read) |
| S29 | https://github.com/tc39/proposals/blob/main/finished-proposals.md | Web view of the finished-proposals table (HTTP 200) |

---

## Unverified / could not confirm

- **Exact cover titles of ECMA-262 1st–5th editions.** Dates and edition numbers come from [S1]; only the 5.1 HTML title was fetched [S21]. The pre-2015 titles are given generically.
- **JavaScript trademark.** The statement that "JavaScript" is a trademark of Oracle Corporation in the United States rests on Wikipedia [S17]; no primary USPTO/trademark record was fetched. ECMA-262 itself does not mention the trademark.
- **June vs. July publication date.** The TC39 process document [S4] says the annual cycle "aims for July ratification by the Ecma General Assembly" with General Assembly approval in July, while the catalogue page dates editions "June <year>" (e.g. "17th edition, June 2026") [S1]. The exact relationship between approval and publication dates was not verified.
- **"Editor's draft" terminology.** The fetched TC39 process document [S4] does not use the term "editor's draft"; it refers to the editor group and to a "Candidate Draft". The ecma262 README calls `tc39.es/ecma262` the "current draft" [S7], and the Ecma page calls it "the latest drafts" [S1].
- **ECMAScript 2026 summary in the published Introduction.** The published 17.0 HTML Introduction [S2] ends its per-edition summaries at ECMAScript 2025; the paragraph describing ECMAScript 2026 additions appears in the living draft's Introduction [S3]. The features themselves were confirmed individually in the published 17.0 HTML (section headings/names), but the summary paragraph's provenance is the draft.
- **PDF contents.** The PDF files [S28] were not downloaded or read; only their URLs were confirmed to return HTTP 200. All quotes come from the HTML versions.
- **Unicode version.** Clause 3 cites "The Unicode Standard" at `https://unicode.org/versions/latest` [S2]; the specific Unicode version current on the date of publication was not checked.
- **TC39 meeting frequency.** "Meets every two months" comes from the tc39.es home page [S5] and was not independently verified.
- **ECMA-404 3rd edition date.** The catalogue page gives "December 2026" without a day [S14].
- **Node.js / WebAssembly / WHATWG details.** These URLs were only checked for HTTP 200 (except HTML timers and Console, which were fetched); their internal details were not reviewed beyond the points cited.
- **"JavaScript" usage in ECMA-262.** The claim that ECMA-262 names the language ECMAScript and mentions JavaScript mainly in its origin sentence is based on the Introduction and the sections read; a full-text linguistic audit of every occurrence of the word "JavaScript" in the document was not performed.