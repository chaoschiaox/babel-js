# The C++ Standard (ISO/IEC 14882) — Specification Structure Overview

> Research note, current as of **20 December 2026**. Every statement below was checked against live sources fetched on that date (listed in [§8 Sources](#8-sources)); anything that could not be confirmed is marked **[unverified]** inline and collected in [§9](#9-unverified--could-not-confirm).

---

## 1. Overview

### 1.1 What the C++ standard is

The C++ standard is **ISO/IEC 14882, *Programming languages — C++***. It is a single document that specifies both the C++ core language and the C++ standard library. Its first clause states the purpose: "This document specifies requirements for implementations of C++, which is a general-purpose programming language." (ISO/IEC 14882 working draft, `[intro.scope]`, via eel.is/c++draft; identical wording in N5054).

The obligations fall on **implementations** (compilers and standard libraries). The standard defines the semantics of well-formed programs running on an *abstract machine* and requires conforming implementations to emulate its observable behavior; it is not a tutorial and does not specify how a compiler, linker, or operating system must be built.

The committee's own working documents are titled **"Working Draft, Programming Languages -- C++"** (e.g. N5054, N5070); older drafts used "Working Draft, Standard for Programming Language C++". The published ISO document adds a Foreword and Introduction (the Introduction explains, among other things, the "stable name" convention — see §4.3).

### 1.2 Who writes it

- **ISO/IEC JTC 1/SC 22/WG 21** — Working Group 21 of Subcommittee 22 of Joint Technical Committee 1 — universally known as **WG21** or "the C++ committee". isocpp.org describes it as "officially ISO/IEC JTC1 … / SC22 … / WG21", formed in 1990–91, consisting of "accredited experts from member nations of ISO/IEC JTC1/SC22".
- Officers listed by isocpp.org as of January 2026: **Convener Guy Davidson**; Vice-Conveners Nina Ranns and Jeff Garland; Secretary Braden Ganetsky; **Project Editors Thomas Köppe and Michael Wong**; Meeting Logistics Jens Maurer; Email Lists Detlef Vollmann.
- WG21 develops the technical content in study groups and working groups (EWG/LEWG for design, CWG/LWG for wording — see §5.2), adopts changes at plenary meetings, and publishes working drafts and papers on open-std.org. Formal standardization happens inside ISO: **national bodies** vote on Committee Drafts (CD) and Draft International Standards (DIS), and ISO publishes the International Standard. See §5.2.

### 1.3 Language and library in one document — and the claimed 2023 "split"

ISO/IEC 14882 is **one document**. Clause 4.2 `[intro.structure]` describes its plan: clauses `[lex]` through the last core-language clause "describe the C++ programming language", and the library clauses `[library]` through `[exec]` plus Annex `[depr]` "describe the C++ standard library" (quotes from the current working draft, `[intro.structure]`, via eel.is/c++draft). The library is therefore not a separate standard: it is clauses 16–33 and Annex D of the same 14882 document.

> **The "2023 decision to split the library into a separate standard" (ISO/IEC 14882-1 for the language, 14882-2 for the library): [unverified] — no supporting evidence found.**
>
> I searched the ISO catalogue (via search-engine results, since iso.org blocks automated fetches), open-std.org's index of C++ standards and drafts (`…/wg21/docs/standards`), the WG21 projects page (`…/wg21/docs/projects`), the 2026 papers index (`…/papers/2026/`) and the general web, and found **no** document numbered 14882-1 or 14882-2 and no WG21 paper proposing such a split. The evidence points the other way:
> - The latest published edition is a single standard, **ISO/IEC 14882:2024**, the "Seventh edition" (isocpp.org: "formally ISO/IEC 14882:2024(E)"; ISO catalogue snippet: "Seventh edition 2024-10").
> - The C++26 DIS ballot document is called **"ISO/IEC DIS 14882 (Ed 8)"** (title of paper P4443R0, "Proposed resolution after DIS 14882 (Ed 8) ballot", in the 2026 papers index) — the eighth edition of the same single standard.
> - The latest working draft, N5070 (2026-12-15), is titled "Working Draft, Programming Languages -- C++" and contains the library clauses.
> - The only separate library-related standards found are the older ISO Technical Specifications **ISO/IEC TS 19568, "Programming Languages — C++ Extensions for Library Fundamentals"** (editions 2015, 2017 and 2024; drafts such as "C++ Extensions for Library Fundamentals, Version 3", N4948/N4939, appear in the 2023 papers index). A TS is a separate, experimental deliverable, not a split of 14882.
>
> Treat the split claim as unconfirmed. Section 3 documents the structure as it actually exists in the current draft.

### 1.4 Availability

- **The published standard is not freely available.** isocpp.org/std/the-standard says "The current ISO C++ standard is C++23, formally ISO/IEC 14882:2024(E)" and offers "Purchase the C++23 official standard" via iso.org; national bodies (e.g. ANSI) also sell it. ISO standards are copyrighted ISO/IEC publications.
- **Free committee documents are not the published standard.** Working drafts and papers are public on open-std.org, the GitHub repository `cplusplus/draft`, and HTML renderings. The draft README says the sources and generated documents are not ISO publications unless adopted by WG21; eel.is labels its rendering "not an ISO publication"; N5054's front page says it "is an early draft. It's known to be incomplet and incorrekt". They are the best free approximation of the text, but citations to clause numbers should be checked against the published edition when precision matters.
- **cppreference** (en.cppreference.com) is a free, wiki-style reference; isocpp.org calls it "not authoritative but also can be used for general unofficial reference". It is excellent for finding things, but it is a secondary source.

### 1.5 Publication status as of 20 December 2026

**Latest published edition: ISO/IEC 14882:2024 (7th edition) — "C++23", published October 2024.** Confirmed directly from the cover of the published document in the official ISO/IEC preview PDF distributed by VDE Verlag: "ISO/IEC 14882:2024(en)", "Seventh edition", "2024-10", "Programming languages -- C++", "© ISO/IEC 2024". Its Contents list clauses 1–33 and Annexes A–E exactly as in the C++23 column of §3.6.

**C++26 (which would be ISO/IEC 14882:2026, 8th edition, "Ed 8") is NOT yet published.** Its status:

| Date (2026) | Event |
|---|---|
| 23–28 March | Croydon (UK) WG21 meeting. Technical work on C++26 completed; Wikipedia says C++26 was "officially shipped by WG21 on 28 March 2026". Finalisation vote: 114 in favour, 12 opposed, 3 abstaining (90.5%) — Herb Sutter's trip report. |
| 1 June | N5050, "Working Draft, Programming Languages -- C++" — listed by cppreference's history page as the C++26 "final draft". |
| 16 July | N5054, next working draft (the one whose PDF's Contents were checked for §3). |
| 23 October | **ISO DIS ballot on ISO/IEC DIS 14882 (Ed 8) closed — Disapproved.** 12 of 20 votes in favour (60%) against the required two-thirds (14 needed); 9 of 22 votes against (41%) against the allowed maximum of 25% (5 allowed). National bodies voting against: Denmark, Finland, Iran, Italy, Japan, Luxembourg, Romania, Spain, Sweden. France and Ireland abstained with comments; Poland and the United States abstained. The dominant objection was the **contracts** feature. |
| 24 October | Result announced (Robert Seacord, via Train IT blog). |
| 16–21 November | Búzios (Brazil) WG21 meeting. A poll to remove contracts did not reach consensus. On **21 November 2026** WG21 "completed technical work on C++26 for a second time" (Sutter), voting **111 in favour, 9 opposed, 8 abstaining (92.5%)** to reship C++26 with changes: P4451R2 (an always-enforced contract label), P4466R2, P4453R1 and P3861R1. |
| 15 December | N5070, latest "Working Draft, Programming Languages -- C++" in the 2026 papers index. |

Next step per Herb Sutter's trip report: the first DIS "was not approved" and was "sent back to the ISO C++ committee with additional international comments to address"; the revised document is "anticipated to be sent out for its second international approval (DIS) ballot and final editorial work" and "anticipated to be published in the near future by ISO". No dates were given, and no separate FDIS stage is mentioned. Train IT notes that after a failed DIS, ISO's options include a revised enquiry draft with an 8-week vote, a revised committee draft, a technical specification, or cancellation, and that the SC22 chair chooses. One participant (Daveed Vandevoorde, quoted by Train IT) suggested that if the vote slips into 2027, the name "C++27" might be more appropriate — a suggestion only, not a decision.

**Date discrepancy:** Wikipedia's C++26 article gives 13 October 2026 as the ballot close; Train IT, antoniocortes.com and the title snippet of paper P4433R1 ("On 23 October 2026, the DIS ballot for C++26 concluded") say **23 October 2026**. This note uses 23 October 2026.

---

## 2. Where to find it

### 2.1 Official published standard (ISO, paid)

iso.org blocks automated fetching (HTTP 403 Forbidden was returned for every ISO URL tried, by both WebFetch and curl), so the ISO catalogue URLs below were verified **indirectly**, via the pages that link to them (isocpp.org/std/the-standard, cppreference's history page) and search-engine results. **The published C++23 edition itself, however, was confirmed directly** from the official ISO/IEC preview PDF distributed by VDE Verlag (`https://assets.vde-verlag.de/iec-normen/preview-pdf/info_isoiec14882%7Bed7.0%7Den.pdf`): its cover reads "ISO/IEC 14882:2024(en)", "Seventh edition", "2024-10", "Programming languages -- C++", "© ISO/IEC 2024", and it includes the full Contents (clauses 1–33, Annexes A–E and the back matter). Their titles and status come from those secondary sources.

| Standard | ISO catalogue URL | Notes |
|---|---|---|
| C++23 | `https://www.iso.org/standard/83626.html` | Target of isocpp.org's "Purchase the C++23 official standard" link; ISO/IEC 14882:2024(en), "Seventh edition", 2024-10 — confirmed from the official ISO/IEC cover and Contents in the VDE Verlag preview PDF (see above). |
| C++26 (draft) | `https://www.iso.org/standard/91179.html` | ISO/IEC DIS 14882 — "Draft International Standard … in the enquiry phase with ISO members" (per search-engine result). Not a published standard. |
| C++20 | `https://www.iso.org/standard/79358.html` | ISO/IEC 14882:2020, 6th edition, published 2020-12. |
| C++03 | `https://www.iso.org/standard/38110.html` | ISO/IEC 14882:2003, 2nd edition, 2003-10-16. |

The ISO Online Browsing Platform (OBP) at `https://www.iso.org/obp/ui/` is the official preview site, also inaccessible to automated fetches (403).

### 2.2 WG21 and "Standard C++" (isocpp.org)

| URL | What it is |
|---|---|
| `https://isocpp.org/std` | Standardization landing page: links to status, the standard, the committee, standing documents, meetings. |
| `https://isocpp.org/std/the-standard` | "The current ISO C++ standard is C++23, formally ISO/IEC 14882:2024(E)"; purchase link; pointer to the GitHub draft for "in-progress C++26" materials; note that cppreference is unofficial. |
| `https://isocpp.org/std/status` | Status page: "C++26 work in progress"; C++23 and several TSes published; points to the schedule paper P1000 (`https://wg21.link/p1000`). (Content appears not to have been updated for the 2026 ballot events.) |
| `https://isocpp.org/std/the-committee` | WG21 organization, officers, working groups and study groups (§5.2). |
| `https://isocpp.org/std/the-life-of-an-iso-proposal` | The 12-stage (0–11) life cycle of a proposal. |
| `https://www.open-std.org/jtc1/sc22/wg21/` | The WG21 home page (official committee site), with links to papers, mailings, projects, issues lists. |

### 2.3 Free committee drafts on open-std.org

The committee's index of standards and drafts is `https://www.open-std.org/jtc1/sc22/wg21/docs/standards`. It lists published editions 1st (1998) through 6th (2020) and links one "draft for the … edition" per published standard.

| Draft | Date | URL (all checked: HTTP 200 unless noted) | Notes |
|---|---|---|---|
| **N5070** (latest working draft) | 2026-12-15 | `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2026/n5070.pdf` | Latest "Working Draft, Programming Languages -- C++" in the 2026 papers index. |
| N5071 | 2026-12-15 | 2026 papers index | Editors' Report accompanying N5070. |
| N5054 | 2026-07-16 | `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2026/n5054.pdf` | Working draft after the June 2026 Brno meeting; its PDF's "Contents" was extracted and checked for §3. |
| N5050 | 2026-06-01 | `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2026/n5050.pdf` | Listed by cppreference as the C++26 "final draft". |
| N5046 | 2026-05-12 | 2026 papers index | Working draft before the June meeting. |
| **N4950** (draft for C++23) | 2023-05-10 | `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2023/n4950.pdf` | "draft for the 2023 edition" on the standards index; HTML version at `https://timsong-cpp.github.io/cppwp/n4950/`. |
| N4861 (C++20 working draft) | 2020-04-08 | `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2020/n4861.pdf` | Working draft at the time of the C++20 DIS. |
| N4860 (C++20 DIS) | 2020-04-08 | `https://isocpp.org/files/papers/N4860.pdf` | Titled "Draft International Standard"; `…/papers/2020/n4860.pdf` returned 404, the isocpp.org mirror works. |
| N4849 (draft for C++20) | 2020-01-14 | `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2020/n4849.pdf` | "draft for the 2020 edition" on the standards index. |
| N4659 (draft for C++17) | 2017-03-21 | `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2017/n4659.pdf` | |
| N3797 (draft for C++14) | 2013 | `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2013/n3797.pdf` | |
| N3242 (draft for C++11) | 2011 | `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2011/n3242.pdf` | |
| N1316 (draft for the 2003 edition) | 2001 | `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2001/n1316/` | A directory, not a single PDF. |

### 2.4 The GitHub draft source

- `https://github.com/cplusplus/draft` — the public repository of C++ standard draft sources ("C++ standards drafts"), current branch `main`, with `source/`, `tools/`, `papers/`, `.github/`. The README notes the sources and generated documents are not ISO publications unless adopted by WG21; running `make` in `source/` builds `std.pdf`.
- `https://raw.githubusercontent.com/cplusplus/draft/main/source/std.tex` — the main LaTeX file; it `\include`s, in order: `front`, `intro`, `lex`, `basic`, `expressions`, `statements`, `declarations`, `modules`, `classes`, `overloading`, `templates`, `exceptions`, `preprocessor`, `lib-intro`, `support`, `concepts`, `diagnostics`, `memory`, `meta`, `utilities`, `containers`, `iterators`, `ranges`, `algorithms`, `strings`, `text`, `numerics`, `time`, `iostreams`, `threads`, `exec`, `grammar`, `limits`, `compatibility`, `future`, `uax31`, `ub`, `ifndr`, `back`. It contains file names only, not clause titles.
- Individual source files are fetchable raw, e.g. `…/source/intro.tex` (clauses 3–4, including `[intro.structure]`, `[syntax]`, `[intro.compliance]`) and `…/source/lib-intro.tex` (clause 16, including `[structure.specifications]`).

### 2.5 HTML renderings of drafts (convenient for reading and linking)

- `https://eel.is/c++draft/` — full HTML of the latest working draft, generated 2026-12-02 from commit `52a6c452fec27a8cc09f6930961ef26517006828` of the draft sources. Every clause has a URL equal to its stable name, e.g. `https://eel.is/c++draft/intro.scope`, `https://eel.is/c++draft/optional.observe`. Labels itself "Working Draft" and "not an ISO publication"; it does not display an N-number.
- `https://timsong-cpp.github.io/cppwp/n4950/` — HTML rendering of N4950 (C++23 draft), "Generated on 2024-02-11".
- `https://timsong-cpp.github.io/cppwp/n4868/` — HTML rendering of the C++20-era draft N4868, "Generated on 2020-10-18" (used below to show how numbering shifted).

### 2.6 Papers, mailings and issue lists

- **Papers repository:** `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/` with one directory per year (e.g. `…/papers/2026/`), each listing every P-numbered proposal and N-numbered committee document for that year's mailings, with titles and dates.
- **Short links:** `https://wg21.link/` (e.g. `https://wg21.link/p1000` resolves to the schedule paper; `https://wg21.link/P2900` etc.).
- **P-numbers** are proposals (P2900 contracts, P2996 reflection, P2300 senders/receivers, P1000 schedule); revisions are marked R0, R1, … . **N-numbers** are committee documents: working drafts ("N5070"), editors' reports ("N5071"), agendas, minutes, ballot documents ("N4860 Draft International Standard"), the business plan ("N5056"), the WG21 report to SC22 ("N5069").
- **Issue lists** (for defects): Core Language issues `https://www.open-std.org/jtc1/sc22/wg21/docs/cwg_active.html` and Library issues `https://cplusplus.github.io/LWG/lwg-active.html` (URLs surfaced by search results; not individually fetched).

### 2.7 Secondary reference: cppreference

`https://en.cppreference.com/` — unofficial wiki. Useful pages for standards evolution: `/w/cpp/language/history` (edition table and draft N-numbers), `/w/cpp/11`, `/w/cpp/14`, `/w/cpp/17`, `/w/cpp/20`, `/w/cpp/23`, `/w/cpp/26` (feature lists per version). Not authoritative.

---

## 3. Document structure

**Where this table of contents comes from.** The clause numbers, titles and stable names below are taken from fetched tables of contents, not from memory: (a) the eel.is/c++draft TOC of the current working draft (generated 2026-12-02, post-Búzios, reflecting the C++26 line of work); (b) the "Contents" of the N5054 PDF (2026-07-16), which confirms the same top-level list of clauses 1–33 and Annexes A–G; (c) the N4950 HTML/PDF (C++23 draft) and (d) the N4868 HTML (C++20-era draft), used in §3.6 to show numbering changes. Second-level subclause titles are from eel.is/c++draft; the subclauses 33.2–33.5 of clause 33 were **not retrieved** (the fetch showed only 33.1 and 33.6–33.9) and are not guessed here.

### 3.1 The plan of the document

Per `[intro.structure]` (current working draft):

- Clauses 1–15 (`[lex]` … `[cpp]`) describe the C++ programming language, with syntax given in the notation of 4.3 `[syntax]` and collected in Annex `[gram]` (Grammar summary).
- Clauses 16–33 (`[library]` … `[exec]`) and Annex D (`[depr]`) are "the library clauses": the C++ standard library, described in the form explained in clause 16 `[library]`.
- Annex B `[implimits]` "recommends lower bounds on the capacity of conforming implementations".
- Annex C `[diff]` summarises the evolution of C++ and the differences from C; Annex D `[depr]` describes compatibility features.
- Annex E `[uaxid]` describes how Unicode UAX #31 (identifier and pattern syntax) is applied.
- Annexes F `[ub]` and G `[ifndr]` (new in the current draft) catalogue core-language undefined behavior and "ill-formed, no diagnostic required" rules.

### 3.2 Core language clauses (1–15)

Titles and stable names exactly as in the current working draft TOC (unchanged in N5054); subclause list is the second level.

| # | Title | Stable name | Second-level subclauses | What it covers |
|---|---|---|---|---|
| 1 | Scope | `[intro.scope]` | — | States that the document specifies requirements for implementations of C++. |
| 2 | Normative references | `[intro.refs]` | — | The ten normative references: ISO/IEC 2382 (vocabulary); ISO 8601-1:2019; **ISO/IEC 9899:2024 (C)**; ISO/IEC/IEEE 9945:2009 (POSIX) with Cor 1:2013 and Cor 2:2017; ISO/IEC 60559 (floating-point arithmetic); ISO 80000-2 (mathematics); ECMA-262, 3rd ed. 1999 (ECMAScript); The Unicode Standard v15.1. |
| 3 | Terms and definitions | `[intro.defs]` | — | Defined terms used throughout, including *well-formed*, *ill-formed*, *undefined behavior*, *unspecified behavior*, *implementation-defined behavior*, *diagnostic message*. |
| 4 | General principles | `[intro]` | 4.1 Implementation compliance; 4.2 Structure of this document; 4.3 Syntax notation | How the document is to be read: conformance of implementations, diagnosable rules and diagnostics, the structure of the document, grammar notation. |
| 5 | Lexical conventions | `[lex]` | 5.1 Separate translation; 5.2 Phases of translation; 5.3 Characters; 5.4 Comments; 5.5 Preprocessing tokens; 5.6 Header names; 5.7 Preprocessing numbers; 5.8 Operators and punctuators; 5.9 Alternative tokens; 5.10 Tokens; 5.11 Identifiers; 5.12 Keywords; 5.13 Literals | How source text is turned into tokens: translation phases, character sets, tokens, identifiers, keywords and literals. |
| 6 | Basics | `[basic]` | 6.1 Preamble; 6.2 Declarations and definitions; 6.3 One-definition rule; 6.4 Scope; 6.5 Name lookup; 6.6 Splice specifiers; 6.7 Program and linkage; 6.8 Memory and objects; 6.9 Types; 6.10 Program execution; 6.11 Contract assertions | Foundational concepts: the ODR, scopes and lookup, linkage, objects and their lifetime, the type system, the abstract machine and execution, contract assertions (C++26). |
| 7 | Expressions | `[expr]` | 7.1 Preamble; 7.2 Properties of expressions; 7.3 Standard conversions; 7.4 Usual arithmetic conversions; 7.5 Primary expressions; 7.6 Compound expressions; 7.7 Constant evaluation | Value categories (lvalue, xvalue, prvalue), conversions, every expression form and operator, and constant evaluation. |
| 8 | Statements | `[stmt.stmt]` | 8.1 Preamble; 8.2 Label; 8.3 Expression statement; 8.4 Compound statement or block; 8.5 Selection statements; 8.6 Iteration statements; 8.7 Expansion statements; 8.8 Jump statements; 8.9 Assertion statement; 8.10 Declaration statement; 8.11 Ambiguity resolution | Statements: selection, iteration, expansion statements (C++26 `template for`), jumps, assertion statements, and grammar ambiguity resolution. |
| 9 | Declarations | `[dcl.dcl]` | 9.1 Preamble; 9.2 Specifiers; 9.3 Declarators; 9.4 Function contract specifiers; 9.5 Initializers; 9.6 Function definitions; 9.7 Structured binding declarations; 9.8 Enumerations; 9.9 Namespaces; 9.10 The using declaration; 9.11 The asm declaration; 9.12 Linkage specifications; 9.13 Attributes | Declaration syntax and semantics: specifiers, declarators, initialisers, functions, structured bindings, enums, namespaces, `using`, `asm`, linkage specifications, attributes. |
| 10 | Modules | `[module]` | 10.1 Module units and purviews; 10.2 Export declaration; 10.3 Import declaration; 10.4 Global module fragment; 10.5 Private module fragment; 10.6 Instantiation context; 10.7 Reachability | Modules: module units, export/import declarations, global and private module fragments, reachability. |
| 11 | Classes | `[class]` | 11.1 Preamble; 11.2 Properties of classes; 11.3 Class names; 11.4 Class members; 11.5 Unions; 11.6 Local class declarations; 11.7 Derived classes; 11.8 Member access control; 11.9 Initialization; 11.10 Comparisons | Class types: members, unions, inheritance, access control, initialisation, defaulted comparisons. |
| 12 | Overloading | `[over]` | 12.1 Preamble; 12.2 Overload resolution; 12.3 Address of an overload set; 12.4 Overloaded operators; 12.5 Built-in operators; 12.6 User-defined literals | Overload resolution, operator overloading, built-in operators, user-defined literals. |
| 13 | Templates | `[temp]` | 13.1 Preamble; 13.2 Template parameters; 13.3 Names of template specializations; 13.4 Template arguments; 13.5 Template constraints; 13.6 Type equivalence; 13.7 Template declarations; 13.8 Name resolution; 13.9 Template instantiation and specialization; 13.10 Function template specializations | Templates: parameters and arguments, constraints/concepts, name resolution, instantiation and specialisation. |
| 14 | Exception handling | `[except]` | 14.1 Preamble; 14.2 Throwing an exception; 14.3 Stack unwinding; 14.4 Handling an exception; 14.5 Exception specifications; 14.6 Special functions | `throw`, stack unwinding, handlers, exception specifications (`noexcept`), special functions. |
| 15 | Preprocessing directives | `[cpp]` | 15.1 Preamble; 15.2 Conditional inclusion; 15.3 Source file inclusion; 15.4 Resource inclusion; 15.5 Module directive; 15.6 Header unit importation; 15.7 Macro replacement; 15.8 Line control; 15.9 Diagnostic directives; 15.10 Pragma directive; 15.11 Null directive; 15.12 Predefined macro names; 15.13 Pragma operator | The preprocessor: `#include` (including `#embed` resource inclusion, C++26), `#if`, macro replacement, `#line`, `#error`, `#pragma`, predefined macros, `_Pragma`. |

### 3.3 Library clauses (16–33)

| # | Title | Stable name | Second-level subclauses | What it covers |
|---|---|---|---|---|
| 16 | Library introduction | `[library]` | 16.1 General; 16.2 The C standard library; 16.3 Method of description; 16.4 Library-wide requirements | How the library is described (see §4.5), use of the C standard library, headers, freestanding implementations, requirements on types (e.g. allocator, hash, swappable). |
| 17 | Language support library | `[support]` | 17.1 General; 17.2 Common definitions; 17.3 Implementation properties; 17.4 Arithmetic types; 17.5 Startup and termination; 17.6 Dynamic memory management; 17.7 Type identification; 17.8 Source location; 17.9 Exception handling; 17.10 Contract-violation handling; 17.11 Initializer lists; 17.12 Comparisons; 17.13 Coroutines; 17.14 Other runtime support; 17.15 C headers | Support for the language itself: `<limits>`, `<new>`, `<typeinfo>`, `<source_location>`, `<exception>`, `<coroutine>`, `<initializer_list>`, `<compare>`, C headers, etc. |
| 18 | Concepts library | `[concepts]` | 18.1 General; 18.2 Equality preservation; 18.3 Header `<concepts>` synopsis; 18.4 Language-related concepts; 18.5 Comparison concepts; 18.6 Object concepts; 18.7 Callable concepts | The `<concepts>` header: standard concepts such as `same_as`, `equality_comparable`, `copyable`, `invocable`. |
| 19 | Diagnostics library | `[diagnostics]` | 19.1 General; 19.2 Exception classes; 19.3 Assertions; 19.4 Error numbers; 19.5 System error support; 19.6 Stacktrace; 19.7 Debugging | `<exception>` classes, `<cassert>`, `<cerrno>`, `<system_error>`, `<stacktrace>`, and `<debugging>` (C++26). |
| 20 | Memory management library | `[memory]` | 20.1 General; 20.2 Memory; 20.3 Pointer tagging; 20.4 Smart pointers; 20.5 Types for composite class design; 20.6 Memory resources; 20.7 Class template `scoped_allocator_adaptor` | Allocators, `unique_ptr`/`shared_ptr`/`weak_ptr`, pointer tagging, `pmr` memory resources, etc. |
| 21 | Metaprogramming library | `[meta]` | 21.1 General; 21.2 Compile-time integer sequences; 21.3 Metaprogramming and type traits; 21.4 Reflection; 21.5 Compile-time rational arithmetic | `<type_traits>`, `<ratio>`, `<utility>` integer sequences, and the reflection library (`<meta>`, C++26). |
| 22 | General utilities library | `[utilities]` | 22.1 General; 22.2 Utility components; 22.3 Pairs; 22.4 Tuples; 22.5 Optional objects; 22.6 Variants; 22.7 Storage for any type; 22.8 Expected objects; 22.9 Bitsets; 22.10 Function objects; 22.11 Bit manipulation; 22.12 Header `<stdbit.h>` synopsis | `pair`, `tuple`, `optional`, `variant`, `any`, `expected`, `bitset`, `function`/`function_ref`/`copyable_function`, `<bit>`, `<stdbit.h>`, etc. |
| 23 | Containers library | `[containers]` | 23.1 General; 23.2 Requirements; 23.3 Sequence containers (…); 23.4 Associative containers; 23.5 Unordered associative containers; 23.6 Container adaptors; 23.7 Views | `vector`, `deque`, `list`, `forward_list`, `array`, `inplace_vector`, `hive`, `map`, `set`, `unordered_map`, `stack`, `queue`, `flat_map`/`flat_set` views, etc. |
| 24 | Iterators library | `[iterators]` | 24.1 General; 24.2 Header `<iterator>` synopsis; 24.3 Iterator requirements; 24.4 Iterator primitives; 24.5 Iterator adaptors; 24.6 Stream iterators; 24.7 Range access | Iterator concepts, traits, adaptors, stream iterators, `begin`/`end`/`size`/`data`. |
| 25 | Ranges library | `[ranges]` | 25.1 General; 25.2 Header `<ranges>` synopsis; 25.3 Range access; 25.4 Range requirements; 25.5 Range utilities; 25.6 Range factories; 25.7 Range adaptors; 25.8 Range generators | The `<ranges>` header: range concepts, views, adaptors, factories, generators. |
| 26 | Algorithms library | `[algorithms]` | 26.1 General; 26.2 Algorithms requirements; 26.3 Parallel algorithms; 26.4 Header `<algorithm>` synopsis; 26.5 Algorithm result types; 26.6 Non-modifying sequence operations; 26.7 Mutating sequence operations; 26.8 Sorting and related operations; 26.9 Header `<numeric>` synopsis; 26.10 Generalized numeric operations; 26.11 Specialized `<memory>` algorithms; 26.12 Specialized `<random>` algorithms; 26.13 C library algorithms | `<algorithm>`, `<numeric>`, execution policies (parallel algorithms) and special-purpose algorithms. |
| 27 | Strings library | `[strings]` | 27.1 General; 27.2 Character traits; 27.3 String view classes; 27.4 String classes; 27.5 Null-terminated sequence utilities | `char_traits`, `basic_string_view`, `basic_string`, `<cstring>`-style utilities. |
| 28 | Text processing library | `[text]` | 28.1 General; 28.2 Primitive numeric conversions; 28.3 Localization library; 28.4 Text encodings identification; 28.5 Formatting; 28.6 Regular expressions library; 28.7 Null-terminated sequence utilities | `<charconv>`, locale and `<locale>`, `<text_encoding>` (C++26), `<format>`/`<print>`, `<regex>`, null-terminated utilities. (This clause merges the former Localization and Regular expressions clauses — see §3.6.) |
| 29 | Numerics library | `[numerics]` | 29.1 General; 29.2 Numeric type requirements; 29.3 The floating-point environment; 29.4 Complex numbers; 29.5 Random number generation; 29.6 Numeric arrays; 29.7 Mathematical functions for floating-point types; 29.8 Numbers; 29.9 Basic linear algebra algorithms; 29.10 Data-parallel types; 29.11 C compatibility | `<cmath>`, `<complex>`, `<random>`, `<valarray>`, `<numbers>`, `<linalg>` (C++26), `<simd>` (C++26), C numeric headers. |
| 30 | Time library | `[time]` | 30.1 General; 30.2 Header `<chrono>` synopsis; 30.3 Cpp17Clock requirements; 30.4 Time-related traits; 30.5 Class template `duration`; 30.6 Class template `time_point`; 30.7 Clocks; 30.8 The civil calendar; 30.9 Class template `hh_mm_ss`; 30.10 12/24 hour functions; 30.11 Time zones; 30.12 Formatting; 30.13 Parsing; 30.14 Hash support; 30.15 Header `<ctime>` synopsis | `<chrono>`: durations, time points, clocks, calendar, time zones, formatting and parsing. |
| 31 | Input/output library | `[input.output]` | 31.1 General; 31.2 Iostreams requirements; 31.3 Forward declarations; 31.4 Standard iostream objects; 31.5 Iostreams base classes; 31.6 Stream buffers; 31.7 Formatting and manipulators; 31.8 String-based streams; 31.9 Span-based streams; 31.10 File-based streams; 31.11 Synchronized output streams; 31.12 File systems; 31.13 C library files | Iostreams (`cin`, `cout`, `fstream`, `stringstream`, `spanstream`, syncstream) and `<filesystem>`. |
| 32 | Concurrency support library | `[thread]` | 32.1 General; 32.2 Requirements; 32.3 Stop tokens; 32.4 Threads; 32.5 Atomic operations; 32.6 Mutual exclusion; 32.7 Condition variables; 32.8 Semaphore; 32.9 Coordination types; 32.10 Futures; 32.11 Safe reclamation | `thread`, `jthread`, atomics, mutexes, condition variables, semaphores, latches/barriers, futures, and hazard pointers/RCU ("safe reclamation", C++26). |
| 33 | Execution control library | `[exec]` | 33.1 General; *(33.2–33.5 not retrieved)*; 33.6 Schedulers; 33.7 Receivers; 33.8 Operation states; 33.9 Senders | The C++26 `std::execution` library (senders/receivers, schedulers, operation states). **Subclauses 33.2–33.5 could not be retrieved from the fetched TOC and are not guessed here.** |

Earlier drafts had separate clauses for "Atomic operations library" and "Thread support library" (C++20) or "Regular expressions library" and "Localization library" (C++23); see §3.6.

### 3.4 Annexes

Designations are from the eel.is/c++draft pages for each annex (current working draft). The N4868 and N4950 HTML tables of contents give the designations for the older drafts noted below.

| Annex | Designation (current draft) | Title | Stable name | Content |
|---|---|---|---|---|
| A | informative | Grammar summary | `[gram]` | A summary of the C++ grammar, "intended to be an aid to comprehension" (`[gram]`); it accepts a superset of valid C++ and relies on disambiguation rules. |
| B | informative *(was normative in the C++20 and C++23 drafts)* | Implementation quantities | `[implimits]` | Recommended lower bounds on implementation limits (with bracketed suggested minimum values). |
| C | informative | Compatibility | `[diff]` | Evolution of C++ since its first published description, and detailed differences between C++ and C. |
| D | **normative** | Compatibility features | `[depr]` | "features of this document that are specified for compatibility with existing implementations" (`[depr]`). |
| E | informative | Conformance with UAX #31 | `[uaxid]` | How Unicode Standard Annex #31 (identifier and pattern syntax) is applied to C++. |
| F | informative | Core undefined behavior | `[ub]` | New in the current draft: catalogues undefined behavior explicitly named in the core-language clauses (`[intro]`–`[cpp]`), with cross-references, summaries and examples. |
| G | informative | Ill-formed, no diagnostic required | `[ifndr]` | New in the current draft: catalogues core-language rules introduced by phrases such as "no diagnostic is required". |

### 3.5 Back matter

Unnumbered material listed in the TOC: **Bibliography**; **Index**; **Index of grammar productions**; **Index of library headers**; **Index of library names**; **Index of library concepts**; **Index of implementation-defined behavior**. The published standard also has a Foreword and Introduction (the working draft lists both at the front).

### 3.6 How clause numbering has shifted (C++20 → C++23 → current C++26-line draft)

The first sixteen clauses are stable, but library numbering has changed substantially. Comparing the three fetched TOCs:

| Topic | C++20-era draft (N4868 HTML, 2020-10-18) | C++23 draft (N4950 HTML/PDF, 2023–2024) | Current working draft (eel.is 2026-12-02; N5054) |
|---|---|---|---|
| Library introduction | 16 | 16 | 16 |
| Language support library | 17 | 17 | 17 |
| Concepts library | 18 | 18 | 18 |
| Diagnostics library | 19 | 19 | 19 |
| General utilities library | **20** | **22** | **22** |
| Strings library | **21** | **23** | **27** |
| Containers library | **22** | **24** | **23** |
| Iterators library | **23** | **25** | **24** |
| Ranges library | **24** | **26** | **25** |
| Algorithms library | **25** | **27** | **26** |
| Numerics library | **26** | **28** | **29** |
| Time library | **27** | **29** | **30** |
| Localization library | **28** | **30** | folded into 28 Text processing (28.3) |
| Input/output library | **29** | **31** | **31** |
| Regular expressions library | **30** | **32** | folded into 28 Text processing (28.6) |
| Atomic operations library | **31** | — (merged into concurrency) | — (32.5 Atomic operations) |
| Thread support library | **32** | **33 Concurrency support library** | **32 Concurrency support library** |
| Text processing library | — | — | **28** (new umbrella clause) |
| Execution control library | — | — | **33** (new) |
| Memory management library | — | **20** (new) | **20** |
| Metaprogramming library | — | **21** (new) | **21** |
| Annexes | A–D | A–E (E added) | A–G (F, G added; B changed to informative per eel.is) |

The C++23 column above matches the published standard: the Contents of the official ISO/IEC 14882:2024(en) preview PDF lists clauses 1–33 with the same titles (… 20 Memory management library … 22 General utilities library, 23 Strings library, 24 Containers library, 25 Iterators library, 26 Ranges library, 27 Algorithms library, 28 Numerics library, 29 Time library, 30 Localization library, 31 Input/output library, 32 Regular expressions library, 33 Concurrency support library), Annexes A–E, and the same back matter (Bibliography; Index; Index of grammar productions; Index of library headers; Index of library names; Index of library concepts; Index of implementation-defined behavior).

Consequences for readers: a clause number alone is not a reliable citation across editions (e.g. "[basic]" and "[expr]" are stable, but "clause 22" meant Containers in C++20 and General utilities in C++23 and the current draft, while Containers moved from 22 in C++20 to 24 in C++23 to 23 in the current draft). Use the bracketed **stable names** (`[basic.def.odr]`, `[optional.observe]`, …) instead; they exist precisely to survive renumbering (§4.3).

---

## 4. How the standard is written

### 4.1 Normative wording and degrees of requirement

The standard is written in ISO "shall" language addressed to implementations and to programs. Key distinctions, mostly from `[intro.compliance]`, `[intro.defs]` and `[syntax]` (current working draft, via eel.is/c++draft):

- **"shall"** — a requirement. Requirements on programs define what a well-formed program is; requirements on implementations define conformance.
- **Diagnosable rules and ill-formed programs.** `[intro.compliance]` says the set of diagnosable rules consists of all syntactic and semantic rules in the document, except rules explicitly stated to require "no diagnostic" or whose violation is described as "undefined behavior". When a diagnosable rule is violated, "a conforming implementation shall issue at least one diagnostic message". Violating a rule that says *no diagnostic is required* makes the program ill-formed with no obligation on the implementation (IFNDR; Annex G catalogues the core-language cases).
- **Ill-formed / well-formed.** A *well-formed* program is one constructed according to the syntax and semantic rules; an *ill-formed* program is a program that is not well-formed (`[intro.defs]`).
- **Undefined behavior** — "behavior for which this document imposes no requirements" (`[intro.defs]`). Nothing is guaranteed. Annex F catalogues core-language cases. (The library has its own preconditions whose violation is undefined behavior.)
- **Unspecified behavior** — behavior, for a well-formed program construct and correct data, that depends on the implementation; the implementation need not document which behavior occurs (`[intro.defs]`).
- **Implementation-defined behavior** — behavior that depends on the implementation *and* that each implementation must document (`[intro.defs]`; the index of implementation-defined behavior lists them all).
- **Conditionally-supported** — a construct whose support is optional; an implementation must document which conditionally-supported constructs it does not support (`[intro.compliance]`).
- **"may"** — permission; an implementation or program is allowed to do it, and no diagnostic is implied if it does not.
- **Extensions.** A conforming implementation may accept extensions, provided they do not alter the behavior of any well-formed program; programs that use such extensions and are ill-formed according to the document must still be diagnosed (`[intro.compliance]`).
- **The "as if" rule.** Conforming implementations are required to emulate only the observable behavior of the abstract machine (`[intro.compliance]`); they may optimise freely as long as the observable behavior is unchanged. In library clauses, "Equivalent to" has a precise meaning (§4.4).

### 4.2 Grammar notation (EBNF style)

Clause 4.3 `[syntax]` defines the notation (quotes from `[syntax]`, current working draft):

- Nonterminals ("syntactic categories") are shown in **italic, sans-serif type**; terminals are "literal words and characters in constant width type".
- An optional symbol carries the subscript **opt** ("An optional terminal or non-terminal symbol is indicated by the subscript 'opt'").
- Alternatives are listed on separate lines, or, for long sets, introduced by the phrase "one of"; continued alternatives are indented.
- Naming conventions: `X-name` is an identifier used where context determines its meaning; `X-id` has no context-dependent meaning; `X-seq` is one or more X's without intervening delimiters; `X-list` is one or more X's separated by commas.
- The grammar is not a parser specification: it is ambiguous in places and the standard resolves ambiguity with separate rules (e.g. 8.11 Ambiguity resolution). **Annex A `[gram]`** collects the grammar but is informative and "intended to be an aid to comprehension", accepting a superset of valid C++.

### 4.3 Stable names and cross-references

Every clause and subclause carries a bracketed **stable name** next to its heading (e.g. 5.10 Tokens is `[lex.token]`, 6.3 is `[basic.def.odr]`). The Introduction of the draft (N5054, p. xi) explains that stable names "aid in the discussion and evolution of this document by serving as stable references to subclauses across editions that are unaffected by changes of subclause numbering."

In the text, cross-references appear as paragraph numbers with stable names, e.g. `[over.match]` or `[basic.def.odr]`, and individual paragraphs are cited as `[stable.name]/paragraph-number` (e.g. `[basic.def.odr]/14`). The eel.is HTML draft uses the stable names as URLs (`https://eel.is/c++draft/basic.def.odr`). **This is the citation form to use** — it survives renumbering between editions (see §3.6). Library *names* (e.g. `std::vector`, `operator==`) are a separate naming layer: they are the identifiers defined by the library clauses, while stable names label the clauses that specify them.

### 4.4 "Equivalent to", "as if", and the structure of detailed specifications

`[structure.specifications]` (clause 16.3 "Method of description") says each detailed specification contains: the name and brief description; a synopsis (class definition or function declaration); restrictions on template arguments if any; invariants; and function semantics.

When an **Effects** element says a function's semantics are **"Equivalent to"** a code sequence, the elements of the specification are interpreted as follows (current draft `[structure.specifications]`): *Constraints* and *Mandates* apply before the equivalent-to semantics; the code sequence's meaning is determined by the listed elements of the functions it invokes; the return value is specified by F's *Returns* element; and F's own *Throws*, *Postconditions*, or *Complexity* supersede any in the sequence. "Equivalent to" is thus normative, not illustrative — unlike *Notes* and *Examples*, which are informative commentary.

### 4.5 How a library clause is laid out

Per `[structure.specifications]` (current working draft), function-semantics descriptions use these elements, each appearing only when applicable (the draft lists them in this order):

| Element | Meaning (paraphrased from `[structure.specifications]`) |
|---|---|
| **Constraints** | Conditions for the function's participation in overload resolution; if not met, the function is silently non-viable. |
| **Mandates** | Conditions that, if not met, render the program ill-formed. |
| **Constant When** | Conditions required for a call to be a constant subexpression. |
| **Preconditions** | Conditions the function assumes hold when called; violation gives undefined behavior. |
| **Hardened preconditions** | Preconditions that a "hardened" implementation enforces with a terminating contract assertion; in a non-hardened implementation, violation is undefined behavior. |
| **Effects** | The actions the function performs. |
| **Synchronization** | Synchronization operations applicable to the function. |
| **Postconditions** | Conditions (observable results) established by the function. |
| **Result** | For a type specifier, the named type; for an expression, its type and value category. |
| **Returns** | The value(s) returned. |
| **Throws** | Exceptions thrown and the conditions that cause them. |
| **Complexity** | Time and/or space complexity. |
| **Remarks** | Additional semantic constraints. |
| **Error conditions** | Error conditions for error codes reported by the function. |

(A common shorthand speaks of "Synopsis / Description / Returns / Complexity / Remarks / Errors". The actual element vocabulary of the current draft is the table above; "Description" is the brief description accompanying the synopsis, and the older `Expects`/`Ensures` wording has been replaced by *Preconditions*/*Postconditions*.) Class descriptions group member functions in a fixed order: constructors and destructor; copying, moving and assignment; comparison operators; modifiers; observers; operators and other non-member functions.

### 4.6 Worked example: reading a library clause

Take **22.5.3.7 Observers `[optional.observe]`** in the current working draft (eel.is/c++draft/optional.observe), part of 22.5 Optional objects:

1. **Synopsis and signatures.** Each member begins with its declaration, e.g. for `operator bool`: `constexpr explicit operator bool() const noexcept;`. The signature tells you it is `constexpr`, `explicit`, `const`, and `noexcept` before you read any prose.
2. **Hardened preconditions.** For `operator*` and `operator->` the draft states the hardened precondition `has_value() is true` — calling them on an empty optional violates a precondition.
3. **Returns.** For `operator bool` and `has_value`, the *Returns* element reads "true if and only if *this contains a value" (ISO/IEC 14882 working draft, `[optional.observe]`, via eel.is/c++draft). That is the entire specification of the result.
4. **Effects and "Equivalent to".** For `value()`, the *Effects* element reads "Equivalent to: return has_value() ? val : throw bad_optional_access();" (same source). By §4.4, this code sequence is the normative definition: it returns the stored value or throws.
5. **Mandates.** `value_or(U&& v)` carries the mandate `is_copy_constructible_v<T> && is_convertible_v<U&&, T> is true` (lvalue overload): if it is false, the program is ill-formed.
6. **Remarks.** E.g. the remark that the function "is a constexpr function" (paraphrasing `[optional.observe]`).

Reading order that works well: signature → Constraints/Mandates (is this call even viable?) → Preconditions (what must I guarantee?) → Effects/Returns (what happens?) → Throws/Complexity/Remarks (performance, exceptions, caveats). Notes and Examples (not present in this clause) are informative only.

---

## 5. Editions and evolution

### 5.1 Editions of ISO/IEC 14882

Editions and dates from the open-std.org standards index, isocpp.org, cppreference's history page and Wikipedia; headline features from the cppreference version pages.

| Name | ISO designation | Edition | Published | Headline |
|---|---|---|---|---|
| C++98 | ISO/IEC 14882:1998 | 1st | 1998-09-01 | First ISO standard; Wikipedia's history lists templates, exceptions, namespaces, new casts and a Boolean type among the language features added before standardisation, and the STL container/iterator/algorithm model entered the standard library. |
| C++03 | ISO/IEC 14882:2003 | 2nd | 2003-10-16 | A minor update "incorporating the corrigendum" (open-std.org); Wikipedia: it "fixed problems identified in C++98". |
| C++11 | ISO/IEC 14882:2011 | 3rd | 2011-09-01 | Rvalue references and move semantics, lambdas, `auto`/`decltype`, variadic templates, `nullptr`, `constexpr`, scoped enums, range-`for`, multi-threading and atomics, smart pointers, unordered containers, `<chrono>`, `<regex>`, `<random>`, `<tuple>`. |
| C++14 | ISO/IEC 14882:2014 | 4th | 2014-12 (approved 18 Aug 2014) | Generic lambdas, return type deduction, variable templates, relaxed `constexpr`, binary literals and digit separators, `std::make_unique`, `std::integer_sequence`, `std::exchange`, `std::quoted`. |
| C++17 | ISO/IEC 14882:2017 | 5th | 2017-12 | Structured bindings, `if constexpr`, fold expressions, CTAD, inline variables, guaranteed copy elision, `std::optional`/`variant`/`any`/`string_view`/`filesystem`, parallel algorithms, `std::byte`, `to_chars`/`from_chars`, `[[nodiscard]]`. |
| C++20 | ISO/IEC 14882:2020 | 6th | 2020-12 | Concepts and constraints, modules, coroutines, ranges, `consteval`/`constinit`, designated initializers, three-way comparison `<=>`, `char8_t`, `std::format`, `std::span`, calendar and time zones, `std::jthread`, barriers/latches/semaphores. |
| C++23 | ISO/IEC 14882:2024 | 7th | 2024-10 | "Deducing `this`" (explicit object parameter), multidimensional subscript, static `operator()`/`operator[]`, `if consteval`, `#elifdef`/`#warning`, `size_t` literal suffix, `std::expected`, `std::mdspan`, `std::print`/`println`, `std::generator`, `std::flat_map`/`flat_set`, `std::stacktrace`, `std::move_only_function`, `std::to_underlying`, new range adaptors (`zip`, `enumerate`, `chunk`, `slide`, `stride`, …), the `std` and `std.compat` modules. |
| C++26 | ISO/IEC 14882:2026 (expected) | 8th ("Ed 8") | **Not yet published** — failed DIS ballot 23 Oct 2026; second DIS ballot pending after the 21 Nov 2026 Búzios decision. | See §5.3. |

Naming quirk: the marketing name uses the year the technical work was completed (C++23 work finished in 2023), while the ISO edition year is the publication year (ISO/IEC 14882:2024). isocpp.org: "formally ISO/IEC 14882:2024(E)". cppreference's history table dates the C++23 entry to 2023 and the C++26 entry to 2026.

### 5.2 How WG21 works

**Structure** (isocpp.org/std/the-committee, as of January 2026). WG21 works as a "three-stage pipeline" of subgroups acting with the authority of the convenor:

- **Stage 1 — Study Groups** (breakouts at meetings; some meet between meetings). Active: SG1 Concurrency; SG4 Networking; SG6 Numerics; SG7 Compile-time programming; SG9 Ranges; SG10 Feature Test; SG14 Game Development & Low Latency; SG15 Tooling; SG16 Unicode; SG17 EWG Incubator; SG18 LEWG Incubator; SG19 Machine Learning; SG20 Education; SG22 WG21/WG14 C and C++ Liaison; SG23 Safety and Security. Dormant: SG2 Modules, SG3 File System, SG5 Transactional Memory, SG8 Concepts, SG11 Databases, SG12 Undefined and Unspecified Behavior, SG13 HMI & I/O, SG21 Contracts.
- **Stage 2 — Design and target:** **EWG** (Core Language Evolution) and **LEWG** (Library Evolution Working Group).
- **Stage 3 — Wording and consistency:** **CWG** (Core Language Wording) and **LWG** (Library Wording).
- **Advisory groups:** Admin Group (AG), Direction Group (DG), ABI Review Group (ARG).
- **Meetings:** roughly three plenary meetings a year, hosted by national bodies; e.g. Croydon, UK (23–28 March 2026), Brno, Czechia (8–13 June 2026), Búzios, Brazil (16–21 November 2026), next Istanbul, Türkiye (March 2027, per N5057).

**The proposal pipeline** (isocpp.org/std/the-life-of-an-iso-proposal, stages 0–11):

1. Stage 0–2: an idea becomes a **design paper** presented to EWG or LEWG (a study group may be started).
2. Stage 3–4: the design group agrees a direction and asks for wording; wording is refined and approved by the design group.
3. Stage 5–6: the wording group (CWG/LWG) refines the text and forwards it to the **full committee (plenary)**, which adopts it into the **working draft**; an issues list is created.
4. Stage 7: the wording groups process issues and send changes back to plenary.
5. Stage 8–9: an **international comment ballot beyond the committee** (national bodies); the groups resolve the comments.
6. Stage 10: a **final approval ballot and/or publication**.
7. Stage 11: for a Technical Specification (TS), after feedback it may be proposed for adoption into the IS working draft, repeating stages 6–10.

**Documents.** Proposals are **P-numbered** papers (`P2900R14` etc.; `wg21.link/P2900` short URLs) revised through R0, R1, …; committee documents are **N-numbered** (working drafts, editors' reports, agendas, minutes, ballot documents). Papers are collected into mailings and indexed by year at `open-std.org/jtc1/sc22/wg21/docs/papers/YYYY/`.

**ISO ballots.** Inside ISO the draft goes through the Committee Draft (CD) and **Draft International Standard (DIS)** ballots by national bodies; in the general ISO process an approved DIS is followed by a Final Draft International Standard (FDIS) ballot before publication (the C++20 DIS documents are N4860 "Draft International Standard" and N4865 "Response to Editorial Comments: ISO/IEC DIS 14882"). Herb Sutter's report on C++26 mentions a second DIS approval ballot followed by final editorial work and publication, with **no separate FDIS stage mentioned**. For the C++26 DIS, Train IT reports the ISO rule applied: a DIS needs at least two-thirds of voting P-members in favour and no more than one quarter of all votes cast negative. After a failed DIS, ISO's options are a revised enquiry draft with an 8-week vote, a revised committee draft, a technical specification, or cancellation; the SC22 chair chooses among the first three with the secretariat and the WG21 convenor. Herb Sutter notes earlier C++ DIS ballots had always been unanimous; C++26's was the first not to pass unanimously (and, per Train IT, the first C++ DIS to fail).

### 5.3 C++26: status and headline features

**Status** — see §1.5 for the full timeline: technical work completed 28 March 2026 (Croydon); DIS ballot (ISO/IEC DIS 14882, Ed 8) closed 23 October 2026 and was disapproved over contracts; technical work recompleted 21 November 2026 at Búzios (111–9–8) after adding an always-enforced contract label (P4451R2) and three other changes; second DIS approval ballot pending as of 20 December 2026; **not yet published**. Nothing below is final until that ballot and publication complete.

**Headline language features** (from the cppreference C++26 page and Wikipedia; paper numbers as listed there):

- **Contracts** — `pre`, `post`, `contract_assert` (P2900; the always-enforced label P4451R2 added at Búzios).
- **Reflection** — `^^` / `[: :]`, annotations, `constexpr` reflection (P2996 and follow-ups), with library support in `<meta>`.
- **`#embed`** (P1967), **resource inclusion** as preprocessing directive 15.4.
- **Expansion statements** (`template for`, P1306), **pack indexing** (P2662), structured bindings introducing a pack (P1061).
- **`constexpr` exceptions** (P3068), **constexpr placement new** (P2747), constexpr structured bindings, constexpr virtual inheritance (P3533), constexpr cast from `void*`.
- **Erroneous behavior for uninitialized reads** with `[[indeterminate]]` (P2795); trivial infinite loops are no longer undefined behavior (P2809).
- Placeholder variables with no name (`_`, P2169); user-generated `static_assert` messages (P2741); `= delete("reason")` (P2573); variadic friends (P2893); structured binding declarations as conditions (P0963); attributes on structured bindings (P0609); removing deprecated array comparisons and deprecated enum arithmetic conversions; Oxford variadic comma (P3176).

**Headline library features** (cppreference C++26 page; Wikipedia):

- **New headers:** `<contracts>`, `<debugging>`, `<hazard_pointer>`, `<hive>`, `<inplace_vector>`, `<linalg>`, `<meta>`, `<rcu>`, `<simd>`, `<text_encoding>`, plus C compatibility headers `<stdbit.h>`, `<stdckdint.h>`.
- **Execution and concurrency:** the execution control library (`std::execution`, senders/receivers, P2300), coroutine task types (P3552), async scopes, parallel range algorithms, atomic reduction operations, constexpr `std::atomic`/`atomic_ref`, `std::philox_engine`.
- **Containers and utilities:** `std::inplace_vector` (P0843), `std::hive` (P0447), `std::optional<T&>` (P2988), `std::function_ref` (P0792), `std::copyable_function` (P2548), `std::mdspan::at()`, `std::submdspan()` (P2630), `std::indirect`/`std::polymorphic` (P3019), `std::constant_wrapper`, `std::is_within_lifetime`, `std::is_virtual_base_of`, saturation arithmetic (P0543), 2022 SI prefixes on `std::ratio` (P2734).
- **Text and I/O:** `std::text_encoding` (P1885), `std::format` extensions (formatting pointers, dynamic format strings, `path` formatting), constexpr formatting, arithmetic `to_string` via `std::format`, `std::println()` blank line.
- **Numerics:** `<simd>` data-parallel types (P1928), `<linalg>` BLAS-based linear algebra (P1673), SIMD math/bit/permutation operations.
- **Ranges:** `std::views::concat` (P2542), `cache_latest_view`, `generate_random`, `indices`, constexpr stable sorting, list-initialization for algorithms.
- **Hardening:** standard library hardening (P3471) and expanded freestanding library; `std::weak_ptr` as unordered-associative key; more `constexpr` containers.
- **Removed/deprecated:** deprecated Unicode conversion facets and `std::wstring_convert`, `std::strstream`-era facilities, `std::allocator::is_always_equal`, no-argument `basic_string::reserve()`; `std::memory_order::consume` deprecated; `std::is_trivial` deprecated.
- **Deferred/removed from C++26:** trivial relocatability was removed and deferred (Wikipedia).

**[unverified] caveats for C++26:** the exact feature set and paper revision numbers are those listed by cppreference (a wiki) and Wikipedia at the time of fetching; cppreference marks its C++26 page incomplete, several paper numbers appear only in compiler-support tables, and the draft is still subject to the second DIS ballot. The always-enforced-label paper P4451R2 is reported by Herb Sutter as "Early Adoption of an Always-Enforced Label" (his report also mentions P3400R5 for C++29). Some listed items (e.g. "Selectively transparent using-declarators", "Early adoption of an always-enforced label", "Const-ification of splice expressions in contract assertions") are the Búzios ballot-resolution changes.

---

## 6. Related specifications

- **The C standard, ISO/IEC 9899** — the primary normative reference: clause 2 `[intro.refs]` cites **ISO/IEC 9899:2024** (C23, fifth edition, published 2024-10; public draft N3220 via WG14). The C++ library incorporates the C standard library (clause 16.2 `[library.c]`, clause 17.15 C headers, clause 31.13 C library files), and Annex C `[diff]` explains the differences between C++ and C. WG14 is the C committee; SG22 is the WG21/WG14 liaison group.
- **Other normative references in clause 2** (current draft): ISO/IEC 2382 (vocabulary), ISO 8601-1:2019 (date/time), ISO/IEC/IEEE 9945:2009 (POSIX) with Cor 1:2013 and Cor 2:2017, ISO/IEC 60559 (floating-point arithmetic), ISO 80000-2 (mathematics), ECMA-262 3rd ed. 1999 (ECMAScript), The Unicode Standard v15.1.
- **The C++ ABI is not part of ISO 14882.** The standard specifies language semantics and library interfaces, not binary layout, name mangling, exception unwinding tables or calling conventions. In practice two ABIs dominate:
  - **Itanium C++ ABI** (`https://itanium-cxx-abi.github.io/cxx-abi/`) — "an ABI for C++" initially developed for the Itanium architecture but "not platform-specific"; it gives "precise rules for implementing the language" so separately compiled parts interoperate. It covers object layout, virtual function handling, object construction/destruction, exception handling, the template instantiation model, name mangling and the runtime library interface. It "is used as the standard C++ ABI for many major operating systems on all major architectures" and implemented by GCC and Clang; development happens in the GitHub repository `itanium-cxx-abi/cxx-abi`; the overview page is marked "Revised March 14, 2017"; the core document is still labelled a draft.
  - **Microsoft C++ ABI** — Microsoft's own conventions for MSVC on Windows, documented on Microsoft Learn: "Overview of x64 ABI conventions" (`https://learn.microsoft.com/en-us/cpp/build/x64-software-conventions`), the x64 calling convention (`https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention`), decorated names, and separate ARM64/ARM64EC ABI pages. (URLs surfaced by search results; not individually fetched.)
- **Separate library standard:** none found — see §1.3. The library remains part of ISO/IEC 14882.
- **What the standard does not cover:** build systems and dependency management; compiler command-line interfaces and flags; the physical layout of executables, debug information, and the ABI (above); operating-system APIs beyond the thin C/POSIX/ECMAScript references; package distribution; quality-of-implementation matters such as diagnostic wording, optimisation levels, or implementation limits beyond the recommended quantities in Annex B. Conformance is defined only in terms of the requirements the document places on implementations (`[intro.compliance]`).

---

## 7. Glossary

Definitions are condensed from the current working draft (`[intro.defs]` and the cited clauses, via eel.is/c++draft); short quoted phrases are the draft's own.

| Term | One-line definition |
|---|---|
| **Well-formed** | A program constructed according to the syntax and semantic rules of the standard (`[intro.defs]`). |
| **Ill-formed** | A program that is not well-formed (`[intro.defs]`); the rule violated determines whether a diagnostic is required. |
| **Diagnostic message** | A message belonging to an implementation-defined subset of the implementation's output messages (`[intro.defs]`). |
| **Diagnosable rule** | A syntactic or semantic rule whose violation requires a conforming implementation to issue at least one diagnostic message (`[intro.compliance]`). |
| **IFNDR (ill-formed, no diagnostic required)** | The program is ill-formed but the standard places no requirement on implementations with respect to it (`[intro.compliance]`); Annex G catalogues core-language cases. |
| **Undefined behavior (UB)** | "behavior for which this document imposes no requirements" (`[intro.defs]`); Annex F catalogues core-language cases. |
| **Unspecified behavior** | Behavior, for a well-formed program construct and correct data, that depends on the implementation (`[intro.defs]`); it need not be documented. |
| **Implementation-defined behavior** | Behavior that depends on the implementation and that each implementation documents (`[intro.defs]`). |
| **Conditionally-supported** | A construct whose support is optional; an implementation must document those it does not support (`[intro.compliance]`). |
| **Object** | An entity created by a definition, a new-expression, an operation that implicitly creates objects, a union member change, or a temporary (`[intro.object]`). |
| **Value category** | The property of an expression that classifies it as a glvalue or a prvalue (`[basic.lval]`). |
| **Glvalue** | An expression whose evaluation determines the identity of an object, function, non-static data member, or direct base class relationship (`[basic.lval]`). |
| **Prvalue** | An expression whose evaluation initializes an object or computes the value of an operand of an operator (`[basic.lval]`). |
| **Xvalue** | A glvalue that denotes an object whose resources can be reused, usually because it is near the end of its lifetime (`[basic.lval]`). |
| **Lvalue** | A glvalue that is not an xvalue (`[basic.lval]`). |
| **Rvalue** | A prvalue or an xvalue (`[basic.lval]`). |
| **Lifetime** | A runtime property of an object or reference (`[basic.life]`); the period during which it exists. |
| **Storage duration** | Static, thread, automatic or dynamic, determined by the construct used to create the object (`[basic.stc.general]`). |
| **Linkage** | A name has external, module, internal or no linkage (`[basic.link]`). |
| **TU-local** | An entity with internal linkage, or one of the other TU-local categories of `[basic.link]`; it cannot be named outside its translation unit. |
| **ODR (one-definition rule)** | "No translation unit shall contain more than one definition of any definable item" (`[basic.def.odr]`), plus the conditions for identical definitions across translation units. |
| **Translation unit** | A source file together with the headers and source files it includes, after preprocessing (`[lex.separate]`, `[lex.phases]`); the ODR is stated per translation unit. |
| **Template instantiation** | "The act of instantiating" a template specialization is referred to as template instantiation; a specialization may be implicitly or explicitly instantiated (`[temp.spec]`). |
| **Specialization** | A class, function, variable or member produced from a template — instantiated or explicitly specialized (`[temp.spec]`). |
| **Concept / constraint** | A *constraint* is "a sequence of logical operations and operands that specifies requirements on template arguments" (`[temp.constr]`); concepts are the named requirements built from them (13.5 Template constraints). |
| **Overload resolution** | The mechanism for selecting the best function to call from the candidate functions given the argument expressions (`[over.match.general]`). |
| **ADL (argument-dependent name lookup)** | Lookup of an unqualified function name in the namespaces associated with the argument types (`[basic.lookup.argdep]`). |
| **`constexpr`** | Specifier declaring that a function or variable can be used in constant expressions; a `constexpr` variable is const and must be constant-initializable (`[dcl.constexpr]`). |
| **`consteval`** | Specifier declaring an *immediate function*, which must be evaluated at compile time (`[dcl.constexpr]`). |
| **`constinit`** | Specifier requiring a static- or thread-storage-duration variable to be constant-initialized; otherwise the program is ill-formed (`[dcl.constinit]`). |
| **`noexcept`** | An exception specification stating that a function cannot exit via an exception ("non-throwing exception specification"); otherwise it is "potentially-throwing" (`[except.spec]`). |
| **Incomplete type** | An incompletely-defined object type or cv `void` — e.g. a class declared but not defined, or an array of unknown bound (`[basic.types]`). |
| **Module** | A *module unit* is a translation unit containing a module-declaration; a *named module* is the collection of module units with the same module-name (`[module.unit]`). |
| **Header unit** | A translation unit formed by applying translation phases 1–7 to an importable header nominated by an import-declaration (`[module.import]`). |

---

## 8. Sources

All fetched 2026-12-20. "OK" = fetched successfully; "403" = refused automated fetch.

### Primary / committee sources

| URL | What it supports |
|---|---|
| `https://isocpp.org/std/the-standard` | OK. "The current ISO C++ standard is C++23, formally ISO/IEC 14882:2024(E)"; purchase link → iso.org/standard/83626.html; GitHub draft for in-progress C++26 materials, "does not correspond to the final text"; cppreference "not authoritative". |
| `https://isocpp.org/std` | OK. Standardization landing page and links. |
| `https://isocpp.org/std/status` | OK. "C++26 work in progress"; C++23 and TSes published; P1000 schedule link. |
| `https://isocpp.org/std/the-committee` | OK. WG21 identity, officers (Jan 2026), three-stage pipeline, study-group list, advisory groups, national bodies. |
| `https://isocpp.org/std/the-life-of-an-iso-proposal` | OK. Stages 0–11; EWG/LEWG design groups, CWG/LWG wording groups, full committee, international comment ballot, final approval ballot. |
| `https://github.com/cplusplus/draft` | OK. Repository layout; `source/`, `tools/`; `make` → `std.pdf`; not ISO publications unless adopted by WG21. |
| `https://raw.githubusercontent.com/cplusplus/draft/main/source/std.tex` | OK. Include order of the draft's source files. |
| `https://raw.githubusercontent.com/cplusplus/draft/main/source/intro.tex` | OK. `[intro.structure]` text, `[syntax]` notation. |
| `https://raw.githubusercontent.com/cplusplus/draft/main/source/lib-intro.tex` | OK. `[structure.specifications]` element list and "Equivalent to" rules. |
| `https://www.open-std.org/jtc1/sc22/wg21/docs/standards` | OK. Published editions 1st–6th with dates; linked drafts N1316, N3242, N3797, N4659, N4849, N4950. |
| `https://www.open-std.org/jtc1/sc22/wg21/docs/projects` | OK. WG21 project history; 1998-09-01 publication; no split/parts listed. |
| `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2026/` | OK. 2026 papers index: N5046, N5050, N5054, N5056, N5069, N5070 (2026-12-15), N5071; P4443R0 "Proposed resolution after DIS 14882 (Ed 8) ballot", P4465R0, P4476R0; P1000R7/R8. |
| `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2023/` | OK. N4950 "Working Draft, Standard for Programming Language C++" (2023-05-10), N4951; Library Fundamentals TS drafts (N4939/N4948). |
| `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2020/` | OK. N4860 "Draft International Standard" (2020-04-08), N4861 working draft (2020-04-08), N4849, N4865 "Response to Editorial Comments: ISO/IEC DIS 14882". |
| `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2026/n5054.pdf` | OK (PDF downloaded, text extracted with pdftotext). N5054 front page ("Working Draft … early draft"), Contents (clauses 1–33, Annexes A–G), Introduction stable-name paragraph. |
| `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2026/n5070.pdf`, `…/n5050.pdf`, `…/n5046.pdf` | HTTP 200 (existence). |
| `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2023/n4950.pdf` | HTTP 200 (PDF). |
| `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2020/n4861.pdf` | HTTP 200 (PDF). |
| `https://isocpp.org/files/papers/N4860.pdf` | HTTP 200 (C++20 DIS mirror). |
| `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2017/n4659.pdf`, `…/2013/n3797.pdf`, `…/2011/n3242.pdf` | HTTP 200 (older published drafts). |
| `https://timsong-cpp.github.io/cppwp/n4950/` | OK. HTML of N4950, generated 2024-02-11; C++23 draft TOC. |
| `https://timsong-cpp.github.io/cppwp/n4868/` | OK. HTML of C++20-era draft N4868, generated 2020-10-18; TOC used for numbering comparison. |

### The current working draft (eel.is/c++draft)

| URL | What it supports |
|---|---|
| `https://eel.is/c++draft/` | OK. Full TOC, generated 2026-12-02 from commit `52a6c452fec27a8cc09f6930961ef26517006828`; "Working Draft", "not an ISO publication". Clauses 1–33 and Annexes A–G; second-level subclauses. |
| `…/intro.scope`, `…/intro.structure`, `…/intro.compliance`, `…/syntax` | OK. Scope text; structure of the document; diagnosable rules/diagnostics/extensions; grammar notation. |
| `…/intro.refs` | OK. Ten normative references. |
| `…/defns.well.formed`, `…/defns.ill.formed`, `…/defns.diagnostic`, `…/defns.undefined`, `…/defns.unspecified`, `…/defns.impl.defined` | OK. Definitions quoted in §4.1 and §7. |
| `…/description` (`[structure.specifications]`) | OK. Library description elements, "Equivalent to" rules (source also read from `…/draft/main/source/lib-intro.tex`). |
| `…/basic.lval`, `…/basic.def.odr`, `…/basic.life`, `…/intro.object`, `…/basic.stc.general`, `…/basic.link`, `…/basic.types`, `…/temp.constr`, `…/temp.spec`, `…/over.match.general`, `…/basic.lookup.argdep`, `…/dcl.constexpr`, `…/dcl.constinit`, `…/except.spec`, `…/lex.separate`, `…/module.unit`, `…/module.import` | OK. Glossary definitions (§7). |
| `…/gram`, `…/implimits`, `…/diff`, `…/depr`, `…/uaxid`, `…/ub`, `…/ifndr` | OK. Annex titles, designations (informative/normative) and opening text. |
| `…/text.general`, `…/time.general`, `…/input.output.general`, `…/thread.general`, `…/exec.general` | OK. Subclause lists for clauses 28–33 (clause 33 only partially: 33.1, 33.6–33.9 shown). |
| `…/optional.observe` | OK. Worked example in §4.6 (22.5.3.7 Observers). |

### Secondary sources: status, news, reference

| URL | What it supports |
|---|---|
| `https://herbsutter.com/2026/11/21/c26-is-done-again-trip-report-november-2026-iso-c-standards-meeting-buzios-brazil/` | OK. Búzios meeting, 21 Nov 2026 recompletion; votes 111–9–8 (92.5%), earlier 100–14–12 (Feb 2025) and 114–12–3 (Mar 2026); papers P4451R2, P4466R2, P4453R1, P3861R1; second DIS approval ballot; "near future" publication; C++29 papers; next meeting Istanbul March 2027. |
| `https://train-it.eu/blog/cpp26-contracts-the-ballot-result/` | OK. DIS ballot thresholds; options after a failed DIS; 12-week comment period; "Balloting has completed for C++26. Unfortunately it was Disapproved"; says the standard remains ISO/IEC 14882:2024 until a new edition appears; date 23 October 2026; Vandevoorde's "C++27" remark. |
| `https://antoniocortes.com/en/cpp26-votacion-iso/` | OK. Vote counts 12/20 (60%) and 9/22 (41%); list of No votes; abstentions; announced 24 October 2026. |
| `https://en.wikipedia.org/wiki/C%2B%2B26` | OK. 28 March 2026 shipment; DIS failure 60% vs 66.67%; national bodies; Búzios second finalisation 21 November 2026; headline features; trivial relocatability deferred. (Gives 13 October 2026 as ballot close — conflicts with other sources.) |
| `https://en.wikipedia.org/wiki/C%2B%2B` | OK. Version table with ISO designations; C++98/C++03 descriptions; C++23 release date 19 October 2024. |
| `https://en.cppreference.com/w/cpp/26` | OK. C++26 feature lists, new headers, paper numbers, compiler support. |
| `https://en.cppreference.com/w/cpp/23`, `…/20`, `…/17`, `…/14`, `…/11` | OK. Headline features per edition (§5.1). |
| `https://en.cppreference.com/w/cpp/language/history` | OK. Edition table and draft N-numbers (N4860, N4950, N5050, N5070). |
| `https://itanium-cxx-abi.github.io/cxx-abi/` | OK. Itanium C++ ABI description, coverage, adoption by GCC/Clang, "Revised March 14, 2017". |
| `https://learn.microsoft.com/en-us/cpp/build/x64-software-conventions`, `…/x64-calling-convention` | Surfaced by search results only (not individually fetched). Microsoft x64 ABI documentation. |
| `https://www.iso.org/standard/83626.html`, `…/79358.html`, `…/91179.html`, `…/38110.html`, `…/obp/ui/`, `https://webstore.ansi.org/preview-pages/BSI/preview_30442961.pdf` | **403 Forbidden** to automated fetch. ISO catalogue URLs and their content are reported via isocpp.org, cppreference and search-engine results; the ANSI/BSI preview returned 403 as well. |
| `https://assets.vde-verlag.de/iec-normen/preview-pdf/info_isoiec14882%7Bed7.0%7Den.pdf` | OK (official ISO/IEC preview PDF distributed by VDE Verlag; text extracted with pdftotext). Cover: "ISO/IEC 14882:2024(en)", "Seventh edition", "2024-10", "© ISO/IEC 2024"; full Contents: clauses 1–33 (same titles as the C++23 column of §3.6), Annexes A–E, Bibliography, Index and indexes. Direct confirmation of the latest published edition. |
| Search results for "ISO/IEC TS 19568" | Confirms ISO/IEC TS 19568:2015, :2017 and :2024, "Programming Languages — C++ Extensions for Library Fundamentals" (iso.org/standard/65238.html, /70587.html, /86293.html), the separate TS noted in §1.3. |
| `https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2026/n5056.pdf`, `…/n5069.pdf` | Fetched but text not reliably extractable via the fetch tool; not relied upon. |
| `https://www.open-std.org/jtc1/sc22/wg21/docs/cwg_active.html`, `https://cplusplus.github.io/LWG/lwg-active.html`, `https://wg21.link/p1000`, `https://wg21.link/` | URLs surfaced by search/isocpp pages; `wg21.link/p1000` returned HTTP 200; the others not individually fetched. |
| Search results for paper P4433R1 ("Do not remove Contracts from C++26") | Title snippet "On 23 October 2026, the DIS ballot for C++26 concluded" corroborating the ballot close date. |

---

## 9. Unverified / could not confirm

1. **The 2023 "library split" into ISO/IEC 14882-1 (language) and ISO/IEC 14882-2 (library).** No evidence found in the ISO catalogue, open-std.org standards/projects/papers indexes, or web search. The evidence (single standard, "Seventh edition", "DIS 14882 (Ed 8)", N5070) points against it. See §1.3.
2. **ISO catalogue pages themselves.** iso.org returned HTTP 403 to every fetch attempt. The latest published edition **is** confirmed directly, but from the official ISO/IEC preview PDF distributed by VDE Verlag (cover: "ISO/IEC 14882:2024(en)", "Seventh edition", "2024-10"; full Contents), not from iso.org. The ISO catalogue mappings (`83626` = C++23, `79358` = C++20, `38110` = C++03), the wording for DIS 14882 (91179: "in the enquiry phase with ISO members") and the 2020/2003 edition dates come from isocpp.org, cppreference, open-std.org and search-engine snippets.
3. **C++26 DIS ballot close date.** Sources disagree: 23 October 2026 (Train IT, antoniocortes.com, P4433R1 snippet, ballot result announced 24 October) vs 13 October 2026 (Wikipedia). I used 23 October 2026.
4. **Second DIS ballot date and final publication date of C++26.** Not announced as of 20 December 2026; Herb Sutter's report says only that the revised document is "anticipated to be published in the near future by ISO". The "C++27" name is a suggestion by one participant, not a decision.
5. **C++26 headline feature list.** Taken from cppreference and Wikipedia; cppreference's C++26 page is marked incomplete, some paper numbers are from compiler-support tables, and the draft may still change in the second ballot. Whether every listed item survives to publication is unverified. Wikipedia's claim that C++26 was "officially shipped by WG21 on 28 March 2026" is corroborated for the date by Sutter's vote figures (114–12–3) but superseded by the Búzios reopening.
6. **Subclauses 33.2–33.5 of clause 33 (Execution control library)** could not be retrieved from the fetched TOC and are omitted rather than guessed.
7. **Annex designations.** The current-draft designations (A informative, B informative, C informative, D normative, E informative, F informative, G informative) are from the eel.is annex pages; the N5054 PDF text extracted did not include the annex title pages, so the change of Annex B from normative (in N4868/N4950 TOCs) to informative in the current draft is based on the eel.is pages alone.
8. **Microsoft ABI URLs** (learn.microsoft.com) were surfaced by search results but not individually fetched; **issue-list URLs** (cwg_active.html, lwg-active.html) were likewise not individually fetched.
9. **P1000 schedule details** (current IS schedule paper, revision R7/R8 listed in the 2026 papers index) were not fetched in full; isocpp.org's status page still describes "C++26 work in progress" and points to an older P1000 revision.
10. **Earlier-edition feature lists (C++98, C++03)** are thinner than later ones because the fetched sources (cppreference history, Wikipedia) give only brief descriptions for those editions.