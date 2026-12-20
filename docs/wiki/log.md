# Log

Append-only. New entries go at the top; existing entries are never edited or deleted. Format: `## [YYYY-MM-DD] <ingest | refresh | analysis | lint | restructure> | <short subject>`.

## [2026-12-20] lint | Full ground-truth audit across raw corpus, 50 wiki pages, and verification plan

- **Scope:** all 30 files in `docs/raw/`, `docs/SCHEMA.md`, `docs/llms.txt`, and all 50 files in `docs/wiki/`.
- **Resolved contradictions & factual fixes:** Alive2's `BugList.md` Z3 bug count unified at `24` (was `12` in round-1 `translation-validation.md`); CakeML's intermediate-language count corrected to `12` per ICFP 2016 (`cakeml.org` says "several", not `8`); VeRA clarified as Brown et al. PLDI 2020 Firefox SpiderMonkey range-analysis verification rather than register allocation; CompCert's ESOP 2012 Menhir `--coq` + Coq-proved `MenhirLib` LR(1) parser validator reconciled across older pages; TurboTV's ICSE 2024 authors and bounded loop-free scope propagated; C++20 clause 22 (`Containers`, vs `General utilities` in C++23), Annex E (`added in C++23`) vs F–G (`new in draft`), ISO 8601-1:2019 normative reference, and ECMAScript 7 language types (`Numeric (Number and BigInt)`) fixed; `js-to-csharp.md`, `js-to-java.md`, `js-to-php-lua.md`, `js-to-wasm.md`, `js-to-c-cpp.md`, `formal-assurance-levels.md`, `mechanised-semantics.md`, `verified-transformations.md`, `why-js-to-x-is-hard.md`, `aot-compilers.md`, `embedded-engines.md`, `test262-and-conformance-claims.md`, `spec-comparison.md`, and `specification-bodies.md` counts/classifications/links corrected; duplicate `## Sources` anchor in `index.md` split into `## Source pages` + closing `## Sources`.

## [2026-12-20] ingest | Ground-truth Rattle, AnTT, x86-model, and `babel` lane formal verification

- **Audited & ingested (4 raw documents):** `raw/formal-verification/rattle-deep-investigation.md`, `rattle-technical-deep-dive.md`, `rattle-key-learnings.md`, and `rattle-babel-js-common-research.md`, verified directly against `~/Documents/GitHub/rattle` (`795.71 MiB` excl. `.git`: `antt/` `500M`, `rattle/` `282M`, `x86-model/` `13M`; `40,533` `.antt` files, `7,643` `.rt` files, `2,037` `.rs` files, `643` `.lean` files) and `~/Documents/GitHub/babel` (`babel rattle-formal-verify`).
- **New source page:** `sources/rattle-compiler-verification.md`, cross-linked from `index.md`, `overview.md`, `docs/llms.txt`, `analyses/formal-verification-for-js-converters.md`, `concepts/formal-assurance-levels.md`, `concepts/mechanised-semantics.md`, `concepts/verified-transformations.md`, `concepts/compiler-trust-base.md`, `sources/verified-compilers.md`, and `sources/verified-source-to-source-latest.md`.

## [2026-12-20] lint | Venue wording: the 2026 RegExp mechanisation is POPL 2026, published in PACMPL

- **Correction to the entry below:** its "not PACMPL 2026" phrasing is inaccurate. The 2026 JavaScript regular-expression mechanisation (Barrière, Deng, Pit-Claudel, DOI 10.1145/3776710) is both a POPL 2026 distinguished paper and a PACMPL paper (*Proceedings of the ACM on Programming Languages*, 2026-01-08). The two raw deep-dive documents label the same DOI differently — `raw/formal-verification/javascript-engines-and-jit-verification.md` says PACMPL, `raw/formal-verification/latest-verified-compilers-2026.md` says POPL 2026 distinguished paper — and both labels are correct: PACMPL is the journal, POPL the conference. The earlier entry is left as written because the log is append-only.
- **Wording aligned:** `sources/javascript-engines-and-jit-verification.md` now names both labels; `concepts/mechanised-semantics.md` and `concepts/formal-assurance-levels.md` add PACMPL alongside POPL 2026.

## [2026-12-20] lint | Formal-verification deep-dive health check

- **Scope:** all 49 files under `wiki/` (48 pages with front matter plus this log) after the formal-verification deep-dive ingest.
- **Result:** 791 relative links (192 to raw documents, 599 between wiki pages) resolved; 0 broken links, 0 bad anchors, 0 orphans, 0 index summary drift. Every page has front matter with tags from the allowed set, an H1 matching its title, `updated: 2026-12-20`, and "Sources" and "Unverified" sections; every front-matter source path exists.
- **Fixed during the ingest:** a venue error — the JavaScript RegExp mechanisation (Barrière, Deng, Pit-Claudel) is a POPL 2026 distinguished paper, not PACMPL 2026, in `concepts/mechanised-semantics.md`; and three typos (Porfor → Porffor, OOSPLA2 → OOPSLA2, a double-slash raw link).
- **Claims:** every deep-dive figure (SafeJIT ~502,000 Lean lines for 6,808 lines of C; CertiGC 30,211 Rocq lines for 272 lines of C; R2C2 486 of 519; CompCert4Lean 1,091 statements reduced to `True`; the Re-Testing audit's 11 of 34 translators) is the paper's or document's own report; nothing was built or run.

## [2026-12-20] ingest | Formal verification deep dive: eight more research documents

- **Added:** eight raw documents under `raw/formal-verification/`, written by eight research agents at the user's request (a second pass on formal verification and language conversion): `latest-verified-compilers-2026.md`, `llm-assisted-translation-and-verification.md`, `cpp-csharp-java-formal-semantics.md`, `javascript-engines-and-jit-verification.md`, `verified-runtimes-and-gc.md`, `verified-source-to-source-latest.md`, `compcert-family-deep-dive.md`, `translation-validation-deep.md`. `raw/README.md` was not changed and does not list them.
- **Source pages (8):** `sources/latest-verified-compilers-2026.md`, `sources/llm-assisted-translation-and-verification.md`, `sources/cpp-csharp-java-formal-semantics.md`, `sources/javascript-engines-and-jit-verification.md`, `sources/verified-runtimes-and-gc.md`, `sources/verified-source-to-source-latest.md`, `sources/compcert-family-deep-dive.md`, `sources/translation-validation-deep.md`.
- **Updated:** the four concept pages — `concepts/formal-assurance-levels.md`, `concepts/mechanised-semantics.md` and `concepts/verified-transformations.md` gained a "What the 2026 deep dives add" section, and `concepts/compiler-trust-base.md` a 2026 trust-base table and sections — and the analysis `analyses/formal-verification-for-js-converters.md` (a "What the 2026 deep dives add" section, updated prerequisite, route, nine-item, reusable, cost and ladder sections, and a resolved parser contradiction). `index.md` (eight source lines, three concept summaries synced to their new front matter, raw-document count twenty-six, eight raw links), `overview.md` (opening, finding 6, "Where to start" rows, sources, unverified note), `docs/llms.txt` (counts, eight wiki lines, eight raw lines).
- **Headline findings:** SafeJIT (2026) is a Lean 4 proof that a speculating JIT engine for a JavaScript subset is memory-safe down to machine code ("never gets stuck", not ECMAScript correctness); CertiGC (2026) is a Rocq/VST-verified multi-generation collector; R2C2 (2026) proves C-to-Rust refinement per translation in Rocq; a verified Dafny-subset-to-CakeML compiler exists (CPP 2026); verified lexers and parsers arrived; CompCert 3.18 is the latest release and the 2026 Lean ports CompCert4Lean and VessaCC are agent-driven; Alive2 is still unverified with 101 LLVM and 24 Z3 bugs listed; Zero-Trust Formal Methods reports soundness defects in three proof checkers and five solvers. The verdict is unchanged: no verified translator between full real languages, no verified JavaScript parser, no mechanised C++ or C# semantics, and every JavaScript converter is tested only.
- **Contradiction resolved:** CompCert's parser status, recorded two ways in the round-1 documents, is settled by the deep dive — the parser is generated with `menhir --coq` from `cparser/Parser.vy` with the vendored MenhirLib validator; the unverified pre-parser remains. Still recorded, not resolved: CakeML's intermediate-language count, CertiRocq's C back end.
- **Not done:** nothing was built or run; nothing is committed.

## [2026-12-20] lint | Formal-verification ingest health check

- **Scope:** all 40 wiki pages after the formal-verification ingest.
- **Broken links:** none. **Orphans:** none — every page is linked from `index.md` and from at least one other page. **Sources:** every page has a "Sources" section whose links resolve. **Staleness:** every page is `updated: 2026-12-20`, the snapshot date of every raw document.
- **Fixed:** the `overview.md` line in `index.md` still said "five findings" after the overview was updated to six; `concepts/aot-compilers.md` and `sources/js-to-java.md` carried the tag `java`, which is not in the allowed tag list of SCHEMA.md §4, and it was removed.
- **Contradictions recorded, not resolved:** CompCert's parser status (verified in `compcert.md`, validated in `source-to-source-verification.md`); CakeML's intermediate-language count (8 per cakeml.org, 12 per the ICFP 2016 paper); CertiRocq's C back end (proof complete per `verified-compilers.md`, "Proof underway" per `wasm-and-machine-code.md`). Each is in the "Unverified" section of the pages that relay it.
- **Claims:** conformance, bug-count and benchmark figures remain project claims; nothing was built or run.

## [2026-12-20] ingest | Formal verification: CompCert and related work

- **Added:** six raw documents under `raw/formal-verification/`, written by six research agents at the user's request: `compcert.md`, `verified-compilers.md`, `source-to-source-verification.md`, `translation-validation.md`, `javascript-formal-semantics.md`, `wasm-and-machine-code.md`. `raw/README.md` was not changed and does not list them.
- **Source pages (6):** `sources/compcert.md`, `sources/verified-compilers.md`, `sources/source-to-source-verification.md`, `sources/translation-validation.md`, `sources/javascript-formal-semantics.md`, `sources/wasm-and-machine-code.md`.
- **Concept pages (4):** `concepts/compiler-trust-base.md`, `concepts/formal-assurance-levels.md`, `concepts/mechanised-semantics.md`, `concepts/verified-transformations.md`.
- **Analysis (1):** `analyses/formal-verification-for-js-converters.md` — what formal verification would mean for a JavaScript-to-C++/C# converter: three missing prerequisites, the six routes, the nine hard items, the ladder, the trust base, what could be reused, cost.
- **Updated:** `index.md` (eleven new page lines, the six raw documents, the raw-document count), `overview.md` (a sixth finding, two "Where to start" rows, sources, unverified note), `docs/llms.txt` (a formal-verification section and the six raw documents), and cross-links from `analyses/js-to-cpp-csharp-path.md`, `analyses/choosing-a-js-converter.md`, `analyses/converter-landscape.md`, `concepts/aot-compilers.md`, `concepts/why-js-to-x-is-hard.md`, `concepts/test262-and-conformance-claims.md`, `sources/js-to-c-cpp.md`, `sources/js-to-csharp.md`, `sources/js-to-wasm.md`.
- **Headline findings:** no verified compiler takes JavaScript as source or C++/C# as target; no JavaScript converter claims formal verification (all are tested only); mechanised JavaScript semantics stop at ES5/ES5.1; no mechanised semantics of C++ or C# was found; the gap is semantics, not proof technique.
- **Contradictions recorded, not resolved:** CompCert's parser status (verified in `compcert.md`, validated in `source-to-source-verification.md`); CakeML's intermediate-language count (8 per cakeml.org, 12 per the ICFP 2016 paper); CertiRocq's C back end (proof complete per `verified-compilers.md`, "Proof underway" per `wasm-and-machine-code.md`).
- **Not done:** nothing was built or run; nothing is committed.

## [2026-12-20] analysis | JavaScript to C++ and C# conversion path

- **Added:** `analyses/js-to-cpp-csharp-path.md`, a stage-by-stage account of the six routes from JavaScript to C, C++ or .NET output: source-to-source to C/C++, source-to-source to C#, full-language AOT to native code, bytecode in C, AOT to .NET IL, and embedded engines. It records what each route does with values, objects, closures, memory, exceptions, async and `eval`, and where each one stops.
- **Source:** the per-implementation sections of `raw/converters/js-to-c-cpp.md` (§3.1–3.13, §3.25–3.27) and `raw/converters/js-to-csharp.md` (§3.1–3.11), with `raw/javascript.md` §3.3–3.4 and §4.3–4.5 for the language semantics. No new research; no raw document was changed.
- **Linked from:** `index.md`, `overview.md`, `sources/js-to-c-cpp.md`, `sources/js-to-csharp.md`, `analyses/converter-landscape.md`, `analyses/choosing-a-js-converter.md`, `concepts/why-js-to-x-is-hard.md`.
- **Not done:** nothing was built or run. The page and these links are not committed.

## [2026-12-20] lint | Ordering note

The "First health check" entry below sits under the restructure entry because it was inserted in the wrong place. It was written after the restructure entry, so the chronological order is: restructure, first health check, correction, this note.

## [2026-12-20] lint | Correction to the first health check entry

- **Link count.** The previous entry says 76 links to the raw documents were fixed. The exact count is 86: 23 in `analyses/`, 35 in `concepts/`, 16 in `entities/` and 12 in `sources/`. With the three `SCHEMA.md` links in `conventions.md` and `overview.md`, the example link in `SCHEMA.md` itself and the `spec-currency.md` link in `conventions.md`, 91 link targets were corrected in total.
- **Citation rows.** The previous entry says two citation rows on `analyses/choosing-a-js-converter.md` pointed at sections the raw documents do not have. That is wrong: `js-to-python-ruby.md` has a §4.4 and `js-to-php-lua.md` has a §4.3. They were the wrong sections to cite, not missing ones; the guidance the page relies on is in §4.2–4.3 of the Python/Ruby document and §4.1 of the PHP/Lua document.
- **This log and the link checker.** The previous entry quotes the two code samples from `raw/converters/js-to-java.md` that look like links, so a link checker now also flags the line that quotes them. The wiki itself still has no broken link.

## [2026-12-20] restructure | Build the LLM wiki from the twelve research documents

- **What changed:** the research directory `docs/research` was moved to `docs/raw` (12 files, contents untouched) and a wiki was created in `docs/wiki` following [SCHEMA.md](../SCHEMA.md).
- **Pages created:**
  - Meta: `index.md`, `overview.md`, `conventions.md`, `log.md`.
  - Sources (12): one page per raw document, under `sources/`.
  - Concepts (6): `spec-writing-styles.md`, `standardization-processes.md`, `test262-and-conformance-claims.md`, `why-js-to-x-is-hard.md`, `aot-compilers.md`, `embedded-engines.md`.
  - Entities (3): `specification-bodies.md`, `standards-documents.md`, `javascript-engines.md`.
  - Analyses (4): `spec-comparison.md`, `spec-currency.md`, `converter-landscape.md`, `choosing-a-js-converter.md`.
- **Also created:** `docs/SCHEMA.md` (control document) and `docs/llms.txt` (short index for agents).
- **Nothing was ingested from outside `docs/raw`:** the wiki adds no facts beyond the research documents.
- **Not done:** nothing is committed to git.

## [2026-12-20] lint | First health check of the wiki

- **Checked:** all 417 relative links in `docs/` (including anchors), front matter, "Sources" and "Unverified" sections on every page, index coverage and summary drift, orphans, and `updated` dates.
- **Fixed:**
  - 76 links from pages in `wiki/sources`, `wiki/concepts`, `wiki/entities` and `wiki/analyses` to the raw documents pointed at `../raw/…`, which resolves to `docs/wiki/raw/`; they now use `../../raw/…`.
  - `wiki/conventions.md` and `wiki/overview.md` linked to `../../SCHEMA.md`, which resolves outside `docs/`; they now link to `../SCHEMA.md`.
  - The example link in `SCHEMA.md` §4 pointed at `../raw/cpp.md`; it now points at `raw/cpp.md`.
  - `wiki/log.md` and `wiki/sources/research-index.md` were reachable only from the index; `overview.md` now links to both.
  - `wiki/index.md` had no "Sources" section; one was added.
  - In `analyses/converter-landscape.md`, `oseo` was listed as a typed-subset compiler (the C/C++ document lists it as a full-language AOT engine), and `v8go`, `quick-js` and `rusty_jsc` were listed as dormant (the Go/Rust document calls them stale); both were corrected.
  - In `analyses/choosing-a-js-converter.md`, the claim that no AOT or engine-on-Wasm option is finished was corrected: the Wasm document calls Javy and ComponentizeJS production-grade.
  - In `analyses/choosing-a-js-converter.md`, two citation rows pointed at sections the raw documents do not have (`js-to-python-ruby.md §4.4`, `js-to-php-lua.md §4.3`); they now cite the sections that exist.
- **Left as is:**
  - `raw/converters/js-to-java.md` contains two text patterns that a link checker reads as links, `['foo(int)'](1)` and `["println(double)"](10)`. They are code samples in a read-only file.
  - `wiki/concepts/spec-writing-styles.md` and `wiki/sources/ecmascript-spec.md` contain `[[Type]]`, `[[Prototype]]` and similar. These are ECMAScript internal-slot and Completion Record field names, not wikilinks.
- **Result:** 0 broken links in the wiki, 0 bad anchors, 0 orphans, 0 index drift, all 28 pages other than this log carry front matter and both closing sections.
