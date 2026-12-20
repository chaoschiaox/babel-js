# Log

Append-only. New entries go at the top; existing entries are never edited or deleted. Format: `## [YYYY-MM-DD] <ingest | refresh | analysis | lint | restructure> | <short subject>`.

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
