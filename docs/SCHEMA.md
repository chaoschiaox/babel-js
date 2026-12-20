# Wiki schema — JavaScript, C++ and C# specifications, and JavaScript converters

This file is the control document for the wiki in `docs/wiki`. Any agent (Claude or otherwise) that maintains the wiki must follow it. It follows the three-layer "LLM wiki" pattern: immutable raw sources, an LLM-owned wiki, and this schema.

---

## 1. Layers

| Layer | Path | Who owns it | Rule |
|---|---|---|---|
| Raw sources | `docs/raw/` | The research agents that wrote them | **Read-only.** Never edit, rename, move or delete a file in `docs/raw`. It is the source of truth. |
| Wiki | `docs/wiki/` | The maintaining agent | Mutable. The agent writes and maintains everything here. |
| Schema | `docs/SCHEMA.md` (this file) | User and agent together | Change only when the user asks, or when the agent proposes a change and the user agrees. |

`docs/llms.txt` is a small index at the `docs/` level that points to this schema, the wiki index and the raw documents. Update it whenever pages are added or removed.

---

## 2. What this wiki is about

Two bodies of research, both snapshots of **20 December 2026**:

1. **Language specifications** — the structure of ECMA-262 (ECMAScript), ISO/IEC 14882 (C++) and ECMA-334 (C#), and how the three compare.
2. **JavaScript converters** — implementations that take JavaScript as input and target C/C++, C#, Java, Python, Ruby, Go, Rust, PHP, Lua or WebAssembly, by translating it or by running it.

Out of scope: JavaScript-to-JavaScript tooling (Babel, SWC, esbuild, TypeScript, Terser).

---

## 3. Directory layout

```text
docs/
├── SCHEMA.md            # this file
├── llms.txt             # short index for agents
├── raw/                 # immutable research documents (12 files)
│   ├── README.md
│   ├── javascript.md
│   ├── cpp.md
│   ├── csharp.md
│   ├── comparison.md
│   └── converters/
│       ├── js-to-c-cpp.md
│       ├── js-to-csharp.md
│       ├── js-to-java.md
│       ├── js-to-python-ruby.md
│       ├── js-to-go-rust.md
│       ├── js-to-php-lua.md
│       └── js-to-wasm.md
└── wiki/                # LLM-maintained
    ├── index.md         # content inventory — read this first
    ├── overview.md      # top-level synthesis
    ├── log.md           # append-only operation journal
    ├── conventions.md   # citation, labelling and page rules
    ├── sources/         # one page per raw document
    ├── concepts/        # ideas that recur across documents
    ├── entities/        # standards bodies, projects, products
    └── analyses/        # cross-cutting comparisons and syntheses
```

---

## 4. Page format

Every wiki page (except `log.md`) starts with YAML front matter:

```yaml
---
title: <page title>
type: source | concept | entity | analysis | meta
summary: <one sentence, used verbatim in index.md>
tags: [spec, javascript, cpp, csharp, converters, wasm, engine, transpiler, aot, conformance, governance]
sources: [raw/javascript.md]        # raw documents the page draws on
updated: 2026-12-20                # date of the last substantive edit
---
```

Then:

1. An H1 matching `title`.
2. The body, in sections. Use tables for enumerable facts (editions, projects, options).
3. **"Sources"** section at the end: relative markdown links to the raw documents, with the section each fact came from, for example `[raw/cpp.md §1.5](raw/cpp.md)`. Section numbers are preferred over line numbers because they survive edits.
4. **"Unverified"** section at the end, if the page makes or relays any claim that the raw documents flag as unconfirmed.

Do not add a page unless it earns its place: a concept, entity or analysis that is mentioned in only one source page and has nothing to synthesise should stay in that source page.

---

## 5. Linking

- Use ordinary relative Markdown links, **not** `[[wikilinks]]`, so the wiki renders on GitHub and in any Markdown viewer without a plugin.
- **Every page must link to at least one other wiki page, and must be reachable from `index.md`.** No orphan pages.
- Source pages link to the raw document they summarise and to the concept and entity pages they mention.
- Concept, entity and analysis pages link back to the source pages they draw on.
- Link to a raw document's section with a plain file link; a reader can find the section from the heading. Do not invent anchors.

---

## 6. Citation and labelling rules

These rules exist because the raw research mixes verified facts, project claims and inference. The wiki must not blur them.

1. **Attribute every fact to a raw document.** The raw document is the evidence; the wiki page is a pointer. If a raw document and a wiki page disagree, the raw document wins.
2. **Mark project claims.** Conformance figures (test262 percentages), benchmark numbers and coverage percentages are the project's own reports. Write "claims", "reports" or "self-reported" next to them. No test suite or benchmark was run for this research.
3. **Carry the `[unverified]` label.** If a raw document flags a claim as unverified, the wiki page must flag it too, in its "Unverified" section. Do not promote an unverified claim to a fact by summarising it.
4. **Keep the snapshot date.** The research is as of 20 December 2026. Version numbers, release dates and "active"/"dormant" statuses go stale. Pages say "as of 2026-12-20" where status matters.
5. **Never invent.** Do not add a version, date, licence, URL or figure that is not in a raw document. If a reader needs something that is not there, say so in "Unverified" or leave it out.
6. **Quote sparingly.** Short quoted phrases from a specification are fine with attribution; do not paste long passages from the raw documents.

---

## 7. Workflows

### 7.1 Query (answering a question from the wiki)

1. Read `docs/wiki/index.md` to find the relevant pages.
2. Read those pages. Follow their links to source pages, and to the raw document when the exact wording, a number or a caveat matters.
3. Answer with citations to the wiki page and, where precision matters, the raw section.
4. If the answer required combining sources in a way no page does yet, file it as a new analysis page (7.4), update `index.md`, and log it.

### 7.2 Ingest (a new or revised raw document)

Trigger: the user adds or replaces a file in `docs/raw` and asks for it to be processed.

1. Read the new document. Do not modify it.
2. Write or update its source page in `wiki/sources/`.
3. Update every concept, entity and analysis page the document touches. Add new pages only when a concept or entity now appears in two or more documents, or the user asks.
4. Update `index.md`.
5. Append an entry to `log.md`.
6. Run the health check (7.5) on the pages that changed.

### 7.3 Refresh (a snapshot goes stale)

The raw documents are a snapshot. When the user asks to refresh a topic (for example "C++26 has been published" or "re-check the Go engines"):

1. Research the new facts from live sources.
2. **Write a new raw document** (for example `docs/raw/updates/2027-03-cpp26-published.md`) with sources and dates. Do not edit the old raw document.
3. Ingest the new document (7.2). On the affected wiki pages, add a dated **"Update"** note at the top stating what changed and citing the new raw document, and change `updated` in the front matter. Keep the old statement where it is still the historical record, and say plainly when the new document supersedes it.
4. Log the refresh.

### 7.4 File an answer (compound knowledge)

When a question produces a comparison, decision guide or synthesis worth keeping, create a page under `wiki/analyses/`, link it from the pages it draws on and from `index.md`, and log it. Do not create planning or decision documents outside the wiki.

### 7.5 Health check (lint)

Run after a batch of edits, and at most once per session otherwise. Check:

- **Broken links** — every relative link resolves to an existing file.
- **Orphans** — every page is linked from `index.md` and from at least one other page.
- **Missing sources** — every page has a "Sources" section whose links resolve.
- **Unlabelled claims** — conformance and benchmark figures are marked as project claims.
- **Contradictions** — pages that state different figures or dates for the same thing. When found, do not silently pick one; record the conflict in the page's "Unverified" section with both sources.
- **Staleness** — pages whose `updated` date is older than the newest raw document they cite.
- **Index drift** — `index.md` lists every page with a current summary.

Fix what can be fixed from the raw documents. Report to the user what could not be fixed. Append a `lint` entry to `log.md`.

### 7.6 Log

`wiki/log.md` is append-only. Never edit or delete an existing entry. New entries go at the top, in the form:

```text
## [YYYY-MM-DD] <ingest | refresh | analysis | lint | restructure> | <short subject>
```

Each entry states what changed, which pages were touched, and anything the user should know (for example a contradiction left unresolved).

---

## 8. Standing rules

- `docs/raw` is immutable. If a raw document contains an error, record the correction on the wiki page and in the log; do not fix the raw file.
- The wiki is the only place the agent writes under `docs/`. The single exception is `docs/llms.txt`, which is an index, not content.
- Do not commit or push unless the user asks.
- Write everything in English.
- Prefer updating an existing page over creating a near-duplicate.
- Keep `index.md` short enough to read in full at the start of every session: one line per page.
