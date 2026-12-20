---
title: "Mechanised semantics for C++, C#, Java and the JVM/CLR"
type: source
summary: 51 table entries — no mechanised semantics of C++, C# or the CLR: proof-assistant work covers C++ object-model and concurrency fragments (Isabelle/HOL, Coq) and Java/JVM (Jinja, Bali, K-Java); verified compilers target Java bytecode only, and Crane (2026) is an unverified Rocq-to-C++ extractor.
tags: [cpp, csharp, converters, transpiler]
sources: [raw/formal-verification/cpp-csharp-java-formal-semantics.md]
updated: 2026-12-20
---

# Mechanised semantics for C++, C#, Java and the JVM/CLR

What formal semantics and verified compilers exist for the two target languages of the wiki's main converter question (C++ and C#) and for the closest other managed language (Java and the JVM/CLR). The raw document has five landscape tables (51 rows: §2.1 C++ fragments, 8; §2.2 C#, .NET IL and CLR, 10; §2.3 Java and the JVM, 17; §2.4 verified or certifying translators targeting these languages, 12; §2.5 C for comparison, 4) and thirteen narrative sections (§3.1–3.13). Labels as elsewhere: **verified**, **validated**, **certifying**, **tested**.

## Headline findings

- **No mechanised semantics of the whole C++ language, of C#, or of the CLR was found.** The proof-assistant work covers fragments: the C++ object model and multiple inheritance (Isabelle/HOL, Coq), the C/C++11 concurrency memory model (Isabelle/HOL, Coq), a Java-like language with its JVM, bytecode verifier and compiler (Isabelle/HOL), and paper-level type-safety models of CIL/CLR (no proof assistant found).
- **C++ has three mechanised lines, all 2006–2017:**
  - **CoreC++** (Wasserrab, Nipkow, Snelting, Tip, OOPSLA 2006; Isabelle AFP 2006): an executable operational semantics and machine-checked type-safety proof for multiple inheritance — method calls, field accesses, two forms of casts.
  - **Ramananandro, Dos Reis, Leroy**: a Coq object model — object layout for multiple inheritance including an Itanium-ABI-based algorithm (POPL 2011), construction/destruction, virtual dispatch and RAII (POPL 2012), and a PhD thesis (2012) with a verified compiler from a C++ object-model subset to a 3-address low-level language. The papers report "irregularities and apparent contradictions" in ISO C++03 and C++11.
  - **The C/C++11 concurrency memory model**: an axiomatic model with the Cppmem tool (Batty et al., POPL 2011), an operational semantics proved equivalent in Isabelle/HOL (Nienhuis, Memarian, Sewell, OOPSLA 2016), and the promising semantics with most key results in Coq (Kang et al., POPL 2017).
  - No mechanised semantics of templates, name lookup, overload resolution, exceptions or the full C++ type system; no K-C++ artefact, no WG21 formalisation work, no C++ front end for CompCert.
- **Crane** (Weaver & Korkut, RocqPL 2026, Bloomberg) is a Rocq-to-C++26 extraction plugin and is explicitly unverified: it says "rather than prioritizing a fully verified extractor, we focus on generating code that integrates seamlessly into Bloomberg's infrastructure"; differential fuzzing and static analysis are planned to "empirically validate Crane's correctness". **tested / unverified extraction**.
- **C# and .NET IL: paper-level only.** Gordon & Syme (POPL 2001) give a formal semantics and type system for a substantial fragment of Microsoft IL and prove type safety. Fruja's ETH Zurich PhD thesis (2007) develops an abstract framework for C#, proves type safety, proves soundness of CLR bytecode verification, and reports "an important number of ambiguities" and gaps in the official specifications. Related papers cover generics (2006), .NET CIL type safety, the CLR exception-handling model (JOT 2006, with Börger), C# definite assignment and specification problems (2004). No Lean/Coq/Isabelle mechanisation of C# or CIL, and no verified CLR, was found.
- **A 2026 community proposal** in `dotnet/csharplang` (#10314, Aug 2026) asks for an official Lean 4 formal semantics of a core C# subset; it states "C# does not currently have an equivalent maintained formal model of the language". It is a proposal only. Spec# (2005) and Verve (an OS with kernel and applications in "safe C#", compiled to TAL and checked by a TAL checker, CACM 2011) verify programs, not C# semantics or the C# compiler.
- **Java/JVM is the richest mechanised line.**
  - **Jinja** (Klein & Nipkow, Isabelle/HOL, AFP 2005, TOPLAS 2006): big/small-step semantics with an equivalence proof, type system, type safety, a JVM, a bytecode verifier proved correct with respect to the type system, and a compiler proved to preserve semantics and well-typedness.
  - **JinjaThreads** (Lochbihler) adds threads, the Java memory model with the DRF guarantee, and a compiler proof by weak bisimilarity; **JinjaDCI** (Mansky, AFP 2021) adds Java SE 8 dynamic class initialisation.
  - The **Bali** line (Pusch TACAS 1999; von Oheimb 2001; Klein's dissertation) put large parts of the JVM and bytecode verifiers into Isabelle/HOL; **Strecker (CADE 2002)** proves a compiler from a substantial Java subset to Java bytecode in Isabelle.
  - **K-Java** (Bogdanas & Roșu, POPL 2015) is a complete executable semantics of Java 1.4 in the K framework, developed with 840 tests; not a proof-assistant development; repository last commit 2021-09-15.
  - **Featherweight Java** (Igarashi, Pierce, Wadler) is a paper proof, with later Coq (2012) and Agda (2019, 2021) mechanisations. Stärk & Schmid (JAR 2003) give an ASM proof of a certifying Java-to-JVM compiler.
- **Verified compilers targeting these languages:** Java bytecode has several (Jinja family, Strecker, Stärk–Schmid, Klein–Strecker; plus Colby et al.'s certifying native-code Java compiler, PLDI 2000). **C#/.NET IL: none found. C++: none found** — only Ramananandro's object-model-subset compiler to an IR and the unverified Crane. Dafny's production compiler and verifier are unproved ("soundness bugs have been found in both tools", CPP 2026 paper); the verified Dafny subset targets CakeML, not C#.
- **C, for comparison**: CompCert C with VST/Verifiable C; Cerberus, CN and VIP; RefinedC (PLDI 2021); VeriFast.

## The landscape, condensed

### C++ fragments and C#/CLR (§2.1, §2.2)

| Name (venue) | What it covers | Checker verified? |
|---|---|---|
| CoreC++ (OOPSLA 2006; AFP) | Multiple inheritance: operational semantics, type safety, executable | Yes — Isabelle/HOL |
| Ramananandro, Dos Reis, Leroy (POPL 2011, POPL 2012) | Object layout (Itanium-ABI-based), construction/destruction, RAII | Yes — Coq |
| Ramananandro thesis (2012) | Verified compiler from a C++ object-model subset to a 3-address low-level language | Yes — Coq |
| Batty et al. (POPL 2011); Nienhuis et al. (OOPSLA 2016); Kang et al. (POPL 2017) | C/C++11 concurrency model: axiomatic, operational equivalence, promising semantics | Isabelle/HOL; Coq |
| Crane (RocqPL 2026) | Rocq → C++26 extraction | No — unverified extractor |
| Gordon & Syme (POPL 2001) | Microsoft IL fragment: semantics, type system, type safety | Paper proof |
| Fruja (ETH thesis 2007; papers 2004–2010) | C# type safety, CLR bytecode verification soundness, CLR exceptions | Paper-level |
| Lean 4 C# semantics proposal (#10314, Aug 2026) | Core C# subset | Proposal only |
| Spec# (2005); Verve (CACM 2011) | C#-based program verifier; OS in "safe C#" → TAL | Program verification, not semantics |
| Dafny production toolchain | Dafny → C#, Java, JavaScript, Go, Python | Not proved correct; verified subset targets CakeML |

### Java and the JVM (§2.3)

| Name (venue) | What it covers | Checker verified? |
|---|---|---|
| Bali line: Pusch (TACAS 1999), von Oheimb (2001), Klein (2005) | JVM, bytecode verifier specification and soundness, verified verifiers | Yes — Isabelle/HOL |
| Strecker (CADE 2002) | Compiler from a Java subset to Java bytecode | Yes — Isabelle |
| Jinja (AFP 2005; TOPLAS 2006) | Java-like language, JVM, bytecode verifier, compiler | Yes — Isabelle/HOL |
| JinjaThreads; JinjaDCI (AFP 2021) | Threads and JMM; Java SE 8 dynamic class initialisation | Yes — Isabelle/HOL |
| K-Java (POPL 2015) | Executable Java 1.4 semantics, 840 tests | Executable; tested |
| Stärk & Schmid (JAR 2003) | Certifying Java-to-JVM compiler | ASM paper proof |
| Featherweight Java (1999/2001); Coq (2012); Agda (2019, 2021) | Minimal Java core calculus | Paper proof; Coq; Agda |
| Colby et al. (PLDI 2000) | Certifying native-code Java compiler (PCC type safety) | Certifying |
| ByteBack (IFM 2023; FAC 2025; FASE 2025) | Deductive verifier at JVM-bytecode level | Validated tool |

### Verified or certifying translators targeting these languages (§2.4)

| Target | Translator | Assurance |
|---|---|---|
| Java bytecode | Jinja, JinjaThreads, JinjaDCI compilers | verified (Isabelle/HOL) |
| Java bytecode | Strecker's compiler | verified (Isabelle) |
| Java bytecode | Stärk & Schmid certifying compiler | ASM proof |
| Java bytecode | Klein & Strecker type-certifying compilation | verified (Isabelle) |
| Native code from Java | Colby et al. certifying compiler | certifying (type safety) |
| C++ object-model subset → 3-address IR | Ramananandro thesis compiler | verified (Coq) |
| C++26 | Crane (Rocq → C++) | not verified |
| C# / .NET IL | none found | — |
| .NET IL | Dafny production backend | not verified |
| TAL from "safe C#" | Verve | TAL checker (safety, not equivalence) |

## Gaps

- No complete mechanised semantics of C++ (only object-model, multiple-inheritance and concurrency fragments), of C#, or of CIL/CLR in a proof assistant.
- No mechanised semantics of full Java (Jinja is a Java-like language; JinjaDCI adds Java SE 8 class initialisation; K-Java covers Java 1.4 executably).
- No verified compiler targeting C++, C# or IL; no verified JVM or CLR implementation; no WG21 or ECMA-334 formalisation work.
- No mechanised treatment of C++ exceptions, templates or name lookup.

## What it means for a JavaScript → C++/C# converter `[inference]`

The raw document's §4.3, all `[inference]` there:

1. **The target language has no formal semantics to state a theorem against** — for C# the gap is larger still.
2. **No verified downstream compiler exists for C++ or C#**: even a proved converter would emit C++/C# compiled by GCC/Clang/MSVC or Roslyn. The only checked C# path found is Verve's C#-subset → TAL → TAL-checker path (safety, not semantic preservation).
3. **Crane (2026) shows the state of the art for Rocq-to-C++ lowering, and it is explicitly unverified** — a JS→C++ converter built on unverified translation would sit at the same tested grade.
4. **A "typed subset" strategy mirrors the literature's only successes** (Jinja, Strecker, Ramananandro, CoreC++, CompCert C are all subsets).
5. **The C++ concurrency formalisations matter only if the converter or runtime exposes shared-memory concurrency**; they are not about JavaScript's event loop.
6. **Runtime and library semantics remain outside any proof** — GC, exceptions, string/Unicode, reflection.
7. **One realistic near-term pathway**: restrict to a typed JS/TS subset, define the emitted target subset precisely, and use per-translation validation or certifying compilation rather than an end-to-end verified compiler. Nothing suggests a verified JS→C++/C# converter exists today.
8. **The 2026 C#-Lean proposal, if implemented, would be a first step toward a target-side C# semantics**, not a converter proof.

## Related pages

- [Mechanised semantics](../concepts/mechanised-semantics.md) · [Formal assurance levels](../concepts/formal-assurance-levels.md) · [The trusted computing base of a verified compiler](../concepts/compiler-trust-base.md)
- [Verified compilation and mechanised semantics, 2025–2026](latest-verified-compilers-2026.md) · [Verified compilers beyond CompCert](verified-compilers.md) · [CompCert](compcert.md) · [The CompCert family and derivatives](compcert-family-deep-dive.md)
- [JavaScript formal semantics](javascript-formal-semantics.md) · [Verified source-to-source translation, 2024–2026](verified-source-to-source-latest.md) · [LLM-assisted translation, validation and proof writing](llm-assisted-translation-and-verification.md)
- [Formal verification for a JavaScript-to-C++/C# converter](../analyses/formal-verification-for-js-converters.md)

## Sources

- [raw/formal-verification/cpp-csharp-java-formal-semantics.md](../../raw/formal-verification/cpp-csharp-java-formal-semantics.md) — §1 summary, §2 landscape tables, §3.1–3.13 per-topic detail, §4 gaps and observations, §5 sources, §6 unverified.

## Unverified

- **K-C++**: only a search-result snippet from a Masaryk University thesis (the PDF could not be fetched); `kframework/cpp-semantics` is 404; no artefact confirmed.
- **WG21 formalisation** and **"why no C++ front end for CompCert"**: no source found; absence is a search result.
- **Fruja's proofs: mechanised or not?** No proof assistant is named in the fetched abstract; treated as paper-level.
- **The Lean 4 C# semantics proposal** is a discussion text; whether the C# team responded was not checked (comments not fetched). Its claim about C# lacking a formal model is the author's.
- **Maintenance status of Jinja, CoreC++, JinjaThreads** (AFP entries, history to 2017) and **K-Java's build status** with current K were not checked.
- **"Bali"** is confirmed only as a DFG project name; **Verve** is corrected to an OS (not a verified Java-like language).
- **BRiCk program logic, CBMC and the Monteiro et al. C++ model-checking workflow** (cited in Crane's related work) were not independently fetched.
- **Most items were read as abstracts or metadata only** (full texts not fetched); the search backend was intermittently rate-limited, so negative results are "not found with the queries run".
