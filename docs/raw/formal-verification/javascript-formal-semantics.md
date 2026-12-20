# Mechanised JavaScript Semantics, Verified JavaScript Tooling, and Formal Verification in JavaScript Converters

*Research snapshot as of 2026-12-20 (UTC). Labelling convention, per the brief: **verified** = machine-checked proof in a proof assistant; **validated** = a checker is run on each result (the note says whether the checker itself is verified); **tested** = fuzzing or test suites only. Project claims are attributed as such; my own reasoning is labelled **[inference]**; anything I looked for and could not confirm from a fetched source is collected in §6 as **[unverified]**.*

---

## 1. Summary

- **Full-language formal semantics of JavaScript exist only for ES5 / ES5.1, and both are 2014–2015 research artefacts.** JSCert/JSRef (Bodin et al., POPL 2014) is a Coq formalisation of ECMAScript 5 with an OCaml reference interpreter extracted from Coq and a Coq proof that the interpreter is correct with respect to the specification [S22][S1]. KJS (Park, Stefănescu, Roșu, PLDI 2015) is an executable K-framework semantics of ECMAScript 5.1 that passed all 2,782 core-language Test262 tests [S3][S6].
- **No mechanisation of the full, current ECMAScript in a proof assistant was found.** I searched for ES2015+ mechanisations (classes, modules, generators, async, Proxy, private fields) in Coq, Isabelle, Lean, HOL4, Dafny and Sail and found none [S-query list, §5]. The only specification-wide mechanised artefact covering today's ECMA-262 is **ESMeta** (Korea University), which *extracts* an executable model from the ECMA-262 source text (`ecma262/spec.html`, tags including `es2026`), runs Test262 against it, and is wired into the CI of ECMA-262 and Test262 [S4][S7][S8]. ESMeta is an executable model in its own intermediate representation, not a proof-assistant development; its wiki lists 48 merged ECMA-262 fixes and engine and transpiler bugs it found [S12].
- **Two pieces of the modern specification do have Coq mechanisations.** (a) The SharedArrayBuffer relaxed memory model (Watt et al., PLDI 2020): Coq mechanisation of the corrected and uncorrected ECMA-262 memory model, a "model-internal" SC-DRF proof, compilation-correctness proofs to ARMv8 (and, in a non-mixed-size subset, x86-TSO, Power, RISC-V, ARMv7), with Alloy model checking used to find the counter-examples; TC39 adopted the fixes [S5]. (b) The RegExp matching algorithm of ECMA-262 §22.2 (De Santo, Barrière, Pit-Claudel, ICFP 2024): an executable Coq mechanisation proving termination and safety, extracted to OCaml and JavaScript, passing the relevant Test262 tests [S21].
- **JavaScript program verification** exists for ES5-era subsets: JaVerT (POPL 2018) and JaVerT 2.0 (POPL 2019) use separation logic and compositional symbolic execution; they are now developed in the Gillian platform, whose `Gillian-JS` component is "Instantiation of Gillian for ES5 JavaScript" and which was still receiving commits in November 2026 [S13][S23][S14][S26]. The fetched summaries describe them as semi-automatic verification tools with paper metatheory; no fetched source says the soundness proofs are machine-checked. Refined TypeScript (PLDI 2016) is a formal refinement type system for TypeScript with a type-safety proof in the paper [S24].
- **Engines: the one formal-methods result found is translation validation for V8's JIT.** TurboTV (ICSE 2024) is an SMT-based translation validator for V8's TurboFan IR; it formally defines the semantics of TurboFan IR as an SMT encoding and checks loop-free, intraprocedural optimisations; combined with fuzzing, it validated many compilations and found a new miscompilation in LLVM's Wasm backend [S17][S16][S15]. No formal specification, mechanised IR semantics or proof was found for SpiderMonkey, JavaScriptCore's B3/DFG, Hermes, QuickJS, Moddable XS or Porffor, beyond what the queries in §5 returned.
- **The key answer (topic 5): no JavaScript-to-C/C++/C# (or JavaScript-to-any-other-language) converter was found with formal verification, mechanised semantics, translation validation, SMT-based equivalence checking or proof-carrying output.** The converter documents in this wiki record at most Test262 results, differential testing against Node/V8/QuickJS, or fuzzing; none claims a proof (see §4.5). Searches for a verified JavaScript→C compiler returned only unrelated work (for example C-to-Rust translation validation).
- **Verified compilation *to* JavaScript:** one bibliographic record was confirmed — "Thinking Outside the Box: Verified Compilation of ML5 to JavaScript" by Joomy Korkut (Crossref record only; no date or abstract in the record) [S25]. The other candidate paths (F*, Coq, Lean, Isabelle, Dafny, CertiCoq targeting JavaScript) were not confirmed in this pass [unverified, §6].
- **Test262** is the common validation oracle and is never a proof: the suite's README says that "as of May 2025" it consisted of "over 50,000 individual test files", and that TC39 "does not consider coverage to be complete" [S11]. KJS used it as a completeness measure and found 17 semantic rules the ES5.1 core tests did not cover [S6]. An exact test count on 2026-12-20 was not confirmed.

---

## 2. Landscape table

| # | Name | What it is | ECMAScript coverage | Technique | Label | Status (verified 2026-12-20, or as noted) |
|---|---|---|---|---|---|---|
| 1 | **JSCert / JSRef** | Coq formalisation of ES5 + OCaml interpreter extracted from Coq | ES5 | Coq 8.4.6; inductive semantics; extracted interpreter with proof of correctness w.r.t. JSCert | **verified** (JSRef vs JSCert); **tested** (Test262) | Research artefact (POPL 2014). Repo activity not confirmed [S1][S22]. |
| 2 | **KJS** | Executable semantics of ECMAScript 5.1 in the K framework | ES5.1 core + partial standard library | K term rewriting; Z3-backed symbolic execution / reachability logic | Formal executable semantics; **tested** (2,782/2,782 core Test262); program properties proved in K's proof system | Research artefact (PLDI 2015); maintenance after 2015 not confirmed [S3][S6]. |
| 3 | **S5** | Reduced (core-language) semantics of ES5 | ES5 core | Executable interpreter over a core calculus | **tested** (2,470 passed / 345 failed, 87.7%, on an earlier suite per KJS Table 1) | 2012, characterised via KJS [S6]. |
| 4 | **λJS (LambdaJS)** | Core calculus and translation from JavaScript | ES3 | Executable interpreter | **tested** (characterised in KJS; no figures fetched) | 2010, characterised via KJS [S6]. |
| 5 | **JSkel** | Formalisation of JavaScript semantics in Skel (skeletal semantics) | Not stated in the fetched abstract | Skel; close to the specification and executable | Executable formalisation | JFLA 2021 [S19][S20]. |
| 6 | **JSExplain** | Tool: "JSExplain" (WWW 2018 Companion paper by Charguéraud, Schmitt, Wood) | Not described in the fetched record | Not described in the fetched record | Bibliographic record only | 2018 [S18]. |
| 7 | **ESMeta** | Extracts a mechanised specification from ECMA-262 `spec.html`; generates interpreter, double debugger, test synthesiser, type analyser | Current ECMA-262 (option `-extract:target=es2026`; submodule pinned to the living draft) | Executable model in Scala/IR; no proof assistant | Executable model; **tested** against Test262; used in ECMA-262 and Test262 CI | Active; release v0.8.2 dated 2026-11-09 [S4][S7][S8][S12]. |
| 8 | **Watt et al. relaxed memory model** | Coq mechanisation of the SharedArrayBuffer memory model | ECMA-262 clause 29 (memory model only) | Coq + Alloy model checking | **verified** (SC-DRF; compilation correctness to ARMv8, and other architectures for a non-mixed-size subset) | PLDI 2020 / arXiv May 2020 [S5]. |
| 9 | **De Santo et al. JavaScript RegExp** | Coq mechanisation of JavaScript regular-expression matching | "Latest published edition of ECMA-262 section 22.2" (as of 2024) | Coq; extracted to OCaml and JavaScript | **verified** (termination, safety); **tested** (relevant Test262 parts) | ICFP 2024 (PACMPL) [S21]. |
| 10 | **JaVerT / JaVerT 2.0 / Gillian-JS** | Separation-logic verification toolchain for JavaScript; compositional symbolic execution | ES5 JavaScript (`Gillian-JS`: "Instantiation of Gillian for ES5 JavaScript") | JS-2-JSIL compiler, JSIL Logic, symbolic execution, bi-abduction | **validated** (semi-automatic; annotations checked by tool). Mechanisation of soundness proofs not stated in fetched sources | JaVerT POPL 2018; JaVerT 2.0 POPL 2019; Gillian repo active, latest commit 2026-11-26 [S13][S23][S14][S26]. |
| 11 | **Refined TypeScript (RSC)** | Refinement type system for TypeScript | TypeScript / JavaScript subset with dynamic features | Type checker; formal system with type-safety proof | Formal system, paper proof (mechanisation not stated) | PLDI 2016 [S24]. |
| 12 | **TurboTV** | SMT-based translation validation for V8's TurboFan JIT IR | TurboFan IR (loop-free intraprocedural optimisations) | SMT encoding of TurboFan IR semantics; fuzzing | **validated** (SMT checker; checker not verified) | ICSE 2024 [S17][S16][S15]. |
| 13 | **ML5 → JavaScript** | "Verified Compilation of ML5 to JavaScript" | Target is JavaScript (source ML5) | Not described in fetched record | Title claims verified compilation; record only | No date in Crossref record [S25]. |
| 14 | **Nested Refinement Types for JavaScript** | Record: Ravi Chugh (UCSD), 2013 | JavaScript | Not described | Metadata only | 2013 [S27]. |

---

## 3. Per-project detail

### 3.1 JSCert and JSRef (Coq, ES5) — verified interpreter against a mechanised specification

- **What was built.** The POPL 2014 paper (DOI 10.1145/2578855.2535876) says: "We present JSCert, a formalisation of the current ECMA standard in the Coq proof assistant, and JSRef, a reference interpreter for JavaScript extracted from Coq to OCaml. We give a Coq proof that JSRef is correct with respect to JSCert and assess JSRef using test262, the ECMA conformance test suite" [S22]. The GitHub repository describes itself as "A Coq specification of ECMAScript 5 (JavaScript) with verified reference interpreter" [S1].
- **Authors (from the Crossref record):** Martin Bodin, Arthur Charguéraud, Daniele Filaretti, Philippa Gardner, Sergio Maffeis, Daiva Naudziuniene, Alan Schmitt, Gareth Smith [S22]. Note: the candidate author list in the brief includes names (Politz, Tobin-Hochstadt, Wright) that are not in this record, and "Filardo" is spelled "Filaretti" in the record [S22].
- **Build and dependencies.** The repository lists Coq 8.4.6 and OCaml (4.02.3 in the instructions); running Test262 also needs Python, Haskell and SQLite, and Java for the parser [S1]. The README says the build produces warnings about logical axioms because "we have not yet proved correctness for all the native libraries", and that the repository's work-in-progress contains `Admitted` lines replaced with `Qed` by a `make proof` target [S1].
- **Known caveats, in the project's own words.** Parsing is outside the model: "We do not attempt to specify a JavaScript parser as a part of the JSCert project. In order to properly specify the `eval` construct, we appeal to a perfect parsing oracle" [S1].
- **Validation.** The paper "assess[es] JSRef using test262" [S22]. The KJS paper's 2015 comparison table records JSCert/JSRef at 1,796 passed, 986 failed (64.6%) of the 2,782 core-language tests; the KJS authors add that JSCert "omitted several language components such as the for-in loop and array manipulations" and that the work "involved 8 people, including domain experts of JavaScript and of Coq, for a year" [S6]. These are statements by the KJS authors about an earlier JSCert state [S6].
- **Status.** Repository and paper exist; no commit or release date was obtained in this pass, so maintenance as of 2026-12-20 is unconfirmed [unverified].

### 3.2 KJS (K framework, ES5.1) — executable semantics and program verification

- **What was built.** KJS formalises ECMAScript 5.1 in K. The abstract: "the most complete and throughly tested formal semantics of JavaScript to date. Being executable, KJS has been tested against the ECMAScript 5.1 conformance test suite, and passes all 2,782 core language tests" [S6][S3].
- **Coverage limits.** Core language plus "some essential standard built-in objects" (Object, Function, Boolean, Error complete; Array, String, Number, Global partial); "we have not given semantics to the Math, Date, RegExp, and JSON objects". For the few tests needing numeric libraries it used Node.js implementations of `Math.sin`, `Number.toFixed` and `Number.toString`; input was pre-processed with the SAFE framework for automatic semicolon insertion [S6].
- **Validation against Test262.** The suite at the time had 11,578 tests: 716 parsing, 2,782 core (chapters 8–14), 8,080 standard library and Annex B. KJS targeted the 2,782 core tests and passed all of them; the paper reports that Chrome 35, Firefox 30 and Safari 7.0.4 passed 2,782, 2,780 and 2,780 respectively [S6]. The repository README repeats the claim and says the core suite takes about 2 hours with 4 parallel processes on an Intel Xeon; the paper reports one hour to execute all 2,782 tests on a single Core i7 machine [S3][S6].
- **What it found in the specification and the test suite.** Using the one-to-one correspondence between KJS rules and ECMA-262 5.1, the authors "found that there are exactly 17 semantic rules in the core semantics which are not covered by the test suite"; they wrote tests for 11 of them, "which uncovered bugs in both production JavaScript engines and in existing semantics", and the remaining 6 were "infeasible" — "flaws in the language standard itself" that "were reported, confirmed, and fixed" [S6]. Examples in the paper: duplicate global function declarations (10.5) and updating an immutable binding (10.2.1.1.3) [S6].
- **Program verification.** KJS is symbolically executable with Z3; the paper reports verifying full functional correctness of data-structure operations (list reverse/append, binary-search-tree and AVL-tree operations; e.g. AVL insert/delete took 109 s and 174 s) and finding a prototype-poisoning security vulnerability in a whitelist example [S6]. This uses K's reachability-logic proof system, not a proof assistant such as Coq.
- **Cost.** "The development of KJS took only four months by a first year PhD student, with no prior knowledge of JavaScript or of the K semantic framework" [S6]. (The paper's own progress log in Figure 7 runs from 24 Dec 2013 to 20 Jun 2014 [S6].)
- **Comparison table in the paper (2015).** KJS 2,782/2,782 (100.0%); Politz et al. (S5) 2,470 passed, 345 failed (87.7%; footnote: tested against an earlier test suite whose total was slightly bigger); Bodin et al. (JSCert) 1,796 passed, 986 failed (64.6%) [S6].
- **Other semantics as characterised by KJS.** Herman and Flanagan (2007) gave an executable semantics of the abandoned ECMAScript 4 in ML; Maffeis et al. (2008) a small-step semantics of ES3 (not executable); Guha et al. (2010) λJS with a translation from JavaScript; Politz et al. (2012) S5, a reduced semantics of ES5 with an interpreter [S6]. KJS is described as the only one of these that captures JavaScript's non-determinism (for-in enumeration order) [S6].
- **Status.** No post-2015 activity was confirmed; the README's instructions target Java 8 and Ubuntu 14.04 [S3]).

### 3.3 S5 and λJS — reduced semantics (via the KJS paper)

- I did not fetch the S5 or λJS papers themselves. The KJS paper describes both as reduced core languages with a translation from JavaScript and an interpreter, and reports S5's Test262 core result (2,470 passed / 345 failed, 87.7%, on an earlier suite) [S6]. KJS says both "only consider a fixed, arbitrary order" for for-in enumeration and that the reduced style "contains a number of bugs" (Table 2 of the KJS paper lists uncovered behaviours where Politz et al. and Bodin et al. fail or are not applicable) [S6].
- A Crossref bibliographic query for the S5 title returned no matching record [S28]; S5's 2012 date and authorship come from the KJS paper's text ("Politz et al. (2012)") [S6]. These remain **[unverified]** beyond the KJS characterisation.

### 3.4 JSkel (Skel, 2021) — executable formalisation close to the specification

- HAL record: Adam Khayam, Louis Noizet, Alan Schmitt, "JSkel: Towards a Formalization of JavaScript's Semantics", JFLA 2021 (Journées Francophones des Langages Applicatifs), April 2021, pp. 1–22, hal-03509431 [S19][S20]. Abstract: "We present JSkel, a formalization of the semantics of JavaScript in Skel, the concrete language used to write skeletal semantics. We describe the improvements to Skel we designed and implemented to significantly simplify the formalization. We show the formalization is both close to the specification and executable" [S19][S20].
- No proof-assistant verification, Test262 figure, or ECMAScript edition coverage is stated in the fetched record; it is an executable formalisation [S20]. Whether it was maintained after 2021 was not confirmed [unverified].

### 3.5 JSExplain (WWW 2018)

- Crossref record: "JSExplain", Arthur Charguéraud, Alan Schmitt, Thomas Wood, in *Companion of The Web Conference 2018 (WWW '18)*, 2018, DOI 10.1145/3184558.3185969 [S18]. The Crossref record carries no abstract; the fetched sources do not describe its relationship to JSCert/JSRef or its maintenance [unverified]. It is listed here because the brief named it as a candidate; existence and bibliographic details are confirmed [S18].

### 3.6 ESMeta — executable extraction from the ECMA-262 source text (current specification)

- **What it does.** "ESMeta is an ECMAScript Specification Metalanguage. It extracts a mechanized specification from a given version of ECMAScript/JavaScript specification (ECMA-262) and automatically generates language-based tools: a JavaScript interpreter, a double debugger, a conformance test synthesizer, and a specification type analyzer" [S4][S7].
- **Coverage of the current specification.** `esmeta extract` builds a specification model from `ecma262/spec.html` (the `ecma262` submodule); `-extract:target` accepts any git tag, branch or commit, with `es2026` given as an example [S4]. The v0.8.2 release notes (2026-11-09) include "Re-audit supported-features.json against ES2026" [S8]. This makes ESMeta the only artefact found that is derived directly from today's specification text rather than hand-written for an older edition.
- **Assurance model.** It is not a proof-assistant development: the output is a specification model (`esmeta.spec.Spec`), an IR program and a control-flow graph used as an executable interpreter; `esmeta test262-test` "runs the Test262 conformance suite against the mechanized specification to check that Test262 and ECMA-262 agree"; `esmeta fuzz` and `esmeta inject` synthesise conformance tests from specification coverage [S4]. Type analysis (`tycheck`, ASE 2021), coverage-guided fuzzing (ICSE 2021; PLDI 2023; TOSEM 2026) and polyfill generation (ASE 2026) are documented in the README [S4].
- **Use in TC39 processes.** The project site states ESMeta is "used in the CI of ECMA-262 and Test262" [S7]; the PLRG lab page says the tool "checks every proposed change to JavaScript itself, as part of how the language is developed" [S10].
- **Bugs found (project's own wiki).** Wiki tables: fixes to ECMA-262 — 5 open, 48 merged, 2 superseded; bugs in engines — GraalJS 12 fixed, JavaScriptCore 5 confirmed / 16 fixed, SpiderMonkey 1 open / 2 fixed, V8 1 open / 3 fixed; bugs in transpilers — Babel 5 confirmed / 25 fixed, SWC 10 confirmed / 21 fixed, Terser 9 confirmed / 6 fixed [S12].
- **Status.** Active: release v0.8.2 on 2026-11-09 [S8]; repository is under the `es-meta` GitHub organisation [S4].

### 3.7 The SharedArrayBuffer relaxed memory model (Watt et al., PLDI 2020) — Coq + Alloy

- arXiv:2005.10554, "Repairing and Mechanising the JavaScript Relaxed Memory Model" (Conrad Watt, Christopher Pulte, Anton Podkopaev, Guillaume Barbier, Stephen Dolan, Shaked Flur, Jean Pichon-Pharabod, Shu-yu Guo), submitted 21 May 2020; PLDI 2020 (DOI 10.1145/3385412.3385973) [S5].
- **Findings.** The JavaScript axiomatic memory model (based on C/C++11, but giving defined semantics to data races and being mixed-size) "does not support a compilation scheme to ARMv8 which is used in practice" and has an SC-DRF failure; the authors propose corrections and "use model checking, in Alloy, to generate small counter-examples" [S5].
- **What is verified in Coq.** Mechanisation of the JavaScript model (corrected and uncorrected), of the ARMv8 model, a "model-internal" SC-DRF proof, and a compilation-scheme correctness proof to ARMv8; for a non-mixed-size subset, compilation correctness to x86-TSO, Power, RISC-V, ARMv7 and ARMv8 via the Intermediate Memory Model (IMM) [S5].
- **Impact.** "As a result of our work, the JavaScript standards body (ECMA TC39) will include fixes for both issues in an upcoming edition of the specification" [S5].
- **Scope.** The memory model (ECMA-262 clause 29) only; it does not mechanise the core language [S5].

### 3.8 Coq mechanisation of JavaScript regular-expression semantics (ICFP 2024)

- Noé De Santo, Aurèle Barrière, Clément Pit-Claudel (EPFL), "A Coq Mechanization of JavaScript Regular Expression Semantics", *Proceedings of the ACM on Programming Languages*, 2024-08-15, DOI 10.1145/3674666 [S21].
- **What is verified.** From the publisher abstract: an "executable, proven-safe, faithful, and future-proof Coq mechanization of JavaScript regular expression (regex) matching, as specified by the latest published edition of ECMA-262 section 22.2"; "the first time that an industrial-strength regex language has been faithfully mechanized in an interactive theorem prover"; the authors "prove that JavaScript regex matching always terminates and is safe (no assertion failures)", verify "an optimization extracted from a state-of-the-art regex engine", and report that "the cost of updating the mechanization to account for changes in the original specification is reasonably low" [S21].
- **Validation.** "Our mechanization can be extracted to OCaml and JavaScript and linked with Unicode libraries to produce an executable regex engine that passes the relevant parts of the official Test262 conformance test suite" [S21].
- **Relevance.** This is the one item in the "why JavaScript-to-X is hard" list (regular expressions) with a modern, proof-assistant mechanisation, and it targets a specific clause rather than the whole language [S21].

### 3.9 JaVerT, JaVerT 2.0 and Gillian — separation-logic verification for ES5 JavaScript

- **JaVerT (POPL 2018, Santos et al.).** The "JavaScript Verification Toolchain" verifies functional-correctness properties of JavaScript programs annotated with pre/post-conditions and loop invariants; specifications are written in "JS Logic"; the program is converted to an intermediate language JSIL by a "logic-preserving compiler JS-2-JSIL"; `JSIL Verify` checks assertions in "JSIL Logic, a sound separation logic for JSIL"; internal functions of ECMAScript are specified axiomatically. The tool is described as semi-automatic and aimed at "critical JavaScript code, such as Node.js libraries describing frequently used data structures" [S13].
- **JaVerT 2.0 (POPL 2019, Fragoso Santos, Maksimović, Sampaio, Gardner).** Publisher abstract: "a symbolic analysis tool for JavaScript that follows the language semantics without simplifications. JaVerT 2.0 supports whole-program symbolic testing, verification, and, for the first time, automatic compositional testing based on bi-abduction. The meta-theory underpinning JaVerT 2.0 is developed modularly, streamlining the proofs and informing the implementation" [S23].
- **Gillian platform (current home).** The repository lists `Gillian-C` ("Instantiation of Gillian for CompCert-C"), `Gillian-JS` ("Instantiation of Gillian for ES5 JavaScript"), `GillianCore` and `wisl`; BSD-3-Clause; the repository's CI includes "Run test262 in parallel in CI" and the latest commit shown in the commit feed is dated 2026-11-26; the latest release is named `LAB-2026` [S14][S26].
- **Labels.** These are **validated** tools (annotations are checked by a run of the tool). The fetched sources do not state that the soundness of JS Logic / JSIL Logic or the JaVerT 2.0 metatheory is machine-checked in a proof assistant; the abstracts speak of "proofs" and "meta-theory" without naming one [S13][S23]. Treat "paper proof, not proof assistant" as **[inference]** pending the papers themselves [unverified].

### 3.10 Refined TypeScript and other type-soundness work

- **Refined TypeScript (RSC)** — Vekris, Cosman, Jhala (UCSD), PLDI 2016, DOI 10.1145/2908080.2908110. Publisher abstract: a "lightweight refinement type system for TypeScript" for static verification of higher-order imperative programs; a formal system is developed and, "by establishing type safety for the intermediate form, we prove safety for the input programs"; it is extended to TypeScript features (overloading, type reflection, ad-hoc type hierarchies, object initialisation) and evaluated on parts of Octane, D3, Transducers and the TypeScript compiler [S24]. The abstract does not say the proof is machine-checked [unverified].
- **Nested Refinement Types for JavaScript** — OpenAlex metadata only: Ravi Chugh (UC San Diego), 2013, no DOI [S27]. No abstract or venue was fetched; listed only as a lead [unverified].
- **No verified parser, verified refactoring, verified type checker for JavaScript, or verified sandbox** was found by the searches in §5. "Accessible Formal Methods for Verified Parser Development" appeared as a generic Crossref result, not JavaScript-specific.

### 3.11 TurboTV — SMT-based translation validation for V8's TurboFan (ICSE 2024)

- Seungwan Kwon, Jaeseong Kwon, Wooseok Kang, Juneyoung Lee, Kihong Heo (KAIST / Amazon), "Translation Validation for JIT Compiler in the V8 JavaScript Engine", ICSE 2024, DOI 10.1145/3597503.3639189 [S15][S17][S16].
- **What it checks.** "TurboTV is a translation validator for the JavaScript (JS) just-in-time (JIT) compiler of V8… an SMT-based translation validation (TV) that checks whether a specific compilation is semantically correct. We formally define the semantics of IR of TurboFan (JIT compiler of V8) as SMT encoding" [S17][S16]. It "validates all the optimization steps (called reductions) during the JIT compilation" for "intraprocedural optimizations of loop-free functions" [S17].
- **Method.** A two-stage strategy — UB checking and semantic equivalence checking — relying on "the absence of UB in JS based on the ECMAScript specification"; a fuzzer generates JS functions to exercise optimisations; the cost is amortised by running the validator over the fuzz corpus [S17].
- **Cross-language validation.** Coupling with Alive2 for LLVM IR, via Wasm bytecode: LLVM IR → Wasm → TurboFan IR; the paper reports "a miscompilation in the Wasm backend of LLVM that cannot be found by the existing TV for LLVM IR" [S17].
- **Label and scope.** This is **validated** (an SMT checker is run per compilation pair); the fetched material does not claim the validator itself is verified [S17]. It validates JIT-internal IR-to-IR reductions inside V8; it says nothing about JavaScript source-to-C/C# translation [S17][S16].
- **Related.** The same group's publication list includes "Optimization-Directed Compiler Fuzzing for Continuous Translation Validation" (PLDI 2025) [S15]; the fetched metadata does not tie it to JavaScript engines.

### 3.12 Verified compilation *to* JavaScript (topic 6)

- **ML5 → JavaScript.** Crossref record: "Thinking Outside the Box: Verified Compilation of ML5 to JavaScript", Joomy Korkut, DOI 10.14418/wes01.1.1413; the record has no publication date, venue or abstract [S25]. The title states verified compilation to JavaScript; the content, proof assistant and target JavaScript subset were not fetched [unverified].
- **CertiCoq-Wasm** appeared only as a YouTube search-result title ("[CoqPL'24] CertiCoq-Wasm: Verified compilation from Coq to WebAssembly") [S-query list]; it targets WebAssembly, not JavaScript, and was not fetched.
- **F*, Coq, Lean, Isabelle, Dafny, CertiCoq targeting JavaScript.** No verified compiler from any of these to JavaScript was confirmed in this pass. In particular, the brief's "F* to JavaScript (Fable)" pairing was not confirmed: no fetched source in this pass establishes an F*-to-JavaScript compiler (Fable's existence or target language was not checked) [unverified].

### 3.13 JavaScript converters: what their documentation claims (topic 5)

The wiki's converter documents (raw/converters/*.md) were read and searched for the terms "formal", "proof", "prove", "translation validation", "SMT", "refinement", "model check", "fuzz" and "differential test". Across all seven documents, the only matches are incidental (for example scriptc's lifetime contracts "where proved", Colony's "proof-of-concept" description, and the differential-testing notes in the Go/Rust document). **No converter in the wiki's corpus claims formal verification, mechanised semantics, translation validation, SMT-based equivalence checking or proof-carrying output** [L2–L8]. What their documentation does claim:

| Converter (as documented in raw/converters) | Correctness assurance documented | Source |
|---|---|---|
| Static Hermes (`shermes`) | Spec-conformance docs (`Features.md`, `SpecIncompat.md` list deviations); native compilation "experimental"; no proof/harness claim | L2 §3.1 |
| Porffor | Per-feature Test262 percentages; "Any divergence from Node is treated as a Porffor bug"; alpha | L2 §3.2 |
| scriptc | `scriptc coverage <file>` measures how much compiles; "experimental"; lifetime contracts where "proved" | L2 §3.3 |
| Perry | Claims Test262-style numbers; no proof claim | L2 §3.4 |
| oseo | Language-profile docs; no proof claim | L2 §3.5 |
| ts2c | README claims "about 70% of ES3"; no proof claim | L2 §3.6 |
| JS-CMP, jspp, jsxx, NectarJS/Nerd, TypeScript2Cxx, geatsc, tscc, etc. | Feature lists or nothing; jsxx author says "in no way compliant to any ECMAScript standard"; no proof claim | L2 §3.6–3.16 |
| JROC (js2il) | Test262 percentages in project claims; no proof claim | L3 |
| Javy, JS², Js2Py, CASTL, Godzilla and the other converters | Descriptions, READMEs; no proof claim | L4–L8 |

- **Web searches for verified converters.** Queries listed in §5 ("formally verified compiler JavaScript to C translation validation equivalence checking proof", "Static Hermes Porffor scriptc JavaScript compiler correctness verification proof", "JCert certifying compilation for JavaScript certified compiler", "verified JavaScript refactoring tool verified parser type checker sandbox formal proof Coq") returned no verified JavaScript-to-C/C++/C# compiler or verified JavaScript transpiler [§5]. The nearest academic hits were unrelated: C-to-Rust translation validation (R2C2, arXiv:2611.18036, found via an OpenAlex/Crossref result) and LLVM translation-validation work [§5].
- **Adjacent evidence that specification-based testing finds transpiler bugs (not proofs).** ESMeta's wiki records bugs found in JavaScript-to-JavaScript transpilers (Babel, SWC, Terser) by comparing against the ECMA-262 model [S12]. JavaScript-to-JavaScript tooling is out of scope for this wiki, but the result shows the technique available today: spec-model-based differential testing, not a proof about the translation [inference].

### 3.14 Formal methods in other JavaScript engines (topic 4)

- **V8.** TurboTV (above) is the one formal-methods-in-an-engine result found [S17][S16]. It is a research tool for validating TurboFan IR reductions, not a proof of the V8 compiler [S17].
- **JavaScriptCore / WebKit.** A search for "WebKit JavaScriptCore B3 JIT IR verification SMT solver Air register allocator validation" returned only the FTL JIT and B3 announcement material and general JIT discussion; no formal verification or SMT-based check of B3/DFG was found [§5]. Not separately searched: internal debug-validation passes in JavaScriptCore; no claim is made here about them [unverified].
- **Hermes / Static Hermes, SpiderMonkey, QuickJS, Moddable XS, Porffor, Boa, Jint, GraalJS.** No formal specification, mechanised IR semantics or proof was found in the fetched material or in the searches run (queries in §5). The Hermes documentation summarised in the wiki's raw/converter documents describes a typed language and spec-compatibility notes, not a formal verification [L2 §3.1]. This is a "none found" result from the queries run, not a proof of absence [unverified].
- **WebAssembly validators/compilers inside engines.** Not investigated in this pass; no claim is made [unverified]. The only related item seen was a search-result title "WasmCert-Coq" on Martin Bodin's page and a search result on "Weakening WebAssembly" (Watt et al.) — neither fetched for this document [S2][§5].

### 3.15 Test262 as a validation oracle (topic 8)

- **What Test262 is.** "Test262 is the implementation conformance test suite for the latest drafts (or most recent published edition)" of ECMA-262, ECMA-402 and ECMA-404; it is described in ECMA TR/104 and included in ECMA-414; goals include "cover[ing] every observable behavior specified in the ECMA-414 Standards Suite" [S11].
- **Size and caveats (as fetched, 2026-12-20).** "As of May 2025, Test262 consisted of over 50,000 individual test files covering the majority of the pseudo-code algorithms and grammar productions defined in the ECMA-414 Standards Suite… While test coverage is broad, TC39 does not consider coverage to be complete and as with any software project there exists the possibility of omissions and errors" [S11]. The wiki's own ECMAScript raw document also cites "over 50,000 individual test files" [L1 §2]. An exact count on 2026-12-20 was not confirmed.
- **How formal work uses it.**
  - JSCert/JSRef: "assess JSRef using test262" [S22]; KJS Table 1 records 64.6% of the core suite at that time [S6].
  - KJS: passed 2,782/2,782 core tests, and used the semantics to measure the suite's semantic coverage — finding 17 uncovered rules and 6 flaws in the standard [S6].
  - ESMeta: `esmeta test262-test` runs Test262 against the extracted specification "to check that Test262 and ECMA-262 agree", and `esmeta fuzz`/`inject` synthesise new tests from specification coverage [S4]; Test262's CI runs ESMeta [S7].
  - Coq RegExp mechanisation: extracted engine "passes the relevant parts of the official Test262 conformance test suite" [S21].
  - Gillian: the repository CI includes "Run test262 in parallel in CI" [S14].
- **What Test262 establishes and does not.** It establishes conformance of an implementation (or an executable model) on the behaviour its tests exercise, with the coverage caveats above. It does not establish a semantic-preservation theorem between a source program and a translated program, does not cover host behaviour outside ECMA-262/402/404, and — as KJS demonstrated — can miss semantic rules described in the specification [S6][S11]. [inference] A passing Test262 run is "tested", never "verified" in this document's labelling.

---

## 4. Gaps and observations

### 4.1 The gap between mechanised semantics and ECMA-262 2026/2027

- The published edition as of 2026-12-20 is **ECMA-262, 17th edition, June 2026 (ECMAScript 2026)**, and the living draft at tc39.es/ecma262 is the **ECMAScript 2027 Language Specification, "the eighteenth edition"**, header "Draft ECMA-262 / December 17, 2026" [L1 §1.3, verified 2026-12-20; S9].
- Full-language mechanised semantics stop at **ES5 (JSCert, 2014)** and **ES5.1 (KJS, 2015)** [S22][S6]. Searches for mechanisations of ES2015+ features (classes, modules, generators, async, Proxy, private fields) in Coq, Isabelle, Lean, HOL4, Dafny or Sail found none [§5].
- The current-specification-wide artefact is **ESMeta**, and it is an executable extraction from the specification source, not a proof [S4][S7]. The two modern specified behaviours with Coq proofs are the **memory model** (clause 29) and **RegExp matching** (§22.2) [S5][S21].
- **Has anyone mechanised the specification text directly?** Yes, in the executable-extraction sense: ESMeta parses `ecma262/spec.html` and builds a specification model and interpreter, tracking the specification through git tags and branches [S4]. I found no work that generates a proof-assistant mechanisation directly from the ECMA-262 text [inference from the absence of findings].

### 4.2 Cost of mechanisation — what the published work says

| Evidence | Statement | Source |
|---|---|---|
| KJS development | "took only four months by a first year PhD student, with no prior knowledge of JavaScript or of the K semantic framework" | [S6] |
| JSCert development | "involved 8 people, including domain experts of JavaScript and of Coq, for a year" (KJS authors' account) | [S6] |
| JSCert approach | Inductive Coq specification is not executable; an interpreter had to be written and proved correct, which KJS's authors call "a huge effort" | [S6] |
| KJS approach | Executability allowed incremental testing; formalising the specification's pseudo-code style "expedites the semantics development" | [S6] |
| RegExp mechanisation | "the cost of updating the mechanization to account for changes in the original specification is reasonably low" | [S21] |
| ESMeta | No published effort figure was fetched; the project continuously extracts the current specification and runs in TC39 CI | [S4][S7] |

### 4.3 Which "hard JavaScript" items have a mechanised treatment

Mapping the recurring list in `docs/wiki/concepts/why-js-to-x-is-hard.md` [L9] against what was found:

| Hard item (why-js-to-x-is-hard.md) | Mechanised treatment found | Coverage/edition |
|---|---|---|
| Numbers (double, −0, NaN, 32-bit ops, BigInt) | Core semantics of JSCert/KJS/S5 | ES5/5.1. **BigInt (ES2020)**: none found |
| Strings (UTF-16 code units, lone surrogates) | Core semantics of JSCert/KJS | ES5/5.1; later String features not found |
| Objects and prototypes, getters/setters | JSCert, KJS, S5, JaVerT/JaVerT 2.0 (heap/property-descriptor predicates) | ES5; **Proxy/Reflect (ES2015)**: none found |
| Closures and `this` | ES5 semantics; JaVerT models closures | ES5; `let`/`const` TDZ, arrow functions not found |
| Garbage collection | None found (the ES5 semantics model allocation abstractly) | — |
| Exceptions / `try`/`catch`/`finally` | KJS exception semantics; ES5 semantics | ES5 |
| Async and the event loop (Promises, generators, async/await, jobs) | None found. (The memory-model work is about SharedArrayBuffer, not the job queue) | — |
| `eval` and dynamic code | JSCert appeals to a "perfect parsing oracle"; KJS uses K's parser; no verified parser found | ES5 only |
| Regular expressions | Coq mechanisation of ECMA-262 §22.2 (termination, safety; extracted engine passes Test262) | Latest published ECMA-262 §22.2 as of 2024 [S21] |
| Modules (live bindings, cycles, top-level await, `import()`) | None found | — |
| `Intl` and `Temporal` | None found (ECMA-402 is outside all mechanisations found; ESMeta covers ECMA-262) | — |
| Host interop / security boundary | Outside ECMA-262; not mechanised by any item found | — |
| Code-size limits | Not a semantics item | — |

### 4.4 Summary of assurance labels found

- **Verified** (machine-checked in a proof assistant): JSCert→JSRef correctness [S22]; the SharedArrayBuffer memory model, SC-DRF and compilation proofs [S5]; the RegExp §22.2 mechanisation [S21].
- **Validated** (checker run per result, checker not verified in the fetched sources): TurboTV SMT translation validation [S17]; JaVerT/JaVerT 2.0/Gillian symbolic verification of annotated programs [S13][S23][S14].
- **Tested**: KJS against Test262 [S6]; S5 and λJS [S6]; ESMeta against Test262 and by fuzzing [S4]; the extracted regex engine against Test262 [S21]; every converter's documented evidence [L2–L8].
- **Formal executable specification** (not a proof assistant): KJS, JSkel, ESMeta [S6][S20][S4].

### 4.5 Answer to topic 5: formal verification in JavaScript converters

- **No JavaScript-to-C/C++/C# converter, and no JavaScript-to-other-language converter documented in this wiki, was found with any claim of formal verification, mechanised semantics, translation validation, SMT-based equivalence checking, or proof-carrying output.** The project documentation summarised in the wiki's converter raw documents makes conformance and testing claims only (Test262, differential testing, fuzzing) [L2–L8].
- The searches that led to this negative result are listed in §5; queries included "formally verified compiler JavaScript to C translation validation equivalence checking proof", "Static Hermes Porffor scriptc JavaScript compiler correctness verification proof", and "JCert certifying compilation for JavaScript certified compiler". No page returned by these queries named a verified JavaScript-to-C/C++/C# converter.
- The closest formal-methods work on a JavaScript compiler pipeline is TurboTV, and it validates **V8 TurboFan IR-to-IR reductions**, not a source-to-source or source-to-target translation [S17][S16].
- The closest specification-based bug-finding on translators is ESMeta's, for **JavaScript-to-JavaScript** transpilers (Babel, SWC, Terser) [S12].

### 4.6 Lessons for a JavaScript-to-C++/C# converter [inference]

The following is my reasoning from the sources above, not a claim made by any source.

- **A CompCert-style proof would need three things, none of which exists today for modern JavaScript.** It needs (a) a formal semantics of the source language subset accepted by the converter, (b) a formal semantics of the target language (or of the emitted runtime + target fragment), and (c) a machine-checked proof that each translation preserves behaviour. (a) exists only for ES5/ES5.1 [S22][S6], not for the ES2015+ features the converters document as hard [L9]; (b) is not provided by a complete formal semantics of C++ or C# in the sources found; CompCert itself works for a C subset, and Gillian's C instantiation is for CompCert-C [S14].
- **The two viable-looking routes are both much weaker than "verified converter".** The first is to define a small typed subset and prove its translation correct (the scale of the ES5 work — 8 person-years for JSCert, 4 months for KJS [S6] — suggests a subset would be feasible but only for a language much smaller than the converters' inputs). The second is per-compilation validation, as TurboTV does for TurboFan IR: for a translator whose output is C++/C#, an SMT-based equivalence check between a formalised JavaScript fragment and formalised C++/C# fragments (plus the runtime) would be a research prototype, not an off-the-shelf addition [S17].
- **Reusable verified pieces exist only at clause level.** The Coq RegExp mechanisation (§22.2) [S21] is directly relevant to one hard item, and the Coq memory-model development [S5] to SharedArrayBuffer if a converter supported it. Neither covers objects, closures, exceptions or async.
- **ESMeta suggests a realistic intermediate goal:** a specification-derived executable model of the relevant ECMA-262 clauses can serve as an oracle for differential testing of a converter's runtime or output (ESMeta itself checks Test262 against ECMA-262 and synthesises tests [S4]). That yields **tested** assurance, not a proof.
- **The gap is largest exactly where converters struggle.** The items in `why-js-to-x-is-hard.md` — BigInt, strings' lone surrogates, Proxy, `let`/`const` TDZ, GC, async/event loop, `eval`, modules, `Intl`/`Temporal` — have no mechanised treatment in any source found; two of the thirteen (regex and the memory model) have Coq mechanisations, and the rest are ES5-era or absent [L9][S6][S21][S5].

---

## 5. Sources

### 5.1 URLs fetched (successful)

| Ref | URL | What it supports |
|---|---|---|
| S1 | https://github.com/jscert/jscert | JSCert repo: "A Coq specification of ECMAScript 5 (JavaScript) with verified reference interpreter"; Coq 8.4.6; build/test deps; native-library axiom caveat; `Admitted`/`make proof`; "perfect parsing oracle" for `eval` |
| S2 | https://mbodin.github.io/ | Martin Bodin's page: lists JSCert among formalisations he worked on; Coq/Rocq; "skeletons" formalism; WebAssembly (WasmCert) |
| S3 | https://github.com/kframework/javascript-semantics | KJS repo README: passes all 2,782 core Test262 tests; coverage metric; verification/security-attack folders; build on Java 8/Ubuntu 14.04; standard-library limits |
| S4 | https://github.com/es-meta/esmeta | ESMeta README: extract from `ecma262/spec.html`, `-extract:target=es2026`, commands, `test262-test`, `fuzz`, `inject`, `gen-poly`, papers (ASE 2021, ESEC/FSE 2022, ICSE 2021, PLDI 2023, TOSEM 2026, ASE 2026), v0.8.2 |
| S5 | https://arxiv.org/abs/2005.10554 | Watt et al., "Repairing and Mechanising the JavaScript Relaxed Memory Model": abstract, authors, Alloy + Coq, ARMv8/SC-DRF proofs, TC39 fixes, PLDI 2020 DOI |
| S6 | https://daejunpark.github.io/papers/p346-park.pdf | KJS PLDI 2015 paper: abstract, intro, §3–6, Table 1 (2,782/2,782 KJS; S5 2,470/345 87.7%; JSCert 1,796/986 64.6%; engines), Table 2 (17 uncovered rules), Table 3, development cost, related work (Herman & Flanagan, Maffeis et al., Guha et al., Politz et al., Bodin et al.) |
| S7 | https://es-meta.github.io/ | ESMeta project site: "mechanized specification" description; used in CI of ECMA-262 and Test262; bugs-found wiki link |
| S8 | https://github.com/es-meta/esmeta/releases.atom | ESMeta release feed: v0.8.2 updated 2026-11-09; release notes include "Re-audit supported-features.json against ES2026" |
| S9 | https://tc39.es/ecma262/ | Living draft: "Draft ECMA-262 / December 17, 2026", "ECMAScript® 2027 Language Specification", "the eighteenth edition"; TOC clauses 1–29 |
| S10 | https://plrg.korea.ac.kr/ | Korea University PLRG lab page: ESMeta "checks every proposed change to JavaScript itself, as part of how the language is developed" |
| S11 | https://github.com/tc39/test262 | Test262 README: covers ECMA-262/402/404; ECMA TR/104 and ECMA-414; "As of May 2025 … over 50,000 individual test files"; "TC39 does not consider coverage to be complete" |
| S12 | https://github.com/es-meta/esmeta/wiki | ESMeta wiki: fixes to ECMA-262 (5 open, 48 merged, 2 superseded); engine bug tables (GraalJS, JSC, SpiderMonkey, V8); transpiler bug tables (Babel, SWC, Terser) |
| S13 | https://blog.acolyer.org/2018/01/19/javert-javascript-verification-toolchain/ | Summary of JaVerT (Santos et al., POPL 18): JS Logic, JS-2-JSIL, JSIL Logic sound separation logic, axiomatic internal functions, semi-automatic target |
| S14 | https://github.com/GillianPlatform/Gillian | Gillian repo: Gillian-C (CompCert-C), Gillian-JS (ES5 JavaScript), GillianCore, wisl; BSD-3-Clause; CI runs test262; release LAB-2026 |
| S15 | https://kihongheo.kaist.ac.kr/publications.html | Publication list: "Translation Validation for JIT Compiler in the V8 JavaScript Engine" (ICSE 2024); "Optimization-Directed Compiler Fuzzing for Continuous Translation Validation" (PLDI 2025) |
| S16 | https://prosys.kaist.ac.kr/turbo-tv | TurboTV project page: "Translation validation for TurboFan"; SMT-based TV; staged strategy; fuzzing; cross-language LLVM→TurboFan; "discovered a new miscompilation in LLVM" |
| S17 | https://kihongheo.kaist.ac.kr/publications/icse24.pdf | TurboTV ICSE 2024 paper: abstract, intro, overview; "first SMT-based TV for TurboFan"; semantics of TurboFan IR as SMT encoding; loop-free intraprocedural optimisations; UB + equivalence two-stage; Alive2 cross-language TV via Wasm |
| S18 | https://api.crossref.org/works?query.bibliographic=JSExplain+double+debugger+JavaScript&rows=3&select=title,author,issued,container-title,DOI | Crossref record: "JSExplain", Charguéraud, Schmitt, Wood, Companion of WWW 2018, DOI 10.1145/3184558.3185969 |
| S19 | https://api.archives-ouvertes.fr/search/?q=title_t:JSkel&fl=title_s,abstract_s,uri_s,producedDate_s,authFullName_s&wt=json | HAL API record: "JSkel: Towards a Formalization of JavaScript's Semantics", Khayam, Noizet, Schmitt, 2021-04-07, hal-03509431, abstract |
| S20 | https://inria.hal.science/hal-03509431v1 | HAL page: JFLA 2021, April 2021, pp. 1–22; abstract |
| S21 | https://api.crossref.org/works?query.bibliographic=Coq+Mechanization+JavaScript+Regular+Expression+Semantics+ICFP&rows=3&select=title,author,issued,container-title,DOI,abstract | Crossref record + publisher abstract: De Santo, Barrière, Pit-Claudel, PACMPL 2024-08-15, DOI 10.1145/3674666; Coq mechanisation of ECMA-262 §22.2; termination/safety proofs; Test262 |
| S22 | https://api.crossref.org/works?query.bibliographic=Trusted+Mechanised+JavaScript+Specification+Bodin+Chargueraud+Gardner+Maffeis&rows=2&select=title,author,issued,container-title,DOI,abstract | Crossref record + publisher abstract: JSCert POPL 2014 (DOI 10.1145/2578855.2535876); authors; "Coq proof that JSRef is correct with respect to JSCert"; Test262 assessment |
| S23 | https://api.crossref.org/works?query.bibliographic=JaVerT+2.0+Compositional+Symbolic+Execution+for+JavaScript&rows=2&select=title,author,issued,container-title,DOI,abstract | Crossref record + abstract: JaVerT 2.0, POPL 2019 (PACMPL, DOI 10.1145/3290379), Fragoso Santos, Maksimović, Sampaio, Gardner; symbolic testing/verification/bi-abduction |
| S24 | https://api.crossref.org/works?query.bibliographic=Refinement+types+for+TypeScript+Vekris+Bierman+Gunter&rows=2&select=title,author,issued,container-title,DOI,abstract | Crossref record + abstract: "Refinement types for TypeScript" (RSC), Vekris, Cosman, Jhala, PLDI 2016 (DOI 10.1145/2908080.2908110); formal system, type safety proof, benchmarks |
| S25 | https://api.crossref.org/works?query.bibliographic=Thinking+Outside+the+Box+Verified+Compilation+of+ML5+to+JavaScript&rows=2&select=title,author,issued,container-title,DOI,abstract | Crossref record: "Thinking Outside the Box: Verified Compilation of ML5 to JavaScript", Joomy Korkut, DOI 10.14418/wes01.1.1413 (no date/abstract in record) |
| S26 | https://github.com/GillianPlatform/Gillian/commits/master.atom | Commit feed: latest commit 2026-11-26 ("Add State.Executable…"), confirming 2026 activity |
| S27 | https://api.openalex.org/works/W210865015?select=title,publication_year,doi,authorships | OpenAlex record: "Nested Refinement Types for JavaScript", Ravi Chugh (UCSD), 2013, no DOI |
| S28 | https://api.crossref.org/works?query.bibliographic=S5+Modular+Efficient+Formalisation+Real-World+JavaScript&rows=2&select=title,author,issued,container-title,DOI | Crossref query: no matching S5 record returned (unrelated results only) |

### 5.2 URLs fetched that failed

| URL | Result |
|---|---|
| https://psvg.doc.ic.ac.uk/publications/Bodin2014Trusted.pdf | `unreachable_host`: DNS resolution failed |
| http://jscert.org/ | `unreachable_host`: navigation wait exceeded with no rendered content |
| https://api.semanticscholar.org/graph/v1/paper/search?query=S5… | `unreachable_host`: retry budget exhausted |
| https://api.crossref.org/works?query.bibliographic=JSkel+formalization+JavaScript+semantics… | Fetched, but returned no JSkel record (unrelated results) |

### 5.3 Search queries run (via the mx-agent-remote bridge)

Searches were run with `mcp__mx-agent-remote__search_web`; several returned `google_serp` rate-limited or partial coverage, in which case Crossref, OpenAlex, HAL and direct fetches were used instead.

1. "JSCert trusted mechanised JavaScript specification Coq ES5"
2. "KJS complete formal semantics of JavaScript K framework Park Stefanescu Rosu"
3. "ESMeta ECMAScript specification executable semantics tool KAIST"
4. "JavaScript relaxed memory model mechanised semantics Watt SharedArrayBuffer"
5. "JSkel formalization JavaScript semantics Coq HAL Inria" (google_serp rate-limited)
6. "S5 modular efficient formalisation real-world JavaScript Politz Krishnamurthi" (rate-limited)
7. "JSExplain JavaScript specification executable interpreter debugger" (rate-limited)
8. "Coq Mechanization of JavaScript Regular Expression Semantics ICFP 2024" (rate-limited; one YouTube hit)
9. "JSCert JSRef test262 results ES5 specification bugs found Coq 2014"
10. "S5 A Modular, Efficient Formalisation of Real-World JavaScript Politz Eliopoulos Guha Krishnamurthi" (rate-limited)
11. "JaVerT JavaScript verification toolchain separation logic symbolic execution"
12. "JCert certifying compilation for JavaScript certified compiler" (no relevant result)
13. "formally verified compiler JavaScript to C translation validation equivalence checking proof"
14. "TypeScript type system soundness formal proof verified type checker JavaScript subset"
15. "Static Hermes Porffor scriptc JavaScript compiler correctness verification proof" (no relevant result)
16. "WebKit JavaScriptCore B3 JIT IR verification SMT solver Air register allocator validation"
17. "mechanised formal semantics ECMAScript 2015 ES6 JavaScript classes generators promises Coq Isabelle Lean proof assistant" (no relevant result)
18. "verified JavaScript refactoring tool verified parser type checker sandbox formal proof Coq" (no relevant result)
19. "verified compilation to JavaScript Coq Lean Isabelle Dafny F* compiler backend proof" (no relevant result; no google_serp hits)

### 5.4 Local documents consulted

| Ref | Path | Use |
|---|---|---|
| L1 | docs/raw/javascript.md | ECMA-262 17th edition June 2026; ECMA-2027 living draft; Test262 "over 50,000 individual test files"; spec structure |
| L2 | docs/raw/converters/js-to-c-cpp.md | Converter/engine summaries (Static Hermes, Porffor, scriptc, ts2c, jsxx, etc.); grep for formal-verification terms |
| L3 | docs/raw/converters/js-to-csharp.md | JROC, Okojo, managed engines; grep |
| L4 | docs/raw/converters/js-to-java.md | Grep for formal-verification terms |
| L5 | docs/raw/converters/js-to-python-ruby.md | Verification section; Js2Py; grep |
| L6 | docs/raw/converters/js-to-go-rust.md | Differential-testing notes; grep |
| L7 | docs/raw/converters/js-to-php-lua.md | CASTL, Colony, Godzilla; grep |
| L8 | docs/raw/converters/js-to-wasm.md | Javy, JS², wasm targets; grep |
| L9 | docs/wiki/concepts/why-js-to-x-is-hard.md | The recurring hard-semantics list mapped in §4.3 |
| L10 | docs/SCHEMA.md §6, docs/wiki/conventions.md | Citation and labelling rules |

---

## 6. Unverified / could not confirm

- **JSCert repository activity after 2014.** The repo page fetch did not include commit/release dates; no commit or release feed was fetched. Maintenance as of 2026-12-20 is **[unverified]**.
- **JSCert POPL 2014 paper PDF.** Direct URLs on `doc.ic.ac.uk` were blocked (anti-bot) and `psvg.doc.ic.ac.uk` failed DNS; the abstract and author list come from the Crossref record [S22], not the PDF. Specific bugs JSCert found in the ES5 specification were **[unverified]** — the abstract says only "to clarify ambiguities in the ECMA standards" [S22].
- **Author list in the brief.** The brief named "Bodin, Charguéraud, Filardo, Gardner, Maffeis, Naudžiūnienė, Politz, Smith, Tobin-Hochstadt, Wright" for JSCert. The fetched Crossref record names Bodin, Charguéraud, Filaretti, Gardner, Maffeis, Naudziuniene, Schmitt, Smith; Politz, Tobin-Hochstadt and Wright do not appear in that record [S22].
- **KJS maintenance after 2015.** No commit or release date was fetched; the README targets Java 8 and Ubuntu 14.04 [S3].
- **S5 and λJS papers.** Not fetched; characterisations and figures come from the KJS paper's related-work section and Table 1 [S6]. S5's 2012 date is from KJS's text. The S5 paper's venue, proof assistant/framework and current status are **[unverified]**.
- **JSExplain.** Only the Crossref bibliographic record was fetched [S18]; the paper's content, its relation to JSCert/JSRef, and maintenance are **[unverified]**.
- **JSkel.** Coverage (which ECMAScript edition/subset), any Test262 results, and maintenance after 2021 were not fetched [S20].
- **JaVerT / JaVerT 2.0 soundness mechanisation.** The fetched abstracts and summary speak of a "sound separation logic" and "meta-theory … proofs" without stating that these are machine-checked; whether any part is formalised in a proof assistant is **[unverified]**.
- **Refined TypeScript proof mechanisation.** The abstract says "we prove safety" but does not say the proof is machine-checked [S24].
- **TurboTV after ICSE 2024.** Project page and paper were fetched [S16][S17]; whether the tool or artefact is maintained as of 2026-12-20 was not confirmed.
- **Formal methods in other engines.** No formal specification, mechanised IR semantics or proof was found for SpiderMonkey, JavaScriptCore B3/DFG, Hermes/Static Hermes, QuickJS, Moddable XS, Porffor, Boa, Jint or GraalJS. Specific items not separately searched: Hermes bytecode verification, V8 Torque's type system, WebAssembly validator verification inside engines, GraalJS/Graal compiler verification. "None found" reflects the searches in §5.3, not proof of absence.
- **WebAssembly.** The formal-verification landscape for WebAssembly (for example WasmCert-Coq, mentioned on Martin Bodin's page [S2], and "Weakening WebAssembly" seen only as a search result) was not researched for this document; another research document may cover it.
- **JCert ("certifying compilation for JavaScript").** The name from the brief could not be confirmed from any fetched source; a web search for "JCert certifying compilation for JavaScript certified compiler" returned no relevant result. Its existence is **[unverified]**.
- **Verified languages targeting JavaScript.** Only the Crossref record "Thinking Outside the Box: Verified Compilation of ML5 to JavaScript" (Joomy Korkut) was confirmed, with no date or abstract [S25]. F*→JavaScript (the brief pairs this with "Fable"), Coq→JavaScript (jsCoq or extraction), Lean→JavaScript, Isabelle→JavaScript (Isabelle.js), Dafny→JavaScript and CertiCoq→JavaScript were not confirmed from fetched sources. "CertiCoq-Wasm" appeared only as a YouTube search-result title (Coq → WebAssembly, not JavaScript).
- **ECMA-262 17th edition (June 2026).** Not re-fetched from ecma-international.org in this pass; taken from `docs/raw/javascript.md` §1.3, whose sources were verified on 2026-12-20 [L1]. The living draft was fetched directly: ECMAScript 2027, 18th edition, Draft ECMA-262 / December 17, 2026 [S9].
- **Test262 exact size on 2026-12-20.** The README states "As of May 2025, … over 50,000 individual test files" [S11]; a current file count was not obtained.
- **JISET.** "JISET: JavaScript IR-Based Semantics Extraction Toolchain" appeared only as search-result titles from KAIST pages; its page was not fetched and its relationship to ESMeta (which cites ICSE 2021/ASE 2021 work) was not confirmed [unverified].
- **Adjacent papers seen only in query results (not read):** "Sound regular expression semantics for dynamic symbolic execution of JavaScript" (Loring, Mitchell, Kinder, 2019); "Optimization-Directed Compiler Fuzzing for Continuous Translation Validation" (PLDI 2025) [S15]; "R2C2: C-to-Rust Translation Validation at the LLVM IR Level" (arXiv:2611.18036, 2026) [§5.3 query 13]; "Accessible Formal Methods for Verified Parser Development" (generic result) [§5.3 query 18].
- **Search-channel limitations.** The mx-agent-remote bridge's `google_serp` provider was rate-limited for part of the session, and several `dl.acm.org`, `doc.ic.ac.uk`, `researchgate.net`, `sciencedirect.com` and `semanticscholar.org` targets were blocked or unreachable; Crossref, OpenAlex, HAL and direct GitHub/tc39/es-meta fetches were used as substitutes where possible.