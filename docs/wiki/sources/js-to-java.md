---
title: JavaScript to Java
type: source
summary: 19 implementations on the JVM; JavaScript-to-Java is a runtime problem, not a transpilation one, and only GaltaJS emits Java source.
tags: [converters, engine, transpiler]
sources: [raw/converters/js-to-java.md]
updated: 2026-12-20
---

# JavaScript to Java

Covers implementations that take JavaScript to Java source or JVM bytecode, and those that run JavaScript on the JVM. The raw document has six sections.

## What was found

19 in-scope implementations (20 table rows, because Rhino's `jsc` compiler is listed separately from the Rhino engine), plus 10 reverse-direction or frequently confused tools.

| Category | Count | Projects |
|---|---|---|
| JavaScript → Java source transpiler | 1 | GaltaJS (Monflabs, 0.8.0, 2026-10-02) |
| JavaScript engines written in Java (3 also compile to JVM bytecode) | 7 | GraalJS, OpenJDK Nashorn (bytecode with `invokedynamic`), Nashorn Monflabs (bytecode with `invokedynamic`), Rhino (includes `jsc` AOT `.class` compiler), DynJS, RingoJS, Nodyn |
| Native or Wasm engine bindings | 7 | Javet and J2V8 (V8); quickjs-java, quickjs-wasm-java, quickjs4j, quickjs-kt (QuickJS); JavaScriptCore via Java-GI |
| Browser or OS WebView embeddings | 4 | JavaFX WebView, JCEF, JxBrowser, Android `JavaScriptEngine` |

## The state of the art

- **"JavaScript to Java" is a runtime problem, not a transpilation problem.** The only JavaScript → Java-source transpiler found, GaltaJS, emits a compilation unit that calls its own runtime library (one Java class per script or module, one local class per function, scopes as `Object[]` arrays). It describes itself as a "prototyping library" and requires Java 21+.
- **Most complete: GraalJS**, which claims full ECMAScript 2026 compatibility, ECMA-402 on by default, ES modules, `Temporal` in ES2027 mode, and a Node.js runtime. Best performance needs the GraalVM JDK; a stock JDK is documented as unsupported and "significantly worse".
- **Real V8: Javet** (V8 15.9.128.65 / Node.js 26.14.0; release 6.0.5 on 2026-12-13) and **J2V8** (6.3.4, 2025-11-14, after a four-year gap).
- **Pure-Java alternative: the Monflabs Nashorn fork** (2026.0.0, 2026-09-16, JDK 25+), which claims ECMAScript 2026 plus Annex B, excludes proper tail calls and ECMA-402, and reports "none fail" of roughly 78,600 selected test262 executions.
- **Legacy engines**: OpenJDK Nashorn 15.7 implements ES5.1 plus a short ES6 list; Rhino 1.9.3 (2026-12-11) still rejects `class` syntax and `async`/`await`.

## What breaks when JavaScript crosses into Java

- **Numbers are boxed, not `double`.** No implementation represents JavaScript numbers uniformly as Java `double`.
- **`undefined` and `null`** are distinct in JavaScript and awkward in Java; each binding maps them differently.
- **Closures versus lambdas.** Java lambdas capture effectively final values; JavaScript closures capture mutable bindings.
- **Exceptions** have no uniform model across the bindings.
- **Asynchrony and threads.** JavaScript is single-threaded with an event loop; the JVM is threaded. Each project answers differently (share-nothing contexts, one thread per V8 runtime, virtual threads for generators).
- **JVM code-size limits**: 64K methods and constant pools, and an 8000-byte JIT threshold, force large bundles to be split.

## Related pages

- [Converter landscape](../analyses/converter-landscape.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)
- [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [AOT compilers](../concepts/aot-compilers.md) · [Embedded engines](../concepts/embedded-engines.md)
- [JavaScript engines](../entities/javascript-engines.md) · [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md)

## Sources

- [raw/converters/js-to-java.md](../../raw/converters/js-to-java.md) — §1 summary, §2 landscape table, §3 detail, §4 gaps, §6 unverified.

## Unverified

- **No conformance claim was reproduced.** GraalJS's "fully compatible with ECMAScript 2026", Monflabs Nashorn's "none fail", GaltaJS's "0 failing files" and Rhino's 71%/71% are all project-authored numbers.
- **`margelo/typescript-art`** (a TypeScript-subset → JVM bytecode compiler) and **Avatar.js** both returned 404 and are excluded.
- **J2V8**: the V8 version bundled in 6.3.4 was not verified.
- **Rhino**: modules, optional chaining, nullish coalescing, private fields and `Intl` are not covered by its compatibility table.
- **Android `JavaScriptEngine`**: the engine identity is not stated by the project; V8 attribution is secondary.
- **QuickJS bindings**: none itemises the ECMAScript edition of the QuickJS it bundles.
