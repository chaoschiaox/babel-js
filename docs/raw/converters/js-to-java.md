# JavaScript to Java / JVM Converters: Landscape and Implementation Notes

*Research date: 2026-12-20. Every version number, date, licence and conformance figure below was taken from a page fetched on that date; where a statement is the project's own claim (for example a test262 pass rate) it is labelled as such. Items that could not be checked are collected in the final section.*

---

## 1. Summary

This document covers **19 implementations** that take JavaScript as input and target the JVM — either by translating it (to Java source or JVM bytecode) or by running it (pure-Java engines, polyglot runtimes, native engine bindings, browser engines) — plus **10 reverse-direction or frequently-confused tools** (Java, Kotlin or Scala to JavaScript transpilers, a JVM implemented in JavaScript, and one mislabelled npm package) that are listed briefly so they are not mistaken for JavaScript-to-Java converters.

**The single most important finding is that "JavaScript to Java" is overwhelmingly a *runtime* problem in this ecosystem, not a *transpilation* problem.** Almost nothing translates JavaScript into Java that a developer would recognise as Java. Of the 19 in-scope implementations (20 rows in the landscape table, because Rhino's `jsc` compiler is listed separately from the Rhino engine):

- **1 is a genuine JavaScript-to-Java-source transpiler**: GaltaJS (Monflabs, 0.8.0, October 2026). It compiles a JavaScript AST to Java source — but the output is a *compilation unit that calls GaltaJS's own runtime library* (one Java class per script or module, one Java local class per JavaScript function, scopes as `Object[]` arrays), intended for shipping JavaScript libraries as Java classes and for speed, not for producing idiomatic Java.
- **7 are JavaScript engines written in Java** (GraalJS, OpenJDK Nashorn, Nashorn Monflabs, Rhino, DynJS, the Rhino-based RingoJS platform, and the dormant Nashorn-based Nodyn). Three of them also produce JVM bytecode: OpenJDK Nashorn and Nashorn Monflabs compile every script to JVM bytecode linked with `invokedynamic` in memory, and Rhino ships the ahead-of-time `jsc` compiler that turns JavaScript into `.class` files.
- **7 are bindings to native engines** (Javet and J2V8 for V8; quickjs-java, quickjs-wasm-java, quickjs4j and quickjs-kt for QuickJS; JavaScriptCore through Java-GI).
- **4 are browser or operating-system embeddings** (JavaFX WebView, JCEF, JxBrowser and Android's `JavaScriptEngine`).

**Which approaches dominate.** Engines and bindings dominate. V8 bindings are the pragmatic choice when the goal is "run real-world JavaScript inside a Java application" — Javet (V8 15.9.128.65 / Node.js 26.14.0, release 6.0.5 on 2026-12-13) is the most actively maintained, followed by J2V8 (6.3.4, 2025-11-14, after a four-year gap). QuickJS bindings appear in four projects with three different integration strategies (Rust/JNI, WebAssembly on Chicory, and WebAssembly-to-Java-bytecode on Endive). On the pure-Java side, GraalJS is the reference implementation; OpenJDK Nashorn is in low-activity maintenance on ECMAScript 5.1 plus a few ES6 features; Rhino is actively maintained but still a partial ES6-level engine; and the Monflabs Nashorn fork (2026.0.0, September 2026) is a new, single-organisation effort that claims full ECMAScript 2026.

**Honest state of the art — can real-world JavaScript run on the JVM?**

- *Most complete option overall*: **GraalJS**. Its README and documentation claim full compatibility with the **ECMAScript 2026** specification, ECMA-402 internationalisation enabled by default, ES modules, `Temporal` (in ES2027 mode), and a Node.js runtime that "runs the GraalJS engine instead of Google V8". Its cost is weight: best performance requires the GraalVM JDK with the Graal JIT, and running on a stock JDK is documented as unsupported and "significantly worse" in performance. Whether the ECMAScript 2026 claim is *true* is not something this research independently verified (no test262 run); the claim comes from the project's own documentation.
- *Most complete "by construction"*: **Javet** and **J2V8**, because they execute the actual V8 engine (Javet also runs Node.js), and the **QuickJS bindings**, which execute the actual QuickJS engine. These inherit the engine's language coverage, but V8/QuickJS are single-threaded per isolate, the native binaries constrain platforms, and object lifetimes must be managed explicitly.
- *Most complete pure-Java alternative to GraalJS*: the **Monflabs Nashorn fork**. It claims ECMAScript 2026 (ECMA-262 17th edition) plus Annex B, with two stated exclusions — proper tail calls and ECMA-402 (`Intl`) — and claims that of roughly 78,600 selected test262 executions "none fail with the engine's defaults". It is, however, a fork published for the first time as `2026.0.0` on 2026-09-16, requires JDK 25+, and is not affiliated with OpenJDK. **GaltaJS** makes an even stronger conformance claim (zero failing test262 files in interpreted, optimised and transpiled modes, re-verified 2026-09-30 per its documentation), but describes itself as a "prototyping library" without production support, requires Java 21+, and also has no ECMA-402.
- *Legacy engines*: **OpenJDK Nashorn** (latest 15.7, 2025-08-21; still receiving occasional commits) implements ECMAScript 5.1 plus a short list of ES6 features; **Rhino** (1.9.3, 2026-12-11) defaults to its `VERSION_ES6` language level but, per its own compatibility table, still rejects `class` syntax and `async`/`await`.
- *Can real-world JavaScript be turned into Java source?* Only in the GaltaJS sense — Java source that is a thin, runtime-backed compilation artefact. No implementation found translates general JavaScript into idiomatic Java that a human would maintain, and no typed-subset JavaScript-to-Java compiler exists (the closest historical idea, DukeScript's 2016 "Transpile JavaScript to Java!" post, converts *TypeScript typings* into Java API wrappers, not JavaScript source).

**What a reader should take away.** If you need to *run* JavaScript on the JVM, choose between GraalJS (most complete pure-Java, ECMAScript 2026 claimed), Javet (real V8/Node.js via JNI), or the Monflabs Nashorn fork (pure Java, ECMAScript 2026 claimed, JDK 25+). If you need to *compile* JavaScript to a Java-callable artefact, the options are GaltaJS's Java-source transpiler, Rhino's `jsc` bytecode compiler, or Nashorn's bytecode compilation — all of which tie the output to their own runtime.

---

## 2. Landscape table

In-scope implementations (JavaScript input, JVM target). Rows are ordered by approach: transpilers/bytecode compilers first, then JVM engines, native bindings and browser embeddings.

| Name | Approach | Input (JS version / feature set) | Output | Licence | Status (latest release or commit; maintained?) | URL |
|---|---|---|---|---|---|---|
| GaltaJS (Monflabs) | Transpiler (JS → Java source) + AST interpreter | JavaScript per ECMAScript, tracked against test262; no ECMA-402; Temporal ISO-8601 only; optional non-standard extensions | Java source (one class per script/module; compiled by the JDK compiler in memory or by a Maven plugin) or direct interpretation | Apache-2.0 | 0.8.0 on 2026-10-02 (CHANGELOG); Maven metadata lastUpdated 2026-10-06; commits to 2026-12-01; active but self-described "prototyping library" | https://github.com/monflabs/Galta-Java |
| Rhino (`jsc` compiler) | Ahead-of-time compiler (JS → JVM `.class` bytecode), part of Rhino | Rhino's language level (`-version` up to `170` in `jsc` docs) | Java `.class` files, loadable and runnable on the JVM | MPL 2.0 | Ships in Rhino 1.9.3 (2026-12-11); active | https://rhino.github.io/tools/javascript_compiler/ |
| GraalJS (Oracle Labs) | Polyglot runtime (Truffle AST interpreter on GraalVM; Graal JIT; experimental bytecode interpreter in 25.7) | ECMAScript 2026 (claimed fully compatible); older editions selectable from ES5; ECMA-402 on by default; ES modules; Node.js runtime | Runs JS on the JVM; no Java source | UPL 1.0 for source/community builds; GFTC for Oracle GraalVM artifacts | GraalVM 25.6.5.1 / "GraalJS 25 Innovation 6 (25.6.5.1)" tag 2026-11-24; Maven metadata lastUpdated 2026-11-24; commits to 2026-12-19; very active | https://github.com/oracle/graaljs |
| Nashorn (OpenJDK, standalone) | JVM engine compiling JS to JVM bytecode (ASM, `invokedynamic`) | ECMAScript 5.1 plus selected ES6 features (template strings, `let`/`const`, iterators/`for..of`, `Map`/`Set`/`WeakMap`/`WeakSet`, symbols, binary/octal literals) | Runs JS on the JVM (bytecode generated and cached in memory) | GPL v2 with Classpath Exception | 15.7 (Maven metadata lastUpdated 2025-08-21; "Release 15.7" commit 2025-08-21); occasional commits (latest 2026-12-12); low activity | https://github.com/openjdk/nashorn |
| Nashorn Monflabs | JVM engine compiling JS to JVM bytecode (`invokedynamic`; fork of OpenJDK Nashorn 15.7) | ECMAScript 2026 (ECMA-262 17th ed.) plus Annex B; excludes proper tail calls and ECMA-402; no ES5 mode | Runs JS on the JVM (bytecode generated in memory using `java.lang.classfile`) | GPL v2 only with Classpath Exception | 2026.0.0 tag 2026-09-16; Maven metadata lastUpdated 2026-09-16; commits to 2026-10-02; new fork, active | https://github.com/monflabs/nashorn |
| Rhino (engine) | JVM engine (interpreter and compiled mode) + `jsc` | Default language level `VERSION_ES6` since 1.8.0; partial ES6/ES2016+ (no `class`, no `async`/`await`); see coverage below | Runs JS on the JVM; embedding API; optional JSR-223 `ScriptEngine` | MPL 2.0 | 1.9.3 released 2026-12-11 (GitHub releases API; Maven metadata lastUpdated 2026-12-11); commits to 2026-12-20; active, volunteer-run | https://github.com/mozilla/rhino |
| DynJS | JVM engine (bytecode compiler; dependencies include JiteScript, InvokeBinder, Rephract) | ECMAScript edition not documented in the sources fetched | Runs JS on the JVM | Apache-2.0 | Last Maven release 0.3.1 (2014-10-17); last commit 2016-06-07 (an earlier commit reads "this project is unmaintained atm"); dormant | https://github.com/dynjs/dynjs |
| RingoJS | Server-side JavaScript platform on Rhino (CommonJS modules, HTTP server) | Rhino 1.7.14 language level (pinned in `build.gradle`); ECMAScript edition not stated | Runs JS on the JVM | Apache-2.0 | Tag v4.1.0 dated 2026-11-05; commits to 2026-11-05; active | https://github.com/ringo/ringojs |
| Nodyn | Node.js-compatible framework on Nashorn | Node.js API subset | Runs Node-style JS on the JVM | Apache-2.0 | Last commit 2015-06-12; README: "no longer being actively maintained"; never had an initial release | https://github.com/nodyn/nodyn |
| Javet | Native binding (V8 and Node.js via JNI) | Full V8 15.9.128.65 / Node.js 26.14.0 | Runs JS on the JVM | Apache-2.0 | Release 6.0.5 on 2026-12-13 (GitHub releases API; Maven metadata lastUpdated 2026-12-13); commits to 2026-12-13; very active | https://github.com/caoccao/Javet |
| J2V8 | Native binding (V8 via JNI, statically linked) | V8; version bundled in 6.3.4 not verified | Runs JS on the JVM / Android | Eclipse Public License 1.0 | 6.3.4 published 2025-11-14 (Maven Central); previous release 6.2.1 was 2021-08-10; commits to 2025-11-14; sporadic | https://github.com/eclipsesource/J2V8 |
| quickjs-java (Stefan Richter-Huber) | Native binding (QuickJS via Rust `rquickjs` + JNI) | QuickJS language level (not itemised in the README) | Runs JS on the JVM | MIT | 2.1.0 (Maven metadata lastUpdated 2026-10-17) | https://github.com/StefanRichterHuber/quickjs-java |
| quickjs-wasm-java (Stefan Richter-Huber) | QuickJS compiled to WebAssembly, executed on Chicory (pure-Java WASM runtime) | QuickJS language level (not itemised) | Runs JS on the JVM, no JNI | MIT | 1.4.0 (Maven metadata lastUpdated 2026-12-01) | https://github.com/StefanRichterHuber/quickjs-wasm-java |
| quickjs4j (roastedroot) | QuickJS compiled to WebAssembly (Javy) then translated to pure Java bytecode (Endive) | QuickJS language level (not itemised) | Runs JS on the JVM, no JNI | Apache-2.0 | 0.2.0 (Maven metadata lastUpdated 2026-12-11) | https://github.com/roastedroot/quickjs4j |
| quickjs-kt (dokar3) | Kotlin Multiplatform binding to QuickJS via JNI | QuickJS language level (not itemised) | Runs JS on the JVM, Android and Kotlin/Native | Apache-2.0 | 1.1.4 (Maven metadata lastUpdated 2026-12-18) | https://github.com/dokar3/quickjs-kt |
| JavaScriptCore via Java-GI | Native binding (JavaScriptCore via GObject-Introspection + Foreign Function & Memory API) | JavaScriptCore's language level | Runs JS on the JVM | LGPL-2.1 (binding) | `io.github.jwharm.javagi:javascriptcore` 0.12.2 (Maven metadata lastUpdated 2025-05-07); Java-GI itself active (1.0.0-RC3, OpenJDK 25+) | https://github.com/jwharm/java-gi |
| JavaFX WebView (`WebEngine`) | Browser engine embedded in JavaFX (in-process) | The JavaFX WebView engine's language level (not itemised in the javadoc) | Runs page JavaScript; Java ↔ JS via `JSObject` | GPL v2 with Classpath Exception | JavaFX 27 current on openjfx.io; `openjdk/jfx` tags `28+21` dated 2026-12-17 | https://openjfx.io/javadoc/27/javafx.web/javafx/scene/web/WebEngine.html |
| JCEF | Chromium (CEF) browser embedding via native code | Chromium's V8 | Runs page JavaScript inside an embedded Chromium browser | BSD-style CEF licence text (no SPDX identifier shown) | `dev` branch commits to 2026-12-17; no GitHub releases listed | https://github.com/JetBrains/jcef |
| JxBrowser | Commercial Chromium browser embedding | Chromium 159.0.8154.108 | Runs page JavaScript; Java ↔ JS bridge | Commercial perpetual licence | Version 9.7.1 (product page fetched 2026-12-20) | https://www.teamdev.com/jxbrowser |
| Android `JavaScriptEngine` (androidx.javascriptengine) | Out-of-process JS sandbox provided by the device's WebView implementation | JavaScript plus feature-gated WebAssembly; non-interactive | Runs JS on Android; results returned as strings or promises | Apache-2.0 | Stable 1.1.1 (2026-09-23, per release notes); 1.2.0-alpha01 (2026-11-18); active | https://developer.android.com/jetpack/androidx/releases/javascriptengine |

Reverse direction and frequently-confused tools (these take *Java-family source* as input and produce JavaScript, or run Java in a browser; they are **not** JavaScript-to-Java converters):

| Name | Approach | Input | Output | Licence | Status | URL |
|---|---|---|---|---|---|---|
| J2CL | Reverse direction (Java → JS transpiler) | Java source | Closure-style JavaScript | Not checked here | Active (listed on GitHub) | https://github.com/google/j2cl |
| JSweet | Reverse direction (Java → TypeScript/JS transpiler) | Java source | TypeScript / JavaScript | Not checked here | Active | https://github.com/cincheo/jsweet |
| GWT | Reverse direction (Java → JS compiler) | Java source | JavaScript | Not checked here | Active | https://github.com/gwtproject/gwt |
| TeaVM | Reverse direction (JVM bytecode → JS / WebAssembly / C) | Java bytecode | JavaScript, WebAssembly, C | Not checked here | Active | https://github.com/konsoletyper/teavm |
| Bytecoder | Reverse direction (JVM bytecode → JS / OpenCL / WebAssembly) | JVM bytecode | JavaScript, OpenCL, WebAssembly | Not checked here | Active | https://github.com/mirkosertic/Bytecoder |
| Java2Script | Reverse direction (Java → JS transpiler, Eclipse-based) | Java source | JavaScript | Not checked here | Listed on GitHub | https://github.com/java2script/java2script |
| Kotlin/JS | Reverse direction (Kotlin → JS compiler) | Kotlin source | JavaScript | Not checked here | Official Kotlin target | https://kotlinlang.org/docs/js-overview.html |
| Scala.js | Reverse direction (Scala → JS compiler) | Scala source | JavaScript | Not checked here | Active | https://www.scala-js.org/ |
| CheerpJ | Reverse/related (Java → WebAssembly/JS in the browser) | JVM bytecode | WebAssembly + JavaScript | Commercial | Active | https://leaningtech.com/cheerpj/ |
| Doppio | Reverse/related (a JVM implemented in JavaScript) | JVM bytecode, in the browser | Runs Java in JS | Not checked here | Listed on GitHub | https://github.com/plasma-umass/doppio |

Two name collisions worth recording: the npm package `js-to-java` (node-modules/js-to-java, v2.8.0) is described as an "easy way to wrap js object to java object" for the `hessian.js` serialisation library — it does no translation at all (https://github.com/node-modules/js-to-java); and "js2java" is historically used for RPC/bridge helpers rather than compilers.

---

## 3. Per-implementation detail

The eight most important implementations (GraalJS, OpenJDK Nashorn, Nashorn Monflabs, Rhino, GaltaJS, Javet, J2V8, and the QuickJS binding family) are covered in depth; the remaining implementations follow as shorter entries.

### 3.1 GraalJS (Oracle Labs)

**What it is and who maintains it.** GraalJS is Oracle's open-source JavaScript engine, "a JavaScript engine implemented in Java on top of GraalVM" (project README), maintained in the `oracle/graaljs` repository as part of the GraalVM project. Its stated goals include full compatibility with the latest ECMAScript specification, Java interoperability, WebAssembly through the JavaScript WebAssembly API, performance, Node.js application support, simple migration from Nashorn or Rhino, and embeddability in systems such as Oracle RDBMS or MySQL.

**How it works.** GraalJS is a Truffle language: its source is organised under `com.oracle.truffle.js.*` packages with its own JavaScript parser in `com.oracle.js.parser` (repository tree fetched 2026-12-20). GraalVM's Truffle documentation describes Truffle language implementations as "interpreters for self-modifying Abstract Syntax Trees" whose performance "is obtained by automatically deriving high-performance code from interpreters" through partial evaluation with the Graal compiler. GraalJS's own changelog for the in-development 25.7 line adds: "Added a new bytecode interpreter, available behind the experimental option `--js.bci=true`. The AST interpreter remains the default." On the GraalVM JDK, the engine "provides the best performance with the Graal JIT compiler by default"; on a stock JDK, GraalJS still runs, but per the `RunOnJDK.md` document "JavaScript performance will be significantly worse" and the project states that running on a stock JVM "is not a supported feature". Standalone distributions come as a native launcher compiled ahead of time with GraalVM Native Image or as a JVM-based runtime, and a Node.js runtime ("based on a recent version of Node.js") runs GraalJS instead of V8.

**Coverage.** The README and the compatibility document state that GraalJS "implements the ECMAScript (ECMA-262) specification and is fully compatible with the ECMAScript 2026 specification"; features from newer editions are available behind options. Older editions "starting from ECMAScript 5 can be enabled with a configuration option" (`--js.ecmascript-version`). The changelog records ECMAScript 2025 mode enabled by default in version 25.0.0 and ECMAScript 2026 mode enabled by default in 25.1.3; Temporal was completed in 25.1.3 and is available in ECMAScript 2027 mode (`--js.ecmascript-version=2027`). The ECMA-402 Internationalization API is "enabled by default" and includes `Intl.Collator`, `DateTimeFormat`, `DisplayNames`, `ListFormat`, `Locale`, `NumberFormat`, `PluralRules`, `RelativeTimeFormat` and `Segmenter`. ES modules (static and dynamic) and top-level `await` are supported; CommonJS `require()` inside an embedded `Context` is described as experimental. The compatibility document also lists engine-compatibility extensions (for example conditional catch clauses under `js.syntax-extensions`, and Nashorn compatibility mode). *Assessment:* these are the project's documented claims; no independent test262 run was performed for this report.

**Semantics and interop.** Embedding is through the Polyglot `Context` API. Host access is "secure by default" and must be granted explicitly through `allowHostAccess`, `allowHostClassLookup`, `Context.Builder.hostClassFilter` and related options. JavaScript reaches Java through `Java.type`, `Java.extend` (class/interface adapters) and `Java.super`, package globals when class lookup is permitted, overload resolution that chooses "the narrowest available type that the actual argument can be converted to without loss" (a specific overload can be named as `javaObject['foo(int)'](1)`; there is "no way to explicitly select constructor overloads"), Java arrays via `Java.type("int[]")` or `java.lang.reflect.Array.newInstance`, and `JavaImporter` only in Nashorn compatibility mode. JavaScript objects crossing into Java are exposed as `com.oracle.truffle.api.interop.java.TruffleMap`, which implements `java.util.Map`; JavaScript strings "are internally represented as Java strings"; Java exceptions caught from JavaScript "are Java objects". Promises interoperate in both directions: a Java object is `await`-able if it implements `then(Value onResolve, Value onReject)`. Multithreading follows a "share-nothing" model: an arbitrary number of Contexts may exist but each "should be used by one thread at a time", concurrent access to JavaScript objects is not allowed, and concurrent access to Java objects is allowed.

**Build and usage.** As of version 23.1.0 GraalJS is published to Maven Central under the `org.graalvm.polyglot` group. The README's minimal Maven setup is:

```xml
<dependency>
    <groupId>org.graalvm.polyglot</groupId>
    <artifactId>polyglot</artifactId>
    <version>${graaljs.version}</version>
</dependency>
<dependency>
    <groupId>org.graalvm.polyglot</groupId>
    <artifactId>js</artifactId>
    <version>${graaljs.version}</version>
    <type>pom</type>
</dependency>
```

The README notes that `js` enables the build "on top of Oracle GraalVM" under the GraalVM Free Terms and Conditions, and that `js-community` selects the Community Edition build (UPL). The interoperability guide's minimal embedding snippet is:

```java
Context.newBuilder("js")
    .allowHostAccess(HostAccess.ALL)
    .allowHostClassLookup(className -> true)
    .build();
```

JSR-223 is supported through the `graal.js` `ScriptEngine` (the `js-scriptengine.jar` must be on the module path; engine names include `Graal.js`, `js`, `JavaScript` and `javascript`; the docs show `new ScriptEngineManager().getEngineByName("Graal.js")`). Standalone installs provide `js` and `node` executables. Officially supported binary distributions cover Linux (x64, AArch64), macOS (AArch64) and Windows (x64); the changelog for 25.1.3 records that macOS x86-64 support and builds were removed.

**Limitations and known issues.** Running on a stock JDK rather than GraalVM is unsupported and slower. Reaching peak performance takes longer than V8: the docs say peak performance "can match V8 on many benchmarks, but it will typically take longer to reach the peak (known as warmup)". Some npm modules with native binaries compiled for V8-based Node.js "may require to be recompiled from source with GraalJS". Constructor overloads cannot be selected explicitly. The security model requires explicit host-access grants.

**Status and licence.** The `graalvm.org` release-notes page lists GraalVM 25.6.5.1 as the most recent release; the `oracle/graaljs` tags feed dates the tag "GraalJS 25 Innovation 6 (25.6.5.1)" to 2026-11-24; Maven Central metadata for `org.graalvm.polyglot:js` and `js-community` shows latest 25.6.5.1 with `lastUpdated` 2026-11-24; the `master` branch had commits on 2026-12-19. The repository's `LICENSE` is the Universal Permissive License (UPL), Version 1.0; Oracle GraalVM artifacts (the `js` artifact, `-isolate` artifacts) are under the GraalVM Free Terms and Conditions (GFTC).

**Sources.** https://github.com/oracle/graaljs ; https://raw.githubusercontent.com/oracle/graaljs/master/README.md ; https://www.graalvm.org/javascript/docs/ ; https://raw.githubusercontent.com/oracle/graaljs/master/docs/user/JavaInteroperability.md ; https://raw.githubusercontent.com/oracle/graaljs/master/docs/user/Multithreading.md ; https://raw.githubusercontent.com/oracle/graaljs/master/docs/user/JavaScriptCompatibility.md ; https://raw.githubusercontent.com/oracle/graaljs/master/docs/user/RunOnJDK.md ; https://raw.githubusercontent.com/oracle/graaljs/master/CHANGELOG.md ; https://www.graalvm.org/latest/graalvm-as-a-platform/language-implementation-framework/ ; https://www.graalvm.org/release-notes/ ; https://github.com/oracle/graaljs/tags.atom ; Maven Central metadata (see Section 5).

### 3.2 OpenJDK Nashorn (standalone, `org.openjdk.nashorn`)

**What it is and who maintains it.** Nashorn is OpenJDK's JavaScript engine, an open-source implementation of the ECMAScript 5.1 specification with a subset of ES6 features, written in Java. JEP 174 introduced it into JDK 8; JEP 335 and JEP 372 recall that the "Nashorn JavaScript engine was first incorporated into JDK 8 via JEP 174 as a replacement for the Rhino scripting engine". JEP 335 deprecated the engine, APIs and `jjs` tool in JDK 11 "with the intent to remove them in a future release"; JEP 372 removed them in JDK 15. The `openjdk/nashorn` repository is the standalone continuation: "This project provides a standalone version of Nashorn suitable for use with Java 11 and later" and is governed by the OpenJDK project charter.

**How it works.** JEP 174 describes the pipeline: "Lexer -> parser -> code generation -> loading -> runtime". A recursive-descent parser builds an AST/IR; code generation is done in two steps: first the AST/IR is lowered toward the JVM instruction set, then "ASM emits the actual byte codes to form a script class", which is cached in memory and installed with `defineClass` through a custom class loader. "Nashorn uses invokedynamic to implement all of its invocations." The standalone repository depends on several ASM JARs and is a JPMS module.

**Coverage.** The README states Nashorn "is an open source implementation of the ECMAScript Edition 5.1 Language Specification" and "also implements many new features introduced in ECMAScript 6 including template strings; `let`, `const`, and block scope; iterators and `for..of` loops; `Map`, `Set`, `WeakMap`, and `WeakSet` data types; symbols; and binary and octal literals." JEP 174's non-goals originally said Nashorn would support only Edition 5.1 and no Edition 6 features; the released engine is therefore best described as ES5.1 plus the listed ES6 features. Features such as `class` syntax, arrow functions, `async`/`await`, generators, modules, `BigInt`, `Intl`, `Proxy`, typed arrays and optional chaining are *not* in the README's supported list (this is an inference from the absence of any claim, not a tested result). The build supports `test262-parallel` for "the official ECMA-262 test suite for ECMAScript 5.1".

**Semantics and interop.** The Java 14 Nashorn guide (which the README says to read with `org.openjdk.nashorn` substituted for `jdk.nashorn`) documents: `Java.type("java.lang.System")` returning a `JavaClass`; `Packages` and package globals; `new` on Java classes with overload resolution by argument type and explicit overload selection by signature (`out["println(double)"](10)`); JavaBeans properties exposed as JavaScript properties (`date.year` maps to `getYear`/`setYear`); Java arrays via `Java.type("int[]")` and `Java.to(jsArr, Java.type("java.lang.String[]"))`; `Java.extend(Type, {...})` to subclass a class or implement an interface, with functions passed directly where a functional interface (SAM) is wanted; and `ClassFilter` (`jdk.nashorn.api.scripting.ClassFilter`, created via `NashornScriptEngineFactory.getScriptEngine(ClassFilter)`) to restrict which classes scripts may reach. The guide notes that a `ClassFilter` "is not a replacement for a security manager". Java strings are represented as `java.lang.String`; numbers become `java.lang.Integer`, `Long` or `Double` depending on the value and computation, and `Number(x)` forces a `Double`.

**Build and usage.** Coordinates: `org.openjdk.nashorn:nashorn-core:15.7` (the only artifact under `org/openjdk/nashorn` on Maven Central). The project is built with Ant (`cd make/nashorn && ant jar`). The invocation example from the Oracle Java 14 guide is:

```java
import javax.script.*;

public class EvalScript {
    public static void main(String[] args) throws Exception {
        ScriptEngineManager factory = new ScriptEngineManager();
        ScriptEngine engine = factory.getEngineByName("nashorn");
        try {
            engine.eval("print('Hello, World!');");
        } catch (final ScriptException se) { se.printStackTrace(); }
    }
}
```

The JDK 14 guide also documents the `jjs` shell and `jrunscript`; the standalone repository contains a shell module at `src/org.openjdk.nashorn.shell`.

**Limitations and known issues.** The language is frozen at ES5.1 plus a small ES6 subset. The standalone README says "Making Nashorn standalone is still a work in progress. There is no standalone user's guides for it yet." It requires Java 11+ (primarily intended for Java 15+, and usable with 11–14, which also contain the built-in Nashorn) and a correct JPMS module path including ASM. Activity is low: the latest release is 15.7 (2025-08-21), and the few commits in 2026 are maintenance (for example "Update ASM to 9.11.1" and "Remove remaining Security Manager checks from jjs", both 2026-12-12).

**Status and licence.** Latest release 15.7 (Maven Central metadata `lastUpdated` 20250821; repository commit "Release 15.7" dated 2025-08-21). The repository is not archived; commits exist up to 2026-12-12. Licence: GPL v2 with the Classpath Exception (README; GitHub sidebar "GPL-2.0 license").

**Sources.** https://github.com/openjdk/nashorn ; https://raw.githubusercontent.com/openjdk/nashorn/main/README.md ; https://openjdk.org/jeps/174 ; https://openjdk.org/jeps/335 ; https://openjdk.org/jeps/372 ; https://docs.oracle.com/en/java/javase/14/nashorn/introduction.html ; https://docs.oracle.com/en/java/javase/14/nashorn/nashorn-java-api.html ; https://github.com/openjdk/nashorn/commits/main.atom ; Maven Central metadata for `org.openjdk.nashorn:nashorn-core`.

### 3.3 Nashorn Monflabs (`org.monflabs.nashorn`)

**What it is and who maintains it.** A Monflabs fork of OpenJDK Nashorn, descended from upstream version 15.7. The README states plainly: "This is a fork. It descends from OpenJDK Nashorn ... and is not affiliated with or endorsed by Oracle or the OpenJDK project." The engine reports itself as `OpenJDK-Monflabs` and publishes under its own coordinates so that it "can coexist with an upstream `org.openjdk.nashorn` jar" on both the class path and the module path. The `monflabs` GitHub organisation also hosts forks/mirrors named `rhino` and `JavascriptPerformance`, plus Galta (Section 3.5).

**How it works.** According to the README: "Nashorn compiles JavaScript to JVM bytecode and links call sites with `invokedynamic`"; there is "no interpreter tier"; optimistic typing is on by default. The fork "has no dependencies at all — it generates bytecode with the JDK's own `java.lang.classfile` API" (the JDK 25 class-file API), replacing upstream's ASM dependency. It is a JPMS module named `org.monflabs.nashorn`, compiled with `--release 25`, and "Requires JDK 25 or newer, at build and at run time." Building requires Maven and the `nasgen` build-time bytecode post-processor. The README states that generators, `async` functions and async generators "suspend on virtual threads rather than a compiler-built state machine".

**Coverage.** The README claims: "The whole language — ECMAScript 2026 (ECMA-262, 17th edition) and its Annex B, measured against `tc39/test262`. Two documented exclusions: proper tail calls and ECMA-402." ES2027 items (Temporal, explicit resource management, `Atomics.pause`, import defer) are out of scope. The README's edition table lists, among others, `let`/`const`, arrow functions, classes, generators, destructuring, rest/spread, `for…of`, template literals, symbols, `Map`/`Set`, `Proxy`, `Reflect`, `Promise`, typed arrays, modules (ES2015); `async` functions, `SharedArrayBuffer`, `Atomics` (ES2017); async iteration, `Promise.prototype.finally`, RegExp named groups, lookbehind and `\p{…}` escapes (ES2018); optional chaining, `??`, dynamic `import()`, `import.meta`, `globalThis`, `BigInt` (ES2020); class fields, static blocks, private members (`#x`), top-level `await` (ES2022); iterator helpers, `Set` methods, `Float16Array`, import attributes (ES2025); and ES2026 additions such as `Error.isError`, `Math.sumPrecise`, the upsert methods, `Iterator.concat`, `Uint8Array` base64/hex, `JSON.rawJSON` and `Array.fromAsync`. Conformance is the fork's own claim: "Of the ~78,600 selected executions, none fail with the engine's defaults, and 8 fail without optimistic types — all of them the carried-over Annex B indirect-eval cases." *Assessment:* this is a project claim from a fork first published in September 2026; it was not independently reproduced here.

**Semantics and interop.** Embedding is through `javax.script` (`Compilable`, `Invocable`), a typed builder, `ScriptObjectMirror` and `JSObject`, with "one realm per `Bindings` so threads and tenants stay apart". A bare engine is "exactly ECMAScript"; host features are opt-in libraries: `NashornLibrary` (`print`, `load`, `JSAdapter`), `JavaLibrary` (`Java`, `Packages` and package roots), `HostLibrary`/`FetchLibrary` (timers, `fetch`). The Java interop list includes `Java.type`, `Java.extend`/`Java.super`, `JavaImporter`, bean properties, overload resolution, functions passed as SAM interfaces, and bidirectional array/collection conversion. An optional per-realm event loop is "off by default, so a synchronous embedder pays nothing"; with it on, `eval` returns when the script is idle. `ClassFilter` still exists; omitting the `java` library removes the Java bridge. Scripting mode and `jjs` are removed in 2026.0.0, as is `--no-java`.

**Build and usage.** Maven coordinates: `org.monflabs.nashorn:nashorn-core:2026.0.0`; also published: `nashorn-debugger` and `nashorn-node`. The README's "Hello, world":

```java
ScriptEngine engine = new NashornScriptEngineBuilder()
        .library(new NashornLibrary())   // print, load and Nashorn's other globals
        .build();
engine.eval("""
    const greet = name => `Hello, ${name}!`;
    print(greet('world'));
    """);
```

A plain `ScriptEngineManager` lookup works only under the name `nashorn-monflabs`, never plain `nashorn`. There is a command-line shell in the same artifact and a Chrome DevTools Protocol debugger (`--inspect`).

**Limitations and known issues.** No ECMA-402 (`Intl`); no proper tail calls; no ES5 mode ("ECMAScript 2026 is the only language mode"); ES2027 features out of scope; Node module resolver (`fs`, `buffer`, `os`, `path`) described as experimental; JDK 25+ only; the event loop is off by default; `jjs` and scripting mode removed; it is a new single-vendor fork whose version scheme makes the major number the ECMAScript edition year (`2026.0.0`).

**Status and licence.** Tag `2026.0.0` dated 2026-09-16; Maven Central `org.monflabs.nashorn:nashorn-core` latest/release 2026.0.0 with `lastUpdated` 2026-09-16 (the only version listed in `maven-metadata.xml`); repository commits to 2026-10-02. Licence: GNU General Public License, version 2 only, with the Classpath Exception ("the same terms as the JDK").

**Sources.** https://github.com/monflabs/nashorn ; https://raw.githubusercontent.com/monflabs/nashorn/main/README.md ; https://github.com/monflabs/nashorn/commits.atom ; https://github.com/monflabs/nashorn/tags.atom ; Maven Central metadata for `org.monflabs.nashorn:nashorn-core`.

### 3.4 Rhino (Mozilla)

**What it is and who maintains it.** "Rhino is an implementation of JavaScript in Java" (README). It is maintained in the `mozilla/rhino` repository by volunteers ("only maintained by volunteers" per the repository page) and is licensed under MPL 2.0. Rhino predates Nashorn and was the JavaScript engine embedded in Java 6 as the default Java scripting engine (as stated on ringojs.org, which builds on Rhino); JEP 174 describes Nashorn as entering JDK 8 "as a replacement for the Rhino scripting engine". Modern Rhino is split into Java modules: `rhino` (the engine), `rhino-tools` (shell, debugger, and the `Global` object), `rhino-xml` (E4X), `rhino-engine` (the `javax.script` `ScriptEngine` adapter), `rhino-all` (all-in-one JAR) and `rhino-kotlin`. Rhino requires Java 17+ to run and 21+ to build (Java 25 recommended).

**How it works.** Rhino is an interpreter written in Java with a compiled mode: the 1.9.0 release notes speak of "both interpreted and compiled mode", and Rhino exposes parsing/compiling events. For ahead-of-time compilation, Rhino ships **`jsc`**, which "translates JavaScript source into Java class files" that "can later be loaded and run, providing a convenient method for transferring JavaScript, and for avoiding translation cost" (Rhino documentation). The entry point is `org.mozilla.javascript.tools.jsc.Main`, built on `org.mozilla.javascript.optimizer.ClassCompiler` (source file `rhino-tools/src/main/java/org/mozilla/javascript/tools/jsc/Main.java` in the repository). This is the oldest JavaScript-to-JVM-bytecode compiler in the ecosystem and the only "transpiler" in this list that emits standalone `.class` files outside the engine that produced them.

**Coverage.** Rhino's README links a compatibility table (based on kangax's compat-table) covering "ES6, and ES2016+". The README does not claim a specific ECMAScript edition; since Rhino 1.8.0 (2025-01-02) the default language level is `VERSION_ES6` ("modern JavaScript features supported by Rhino will work by default"). The compatibility table (columns up to Rhino 1.9.0, as fetched 2026-12-20) reports completion figures of 62%/62% for 1.8.0 and **71%/71% for 1.9.0**, and shows:

- **Not supported**: `class` declarations, expressions, methods, accessors, `extends` and `super` in class bodies — every class test fails with "identifier is a reserved word: class"; `async` functions, `await`, async generators, `for await…of`; `new.target`; spread in function calls (spread in array literals works only from 1.9.0); destructuring rest and computed properties; iterator closing on `for…of` break/throw; `Symbol.hasInstance`, `Symbol.unscopables`.
- **Supported or mostly supported in 1.9.0**: arrow functions (basic forms, lexical `this`); `let`/`const` (basic, block-scoped; strict-mode const reassignment fixed in 1.9.0; some TDZ and per-iteration closure tests still fail); template literals including tagged templates (1.8.0+); default and rest parameters; array/object destructuring (partial); `for…of`; generators (basic, `yield*`, `%GeneratorPrototype%.throw`/`.return`, but not `sending` values); `Symbol` basics; `Map`/`Set`/`WeakMap`/`WeakSet`; `Proxy` (many handlers work; some invariants, `set`, `construct`, `JSON.stringify` cases fail); `Reflect` (most methods); typed arrays; RegExp named capture groups, lookbehind assertions and basic Unicode property escapes; `y` and `u` flags.
- **From the 1.9.0 release notes and earlier releases**: destructuring/spread improvements and the Symbol API (1.9.0); `Promise`, `BigInt` ("#837 BigInt support"), template literals and `globalThis` (1.7.14); `Reflect` and `Proxy` plus `super` (1.8.0, per the 1.8.0 release notes); generators becoming supported in 1.8.0 (per the compatibility table); and early ES2024/2025 proposals such as `Promise.withResolvers`, `Promise.try`, `ArrayBuffer` transfer methods and new `Set` methods (1.9.0).
- **Not covered by the compatibility table (and not verified here)**: ES modules (`import`/`export`), optional chaining, nullish coalescing, private class fields, and `Intl`. The table contains no rows for these; no evidence of support was found in the fetched sources.

*Assessment:* coverage figures are the project's own compatibility table; treat the table as indicative (it is structured around ES2015/ES2016-era tests) rather than as a test262 score.

**Semantics and interop.** Rhino's Java interop is its LiveConnect support: "No additional code in the embedding needed!" — scripts can access Java classes directly (`java.lang.System.out.println(3)`), and a JavaScript object can implement a Java interface, for example `obj = { run: function() { print("hi"); } }; r = new java.lang.Runnable(obj); t = new java.lang.Thread(r); t.start()`. Embedders can expose Java objects with `Context.javaToJS(System.out, scope)` and `ScriptableObject.putProperty(scope, "out", wrappedOut)`, read JavaScript variables with `scope.get("x", scope)`, invoke JavaScript functions through `Function.call`, and expose custom host objects with annotations (`@JSConstructor`, `@JSGetter`, `@JSFunction`) registered via `ScriptableObject.defineClass(scope, Counter.class)`. The 1.9.0 release notes mention "continued focus on thread safety improvements and enhanced Java interoperability, including better generics support"; the fetched sources do not describe Rhino's threading model in detail. Security notes: 1.9.2 (2026-10-27) made Java serialization opt-in; 1.9.3 (2026-12-11) "hardens restrictions on accessing arbitrary JVM classes from JavaScript"; the README warns that `rhino-tools`'s `Global` object can print to stdout, open files and launch processes, so it should be included only when needed.

**Build and usage.** Maven Central coordinates: `org.mozilla:rhino:1.9.3`, with matching 1.9.3 releases of `rhino-engine`, `rhino-tools`, `rhino-all` and `rhino-kotlin`. Embedding, from the official embedding tutorial:

```java
Context cx = Context.enter();
try {
    Scriptable scope = cx.initStandardObjects();
    Object result = cx.evaluateString(scope, s, "<cmd>", 1, null);
    System.out.println(cx.toString(result));
} finally {
    Context.exit();
}
```

Ahead-of-time compilation with `jsc`, from the Rhino documentation:

```text
java org.mozilla.javascript.tools.jsc.Main [options] file1.js [file2.js...]
```

The documented example compiles a script containing `java.lang.System.out.println("hi, mom!");` with `java org.mozilla.javascript.tools.jsc.Main test.js`, producing `test.class`, and `java test` prints `hi, mom!`. Options include `-extends java-class-name` (generated class subclasses the named Java class; global JS functions become methods), `-implements java-intf-name`, `-main-method-class`, `-nosource`, `-o outputFile`, `-d outputDirectory`, `-opt optLevel` (`-1` to `9`), `-package`, and `-version` (`100` through `170`).

**Limitations and known issues.** The biggest language gaps are `class` syntax and `async`/`await` (both still unsupported per the 1.9.0 table). `jsc` output has its own constraints: "the top-level functions available to the shell (such as `print`) are not available to compiled scripts" when run outside the shell; `-nosource` output "cannot be decompiled"; debug information cannot be combined with optimisation above level zero. Embedding on Java 16+ may require `--add-opens` for reflective access (README gives the example `--add-opens java.desktop/javax.swing.table=ALL-UNNAMED`). The README text still says "The current release is Rhino 1.9.1" even though the Releases feed and Maven Central list 1.9.3 — a documentation lag, not a release gap.

**Status and licence.** Latest release: **Rhino 1.9.3**, published 2026-12-11 per the GitHub releases API (release notes: "Hardens restrictions on accessing arbitrary JVM classes from JavaScript … plus a few small fixes"); the previous releases are 1.9.2 (2026-10-27), 1.9.1 (2026-02-15), 1.9.0 (2025-12-22) and 1.8.1 (2025-12-03). Maven Central metadata for `org.mozilla:rhino` lists 1.9.3 as latest with `lastUpdated` 20261211. The `master` branch had commits on 2026-12-20. Licence: MPL 2.0.

**Sources.** https://github.com/mozilla/rhino ; https://raw.githubusercontent.com/mozilla/rhino/master/README.md ; https://github.com/mozilla/rhino/releases (GitHub releases API) ; https://github.com/mozilla/rhino/releases/tag/Rhino1_9_3_Release ; https://raw.githubusercontent.com/mozilla/rhino/master/RELEASE-NOTES.md ; https://mozilla.github.io/rhino/compat/engines.html ; https://rhino.github.io/tools/javascript_compiler/ ; https://rhino.github.io/tutorials/embedding_tutorial/ ; https://raw.githubusercontent.com/mozilla/rhino/master/rhino-tools/src/main/java/org/mozilla/javascript/tools/jsc/Main.java ; https://github.com/mozilla/rhino/commits/master.atom ; https://mozilla.github.io/rhino/ ; Maven Central metadata for `org.mozilla:rhino` and sibling artifacts.

### 3.5 GaltaJS (Monflabs) — JavaScript transpiled to Java source

**What it is and who maintains it.** GaltaJS is part of "Galta", a set of Java libraries published by the `monflabs` GitHub organisation, whose README calls Galta "a set of Java libraries, mostly focused on a JSON library, GaltaJSON, and a JavaScript-inspired scripting engine for the JVM, GaltaJS". The GaltaJS documentation is more direct: "GaltaJS is an implementation of JavaScript in Java. It follows the ECMAScript specification as closely as it can (its compliance is measured continuously against the TC39 test262 suite ...)". Galta is licensed under Apache-2.0 and requires Java 21 or later. The project describes itself as "a prototyping library, provided as is, without any production support: no support commitment, no service level, no guarantee of fixes or of compatibility between versions."

**How it works.** GaltaJS has **two execution strategies sharing one runtime**: it either interprets the AST, or **transpiles the AST to Java source** which a standard Java compiler compiles and the JVM loads as classes. Its architecture document describes the pipeline: "Source text becomes an `ASTProgram` in three steps: the JavaCC parser builds the tree, `ASTProgram.__init()` performs the early-error and scoping pass, and the optimizer annotates or rewrites nodes. The same `ASTProgram` then drives all four back-ends (interpreter, optimizer, transpiler, decompiler)". The grammar is `src/main/javacc/org/monflabs/galtajs/parser/JSParser.jj` ("about 5,500 lines"). The three user-visible modes are:

1. **Interpreted** — the default: "`createScript()` parses the text into an AST (`ASTProgram`), and executing the unit evaluates the nodes directly. There is no intermediate representation."
2. **Interpreted, optimized** — `ScriptOptimizer.defaultOptimizer()` applies "constant folding with unreachable-code removal, and a scope-resolution pass that annotates identifiers with their frame distance and slot".
3. **Transpiled** — `transpiler/JSTranspiler` "converts the AST into Java source: one Java class per script or module, extending `JSTranspiledUnit`, with every JavaScript function becoming a local class", compiled with the JDK's `javax.tools` compiler (through the `javacompiler` module) and executed against a `TranspiledGlobalRuntimeContext`.

The generated Java is a runtime-backed artefact rather than idiomatic Java. A transpiled script looks like `public class Fib extends JSTranspiledUnit` with a `_runValue(JSTranspiledRuntimeContext)` method; each JavaScript function becomes a Java **local class** extending `BuiltinFunctionTranspiler`; JavaScript scopes are `final Object[] p_N` arrays, and "closures work because a Java local class captures the effectively-final `p_N` locals of its enclosing methods"; statements are emitted as static calls such as `memberGet`, `assign`, `invokeFunction`, `createObject().litProp(...)`, `asNumber`, wrapped with `// line: N, col C` source comments. Because Java limits methods and constant pools to 64K and "the JIT never compiles a method larger than 8000 bytes of bytecode", the transpiler splits large programs into regions, chunks and dispatcher chains. The documentation's own rationale: "Generating Java source is simpler than generating bytecode, and the output is readable. The generated code can be stepped through with a Java debugger and profiled with Java tools. The Java compiler applies its own optimizations." The cost is that "a Java compiler … is needed at transpile time, and the output must be valid Java". The Maven plugin `js-transpiler-maven` transpiles `.js` files to Java sources at build time, and the project itself ships JavaScript libraries precompiled this way — `js-precompiled-beautify-js`, `-css`, `-html` and `js-precompiled-typescript` ("the TypeScript compiler, transpiled to Java at build time").

**Coverage.** The "Known ECMAScript Compliance Gaps" document is the single record of deviations and states the test262 status: "Re-verified 2026-09-30 with the strict negative-test harness (expected error type and phase), an empty `FILTER` and no feature skipped", with "0 failing files" in each of three modes — interpreted (`Test262AllTest`), interpreted + optimizer (`All262nterpretedOptimizedTests`) and transpiled (`All262TranspilerTests`) — and "Every `features:` tag of the pinned checkout is supported". Out of scope by path: `intl402/` ("GaltaJS has no ECMA-402") and `staging/`. Without ECMA-402, "`Temporal` supports the ISO 8601 calendar only and its `toLocaleString()` methods return the ISO string". Documented current gaps include the Stage 3 decorators proposal: syntax is accepted and interpreted mode calls decorators, but "transpiled code does not call decorators at all", and some decorator context/return-value semantics are incomplete. Another documented deviation: `import`/`export` are accepted at the top level of scripts by default (`supportImportExportInScripts()`), unlike the specification. *Assessment:* "0 failing files" is the project's own harness and claim; it was not independently reproduced here. The project is unusually explicit that its transpiled and interpreted modes share semantics ("All three share the runtime … so a script behaves the same in every mode").

GaltaJS also offers optional non-standard extensions, enabled together in `GaltaJSEnvironment.create()` and absent in `JavaScriptEnvironment.create()` ("plain ECMAScript with the standard library"): `BigDecimal` decimal literals (`1.5m`), integer promotion to `Long`/`BigInt`, sequence expressions (`prices.*.price[]`), JSON Path operators, TypeScript-style type hints and a few syntax additions. The engine supports `async`/`await`, generators, async generators, top-level `await`, timers, ES modules (static and dynamic imports, import attributes, `import defer`, CommonJS `require`, pluggable resolvers) and a Chrome DevTools Protocol debugger.

**Semantics and interop.** GaltaJS "represents JavaScript values with ordinary Java objects" (values document). Its value model is: `number` → `Integer`, `Long`, `Double` (or `Float` with the `f` suffix); whole values are narrowed to `Integer`, with overflow giving `Double` (or `Long` with `supportLongPromotion`); `bigint` → `java.math.BigInteger`; `string` → `String`; `boolean` → `Boolean`; `symbol` → an internal `Symbol` class; `null` → `null`; `undefined` → the singleton sentinel `RuntimeUtil.UNDEFINED`; object → `JSObject` (which also implements GaltaJSON's `JsonObject`); array → `JSArray` (also a `java.util.List`); function → a `Callable` implementation; `Date` → `java.util.Date`; `Map`/`Set` → `BuiltinMap`/`BuiltinSet`; `Promise` → `BuiltinPromise`; Java objects pass through "themselves" via accessors. Because "a JavaScript object *is* a `JsonObject`", JSON data "flows between Java and JavaScript without conversion". `Java.type()` and bean-style properties, overloads, arrays and functional interfaces are supported for Java interop. Asynchrony: `evaluateExpression(String)` runs synchronously with no event loop (creating a promise reaction, generator or `await` throws); `evaluateScript(String)` "runs the code with a full event loop (`JSAsyncExecutor`)" and returns when pending tasks have run. The documentation states that generators and async functions run on virtual threads (hence Java 21+).

**Build and usage.** Maven coordinates: `org.monflabs.galta:js:0.8.0` (its dependencies `json`, `javacompiler`, `utilities` are transitive), or import `org.monflabs.galta:galta-bom:0.8.0` as a BOM. From "Getting Started":

```java
JSEnvironment env = JavaScriptEnvironment.create();
Object o = env.evaluateExpression("1+Math.abs(-2)");
// The result is a plain java.lang.Integer - no wrapper type
assertEquals(3, o);
```

Transpiling a program to Java source, from the execution-modes document:

```java
JSEnvironment env = JavaScriptEnvironment.create();
JSInterpretedUnit unit = env.createScript(FIB, "fib.js");
JSTranspiler transpiler = new JSTranspiler(env, JSTranspilerOptions.newBuilder().build());
JSTranspiler.Result result = transpiler.compileResult("Fib", "Object", unit.getProgram(), null);
String java = result.getJavaCode();
```

The generated class can then be compiled in memory with the `javacompiler` module (`JavaCompilerFactory`), loaded with `FactoryClassLoader`, and executed against a `TranspiledGlobalRuntimeContext`. Note that `executeWithContext()` on a transpiled program "does not return the completion value of the last statement; read results through globals or exports".

**Limitations and known issues.** No ECMA-402/`Intl`; `Temporal` limited to the ISO 8601 calendar; decorators partially implemented and not invoked in transpiled code; top-level `import`/`export` in scripts accepted by default; a class declaration inside a function disables the interpreter's scope-resolution fast path (performance only); transpiling needs a JDK compiler and code splitting for large programs; generated Java is runtime-coupled and not idiomatic; the JSON library is a required dependency; "prototyping library" with no compatibility guarantees. The docs also note that transpiled chunks exceeding the parent POM's fork timeout need smaller runs — an artefact of the test harness, not the engine.

**Status and licence.** Version 0.8.0 was released 2026-10-02 per `CHANGELOG.md` ("## 0.8.0 (2026-10-02)"); Maven Central metadata for `org.monflabs.galta:js` shows latest 0.8.0 with `lastUpdated` 2026-10-06; repository commits continue to 2026-12-01 (with an "Unreleased" section in the changelog). Licence: Apache-2.0 (repository LICENSE and POM metadata), with bundled third-party code under its own licences listed in NOTICE.

**Sources.** https://github.com/monflabs/Galta-Java ; https://raw.githubusercontent.com/monflabs/Galta-Java/master/README.md ; https://raw.githubusercontent.com/monflabs/Galta-Java/master/docs/GaltaJS/README.md ; https://raw.githubusercontent.com/monflabs/Galta-Java/master/docs/GaltaJS/KnownGaps.md ; https://raw.githubusercontent.com/monflabs/Galta-Java/master/docs/GaltaJS/UserGuide/ExecutionModes.md ; https://raw.githubusercontent.com/monflabs/Galta-Java/master/docs/GaltaJS/UserGuide/Values.md ; https://raw.githubusercontent.com/monflabs/Galta-Java/master/docs/GaltaJS/UserGuide/GettingStarted.md ; https://raw.githubusercontent.com/monflabs/Galta-Java/master/docs/GaltaJS/Architecture/Pipeline.md ; https://raw.githubusercontent.com/monflabs/Galta-Java/master/docs/GaltaJS/Architecture/Transpiler.md ; https://raw.githubusercontent.com/monflabs/Galta-Java/master/CHANGELOG.md ; https://github.com/monflabs/Galta-Java/commits.atom ; Maven Central metadata for `org.monflabs.galta:js`.

### 3.6 Javet (caoccao)

**What it is and who maintains it.** Javet ("Java + V8 (JAVa + V + EighT)") is "an awesome way of embedding Node.js and V8 in Java" (README). It is maintained by Sam Cao (`caoccao`) and licensed under Apache-2.0.

**How it works.** Javet binds native V8 and Node.js into the JVM. Its repository contains a `cpp` native source tree, and Maven artifacts ship per-platform native binaries (`javet-node-<os>-<arch>` and `javet-v8-<os>-<arch>`, each with i18n and non-i18n variants); the installation documentation refers to native binaries and JNI/reflection configuration for native image. The README lists the bundled versions as "Node.js `v26.14.0` + V8 `v15.9.128.65`". Features listed in the README: dynamic switching between Node.js and V8 modes; a V8-mode polyfill via Javenode; V8 API exposure in the JVM; JavaScript and Java interop; native `BigInt` and `Date`; an engine pool; Spring integration; Chrome DevTools debugging; AST analysis and JS/TS/JSX/TSX transformation via `swc4j`; `JavetBuddy` and `JavetShell` companion projects. Native image is supported ("Javet supports GraalVM native image well. There is no additional work at all", per the FAQ).

**Coverage.** Because Javet executes the real V8 / Node.js, its language coverage is V8 15.9's (ES modules, async/await, classes, private fields, `BigInt`, `Intl` in the i18n variants, and so on) and Node.js 26's API surface in Node.js mode — coverage is inherited from the engine rather than reimplemented. (The README does not itemise ECMAScript features; the statement above is an inference from "runs V8 15.9.128.65 / Node.js 26.14.0".)

**Semantics and interop.** Java interop is enabled by replacing the default converter with `JavetProxyConverter` (`v8Runtime.setConverter(new JavetProxyConverter())`). The documentation example injects a class into the global object:

```java
v8Runtime.getGlobalObject().set("System", System.class);
v8Runtime.getExecutor("System.out.println('Hello from Java');").executeVoid();
```

Java enums, patterns, objects and callbacks can be injected; the README lists "V8 API exposure in JVM" and native `BigInt` and `Date`. Threading is explicit in the "Best Practices" document: "V8 is single-threaded by design and each `V8Runtime` can only be accessed by one thread at a time"; "Do not pass Javet engine to other threads"; "Kotlin Coroutines and Java 21 Virtual Threads are incompatible with V8's threading model. They will crash without additional synchronization." The engine pool is the recommended way to use V8 from many threads, and an explicit `V8Locker` (non-reentrant) reduces per-call locking overhead. Garbage collection across the boundary is manual: Javet objects should be used with try-with-resources or closed explicitly; `setWeak()` gives up `close()`; dangling V8 objects are recycled when the engine, pool or context is closed/reset; `lowMemoryNotification()` hints V8 to run GC; `resetContext()` and `resetIsolate()` remove GC callbacks.

**Build and usage.** Maven: core `com.caoccao.javet:javet:6.0.5` plus one platform artifact, for example `com.caoccao.javet:javet-node-windows-x86_64:6.0.5` or `com.caoccao.javet:javet-v8-linux-x86_64:6.0.5` (Gradle snippets are in the README). The README's "Hello Javet":

```java
// Node.js Mode
try (V8Runtime v8Runtime = V8Host.getNodeInstance().createV8Runtime()) {
    System.out.println(v8Runtime.getExecutor("'Hello Javet'").executeString());
}

// V8 Mode
try (V8Runtime v8Runtime = V8Host.getV8Instance().createV8Runtime()) {
    System.out.println(v8Runtime.getExecutor("'Hello Javet'").executeString());
}
```

Supported platform matrix (README): Android x86, x86_64, arm, arm64; Linux x86_64 and arm64; macOS x86_64 and arm64; Windows x86_64 (no Windows arm64).

**Limitations and known issues.** V8 is single-threaded per runtime and virtual threads/coroutines "will crash without additional synchronization"; native binaries exist per OS/architecture and the matrix is incomplete (no Windows arm64, no 32-bit desktop, no Linux arm); V8 object lifetimes must be managed manually (closing an object that is still referenced by V8 can crash the VM); the README and Maven artifacts fetched cover V8 and Node.js only — early web-search results that suggested QuickJS support inside Javet were not confirmed by the repository. The author notes he "can no longer renew a JetBrains open-source license".

**Status and licence.** Release 6.0.5 was published 2026-12-13 (GitHub releases API; Maven Central metadata `lastUpdated` 2026-12-13; repository commits to 2026-12-13). Recent releases: 6.0.4 (2026-11-22, "extensive crash, concurrency, proxy, and memory-handling fixes"), 6.0.3 (2026-11-02), 6.0.2 (2026-10-04), 6.0.1 (2026-09-20, "added microtask APIs"). Very actively maintained. Licence: Apache-2.0.

**Sources.** https://github.com/caoccao/Javet ; https://raw.githubusercontent.com/caoccao/Javet/main/README.rst ; https://raw.githubusercontent.com/caoccao/Javet/main/docs/reference/tips/best_practices.rst ; https://raw.githubusercontent.com/caoccao/Javet/main/docs/tutorial/basic/hello_javet.rst ; https://raw.githubusercontent.com/caoccao/Javet/main/docs/tutorial/advanced/java_and_javascript_interop.rst ; https://raw.githubusercontent.com/caoccao/Javet/main/docs/faq/background/history_with_j2v8.rst ; https://raw.githubusercontent.com/caoccao/Javet/main/docs/faq/development/can_native_image_be_supported.rst ; https://raw.githubusercontent.com/caoccao/Javet/main/docs/tutorial/basic/installation.rst ; GitHub releases API for `caoccao/Javet` ; Maven Central metadata for `com.caoccao.javet:javet`.

### 3.7 J2V8 (EclipseSource)

**What it is and who maintains it.** "J2V8 is a set of Java bindings for V8" from EclipseSource, licensed under the Eclipse Public License 1.0. The README says it "focuses on performance and tight integration with V8" and "takes a 'primitive first' approach, meaning that if a value can be accessed as a primitive, then it should be. This forces a more static type system between the JS and Java code, but it also improves the performance since intermediate Objects are not created." It "was developed as a high performance engine for our multi-platform mobile toolkit tabris.js and it is a great choice for executing JavaScript on Android devices." Listed users include tabris.js, tern.java, PlantUML, jooby and Alicorn.

**How it works.** "Building J2V8 requires building both the native parts and the Java library (.jar/.aar file) … we first build V8 as a monolithic library and then statically link J2V8 to that." The repository contains a `jni` directory, CMake configuration, and a Python-based cross-compiling build system. The getting-started tutorial (written for J2V8 2.2.1, 2015) describes the value-transfer model: values are copied across the JNI bridge lazily when accessed; "32-bit integers, 64-bit doubles, and booleans can be returned directly as primitives"; JavaScript object handles must be released explicitly with `release()` (releasing "only removes the native handle; it does not free the JavaScript object, which is left to V8's garbage collector"), and V8 itself is owned by the `V8` runtime object.

**Coverage.** J2V8 executes real V8, so language coverage equals whichever V8 release is linked into the build. The README does not state the V8 version bundled in 6.3.4, and this research did not verify it. Context from a competing project's documentation: Javet's "History with J2V8" page (written around the 2020 release of J2V8 6.2.0) says "The V8 in Windows v4.6.0 doesn't even fully support ES6" — a reminder that the old platform artifacts (Section "Status" below) are ancient. The project's own releases page lists no releases and no V8 version.

**Semantics and interop.** The tutorial and README describe a handle-based API: `V8 runtime = V8.createV8Runtime();` then typed executions such as `executeIntegerScript`, `executeVoidScript`, `executeBooleanScript` and `executeIntegerFunction`, with `V8Object`/`V8Array` handles exposing `getString`, `getKeys()`, `getType(String)` and fluent builders. Java callbacks can be registered from Java (the README links EclipseSource's "Registering Java Callbacks with J2V8" tutorial). Threading, per the EclipseSource getting-started tutorial: all access to one V8 runtime must come from the same thread; multiple runtimes may run on multiple threads, which the tutorial and a companion article use to implement WebWorkers. The runtime must be released when done and "J2V8 can optionally report memory leaks during shutdown".

**Build and usage.** Main Maven coordinate: `com.eclipsesource.j2v8:j2v8:6.3.4`. The tutorial's usage pattern, with the API of that era:

```java
V8 runtime = V8.createV8Runtime();
int result = runtime.executeIntegerScript("var hello = 'hello, '; var world = 'world!'; hello.concat(world).length;");
runtime.release();
```

Platform-specific artifacts also exist: `j2v8_android_arm64-v8a`, `j2v8_android_armv7l`, `j2v8_android_x86`, `j2v8_linux_x86_64`, `j2v8_macosx_x86_64`, `j2v8_win32_x86`, `j2v8_win32_x86_64`.

**Limitations and known issues.** The publication state is uneven, and this is the most important practical caveat. Maven Central metadata (fetched 2026-12-20) shows: the 6.3.4 artifact under `com.eclipsesource.j2v8:j2v8` is an `.aar` whose POM sets `os=android`, `ws=gtk`, `arch=arm64-v8a`; `j2v8_android_arm64-v8a` is at 6.3.0 (2025-11-13); but the desktop artifacts are stale — `j2v8_linux_x86_64` latest is **4.8.0 (2017-06-19)** and `j2v8_macosx_x86_64` / `j2v8_win32_x86_64` latest are **4.6.0 (2016-09-21)**. In other words, the November 2025 revival published 6.3.0–6.3.4 in two days (2025-11-13/14) after the previous release 6.2.1 (2021-08-10), but the desktop platform jars on Maven Central were not refreshed to 6.3.x. The Javet author's history page adds qualitative complaints about the old build system, leaking memory and a Node.js API that was dropped. The API's "primitive first" design also means JS objects are never first-class Java objects: callers work with native handles they must release.

**Status and licence.** Latest release 6.3.4, published 2025-11-14 (Maven Central directory listing; metadata `lastUpdated` 2025-11-14). Maven Central release dates: 6.2.1 on 2021-08-10, then 6.3.0, 6.3.1, 6.3.2, 6.3.3 and 6.3.4 on 2025-11-13/14. The `master` branch had commits on 2025-11-14 (for example "Modernize J2V8 publishing for Maven Central", "Add getJ2V8Version API and update J2V8 dependency"); the repository is not archived. Licence: Eclipse Public License 1.0. *Assessment:* sporadically maintained, with a single burst of activity in November 2025 after four years of silence.

**Sources.** https://github.com/eclipsesource/J2V8 ; https://raw.githubusercontent.com/eclipsesource/J2V8/master/README.md ; https://eclipsesource.com/blogs/tutorials/getting-started-with-j2v8/ ; https://github.com/eclipsesource/J2V8/commits/master.atom ; GitHub releases API for `eclipsesource/J2V8` (empty) ; Maven Central directory listings and metadata for `com.eclipsesource.j2v8:*` ; POM of `j2v8-6.3.4` ; https://raw.githubusercontent.com/caoccao/Javet/main/docs/faq/background/history_with_j2v8.rst.

### 3.8 QuickJS bindings for the JVM (four projects)

QuickJS is Fabrice Bellard's small C JavaScript engine. Four JVM bindings were found; all execute the real QuickJS engine and therefore inherit QuickJS's language level rather than reimplementing ECMAScript (none of the READMEs fetched itemises the supported ECMAScript edition or features; "QuickJS language level" below means exactly that, unverified in detail). They differ mainly in *how* the C engine reaches the JVM.

**quickjs-java (Stefan Richter-Huber).** A Java wrapper around QuickJS whose native library is "build with Rust which uses rquickjs to interface QuickJS and jni-rs for Java - Rust interop"; the README says "Classic Java JNI was preferred" over the Foreign Function and Memory API. Sandboxing is a design goal: "Scripts can only access the objects explicitly passed into the runtime and have no other access to the outside world", and "hard limits on time and memory consumption of the scripts can be easily set" (`runtime.withScriptRuntimeLimit(1, TimeUnit.SECONDS)`). API sketch: `QuickJSRuntime` and `QuickJSContext` are `AutoCloseable` and a `java.lang.ref.Cleaner` releases the runtime; `context.setGlobal("a", "hello")`, `context.eval("3 + 4")`, `context.invoke("f1", "World")`, and Java lambdas as globals (`context.setGlobal("f1", (String a) -> "Hello " + a)`). Maven: `io.github.stefanrichterhuber:quickjs-java:2.1.0` (metadata `lastUpdated` 2026-10-17). Licence MIT. Building needs Java 21 plus Rust (`cargo`, `cross`); prebuilt native targets are Linux x86_64/aarch64/armv7 and Windows x86_64. Documented limitations: "Both js `null` and `undefined` are mapped to Java `null`"; for JavaScript exceptions "full stacktrace, however, is lost"; TODOs include `BigInteger`/`BigDecimal`, stopping a long-running script, and JSR-223 support; no thread-safety model is stated.

**quickjs-wasm-java (Stefan Richter-Huber).** Same author, different mechanism: QuickJS is compiled to WebAssembly via Rust and `rquickjs`, then executed on **Chicory**, "a pure-Java WebAssembly runtime without native dependencies". Communication uses MessagePack serialization with live `QuickJSArray`/`QuickJSObject` wrappers ("Changes are reflected bi-directionally"), and Promises are wrapped with `CompletableFuture`. Maven: `io.github.stefanrichterhuber:quickjs-wasm-java:1.4.0` (metadata `lastUpdated` 2026-12-01). Licence MIT. Requirements: Java 21+, and `wasm32-wasip1` is "currently the only supported target for Chicory". Threading: "the runtime is not thread-safe" — interactions should stay on one thread. Limitations: async/await is "some preliminary high-level async / await support" driven by `context.poll()`; MessagePack overhead for complex types; "the original Java stack trace is lost" in Java callbacks; JSR-223 support "on a best effort basis" (`ScriptEngine` name `"QuickJS"`).

**quickjs4j (roastedroot).** Tagline: "JavaScript from Java in a safe sandbox." The pipeline is "compile QuickJS to WebAssembly", then the **Endive Compiler** translates the payload "to pure Java bytecode" and runs it "without using JNI"; the page credits Javy for the JS-to-Wasm toolchain and Endive as the JVM Wasm runtime, and says the result is "portable JVM bytecode and GraalVM `native-image` friendly" and buildable without a Rust toolchain. Maven: `io.roastedroot:quickjs4j:0.2.0` (metadata `lastUpdated` 2026-12-11); `quickjs4j-annotations`, `quickjs4j-processor`, `quickjs4j-jackson2`/`jackson3`, `quickjs4j-core`; JDK 17+. API: `Engine`/`Runner` (`try (var r = Runner.builder().build()) { r.compileAndExec("console.log(1)"); System.out.println(r.stdout()); }`), annotation-based bindings (`@HostFunction`, `@GuestFunction`, `@ScriptInterface`) and a JSR-223 engine. Sandboxing: by default JavaScript has no filesystem or network access; `HostRef`s pass Java object references without serialization and are retained until the `Engine` closes or `clearHostRefs()` is called. Limitations: `@ScriptInterface` "currently only basic use is supported"; JavaScript/TypeScript libraries must be ECMAScript modules; `quickjs4j-core` has no JSON library bundled; no threading guarantees are described on the page. Licence Apache-2.0.

**quickjs-kt (dokar3).** "A QuickJS binding for idiomatic Kotlin, with Async/DSL/ES Modules support" for Kotlin Multiplatform (Android, JVM, Kotlin/Native). Native JNI libraries are cross-compiled with Zig; bindings are defined through a Kotlin DSL or reflection on the JVM. Maven: `io.github.dokar3:quickjs-kt:1.1.4` (metadata `lastUpdated` 2026-12-18). Licence Apache-2.0. Usage: `quickJs { evaluate<Int>("1 + 2") }`; `quickJs { function("greet") { "Hello, $it!" } }`. Limitations: "When evaluating ES module code, no return values will be captured"; binding classes need ProGuard rules on Android; functions with generic `<T, R>` "require exactly 1 parameter on the JS side"; out-of-range numeric conversions throw; the experimental native-access API's pointers must not be retained after the callback returns.

### 3.9 JavaScriptCore via Java-GI

The only JVM binding to Apple's JavaScriptCore found is generated by **Java-GI**, "a tool for generating GObject-Introspection bindings for Java" that uses the Foreign Function & Memory API (JEP 454) and wrapper classes based on GObject-Introspection. The published artifact is `io.github.jwharm.javagi:javascriptcore:0.12.2` (Maven Central metadata `lastUpdated` 2025-05-07, LGPL-2.1, described as "Java language bindings for Javascriptcore, generated with Java-GI"). Java-GI itself is active: its README lists 1.0.0-RC3 bindings targeting GNOME Platform 50, including a WebKitGTK 2.52 binding (`org.java-gi:webkit:1.0.0-RC3`), and states "Java-GI works with OpenJDK 25 or newer"; native libraries must be installed. No `org.java-gi:javascriptcore` artifact was found on Maven Central (metadata request returned no document), so the 0.12.2 artifact appears to be the JavaScriptCore binding publication. Practical notes: it is a GNOME/WebKitGTK-oriented binding (JavaScriptCore comes from the WebKitGTK stack), it requires native libraries on the host, and it is generated from introspection data rather than hand-written; the README warns that GC timing gives "only limited control over the exact moment that native memory is released" and that unsigned types are not distinguished in Java. Licence: LGPL-2.1 for the binding. The project is a read-only GitHub mirror of `codeberg.org/java-gi/java-gi`.

### 3.10 JavaFX WebView (`javafx.web` / `WebEngine`)

**What it is.** JavaFX's web component embeds a browser engine in a Java desktop application; `javafx.scene.web.WebEngine` is a "non-visual object capable of managing one Web page at a time" that "enables two-way communication between a Java application and JavaScript code of the page" (JavaFX 27 javadoc). OpenJFX is an OpenJDK project; `openjfx.io` currently advertises **JavaFX 27**, and the `openjdk/jfx` repository's newest tags are early-access builds `28+21` (2026-12-17). Licence: GPL v2 with the Classpath Exception.

**How it works and interop.** `WebEngine.executeScript(String)` "executes a script in the context of the current page"; results map to Java `null`, `Boolean`, `String`, and `Integer`/`Double`; `undefined` "maps to a special `"undefined"` string"; JavaScript objects are wrapped as `netscape.javascript.JSObject`, and `executeScript("window")` returns the window as a `JSObject`. `JSObject` proxies `getMember`, `setMember` and `call`. In the other direction, `setMember`/`call` convert Java strings, numbers and booleans, unwrap existing `JSObject`s, and turn other objects into a `JavaRuntimeObject` proxy exposing fields and methods; bound objects use weak references ("the Java object can be garbage collected"), so a strong reference must be kept for callbacks; "The Java class and method must both be declared public", and "Varargs are not handled". Named-module classes "must be reflectively accessible to the javafx.web module".

**Threading and limitations.** "WebEngine objects must be created and accessed solely from the JavaFX Application thread" (and the same rule applies to DOM and JavaScript objects obtained from it). Page loading "always happens on a background thread". The JavaScript language level is whatever the JavaFX WebView engine ships with that JavaFX release (not itemised in the javadoc fetched); this is a browser component for pages, not a general-purpose JavaScript-to-Java scripting API, it does not provide Node.js/npm, and Java interop is limited to the `JSObject`/`JavaRuntimeObject` bridge.

### 3.11 JCEF (JetBrains)

JCEF is JetBrains's "simple framework for embedding Chromium-based browsers into Java-based applications" — "a fork of java-cef" that "is distributed as part of JetBrainsRuntime" (README). It wraps the Chromium Embedded Framework, so JavaScript runs in Chromium's V8 inside a browser page context; it is a browser embedding rather than an engine API exposing a Java object model to scripts. The repository contains Java, native and CMake components, builds for Windows, Linux and macOS on x86_64 and arm64 (README build examples reference JetBrains Runtime 17 builds), and its `dev` default branch had commits on 2026-12-17. No GitHub releases or tags were listed when fetched; the `LICENSE.txt` is the BSD-style CEF licence text (no SPDX identifier shown). It is most relevant when a Java application needs a real browser (rendering plus page scripts), not a lightweight scripting engine.

### 3.12 JxBrowser (TeamDev)

JxBrowser is a commercial "cross-platform library for integration of Chromium browser into Java applications" from TeamDev (in-house since 2008), supporting Swing, JavaFX, SWT and Compose. It uses a "fully functional Chromium build" — version 9.7.1 bundles Chromium 159.0.8154.108 — and "the browser engine runs in a separate process, enhancing your app's security and stability". It runs on "Windows x86/x64/ARM, macOS x64/Apple Silicon, Linux x64/ARM, Java 17+". JavaScript support is browser-based: execute scripts in pages, access and modify the DOM, and "Call Java code from JavaScript and vice versa" through a bridge supporting synchronous and asynchronous calls with callbacks. Licensing is commercial, "Pay once, use forever": a perpetual licence plus one year of Standard Support; the product page lists Indie at $1,979, Project from $8,199, and Enterprise from $29,599, with a free 30-day trial and no requirement to disclose proprietary code. The Chromium code is described as "mainly provided under a permissive BSD license". Like JCEF, it is a browser embedding, not a `JS -> Java` translator.

### 3.13 Android `JavaScriptEngine` (`androidx.javascriptengine`)

An AndroidX library that lets an app "evaluate JavaScript code without creating a WebView instance" (Android developer guide). It is licensed Apache-2.0 (POM for `androidx.javascriptengine:javascriptengine:1.1.1`); release notes list stable 1.1.1 (2026-09-23), 1.0.0 (2025-07-02), the 1.1.0 line in 2026, and alpha 1.2.0-alpha01 (2026-11-18, which added `createSharedSandboxAsync`, `createDedicatedSandboxAsync` and `isShared`). The sandbox is an isolated process: "All JavaScript is executed in a separate sandboxed process away from your application's main process", and "the sandbox implementation is provided by the version of WebView installed on the device", so apps must probe features with `JavaScriptSandbox.isFeatureSupported(...)`; the guide says the sandbox is supported on API 26 and above if the WebView implementation supports it. API shape: `JavaScriptSandbox.createConnectedInstanceAsync(context)` (legacy; newer code uses shared/dedicated sandboxes) → `JavaScriptIsolate` → `evaluateJavaScriptAsync(code)` returning `ListenableFuture<String>`. Results are strings ("Non-string values must be explicitly converted to a JavaScript String otherwise an empty string is returned"), with an optional `JS_FEATURE_PROMISE_RETURN` for promises; large byte arrays pass through `provideNamedData(...)`/`consumeNamedDataAsArrayBuffer` (also used to provide WebAssembly bytes, gated by `JS_FEATURE_WASM_COMPILATION`); `IsolateStartupParameters` can set a maximum heap size; message ports were added in 1.1.0 (`JS_FEATURE_MESSAGE_PORTS`). The release notes for 1.0.0-alpha06 say "Make `JavaScriptIsolate` thread safe", and the guide says an isolate "can be created and accessed … from any thread". Limitations: non-interactive only, no DOM, no direct Java-object interop, string-centric API, and features depend on the device's WebView version.

### 3.14 DynJS (dormant)

DynJS billed itself as an "ECMAScript Runtime for the JVM" (Apache-2.0; `org.dynjs:dynjs`, Maven Central latest release 0.3.1, metadata `lastUpdated` 2014-10-17; a repository `pom.xml` shows `0.3.2-SNAPSHOT`). Its dependencies — `me.qmx.jitescript:jitescript`, `com.headius:invokebinder`, `org.projectodd.rephract:rephract`, `org.jruby:dirgra`, `com.headius:options` — indicate a JVM bytecode compiler using method handles and `invokedynamic`, rather than an AST interpreter. The README documents a REPL (`./bin/dynjs --console`) and JDK 7 build. The PHP of its status: the repository is not archived, but a commit on 2016-01-27 is titled "this project is unmaintained atm", and the last commit (2016-06-07) is "stop using cloudbees for now, travis is easier". The README does not state which ECMAScript edition it implements; no `dynjs.org` site was reachable (connection timed out). Treat it as historical.

### 3.15 RingoJS (Rhino-based server platform)

"RingoJS is a JavaScript platform built on the JVM and optimized for server-side applications" (README), "based on the Mozilla Rhino JavaScript engine". It provides CommonJS module loading, a standard module library, blocking and non-blocking I/O, a Jetty-based HTTP server and CommonJS package support. The `build.gradle` on `main` pins `org.mozilla:rhino:1.7.14`, so its language level is that of Rhino 1.7.14 (the project does not state an ECMAScript edition). Ringo "enhances Rhino to run multi-threaded code" (ringojs.org). Licence Apache-2.0; building requires Java 11+. The latest tag is `v4.1.0`, dated 2026-11-05 in the tags feed (the previous release, `v4.0.0`, is dated 2022-09-07), and the `main` branch had commits on 2026-11-05. The site links API documentation for "Release 4.1.0". It is actively maintained but is a server-side platform, not a general-purpose embedding API.

### 3.16 Nodyn (dormant)

Nodyn was "a node.js compatible framework on the JVM" built on Nashorn, with "NPM module loading and a large portion of the current node.js API" (README). The README states: "This project is no longer being actively maintained. If you have interest in taking over the project, please file an issue." and "Nodyn doesn't yet have an initial release." Its last commit was 2015-06-12; licence Apache-2.0. It is the main historical attempt at running Node.js on a Java-based JS engine, and is listed here for completeness.

### 3.17 Reverse direction and frequently-confused tools

These projects are often returned by searches for "JavaScript to Java" but go the **opposite way** (Java-family source → JavaScript) or in a different sense; none converts JavaScript into Java:

- **J2CL** (Google, https://github.com/google/j2cl) — Java source to Closure-style JavaScript transpiler.
- **JSweet** (https://github.com/cincheo/jsweet) — "A Java to JavaScript transpiler".
- **GWT** (https://github.com/gwtproject/gwt) — the classic Java-to-JavaScript compiler.
- **TeaVM** (https://github.com/konsoletyper/teavm) — "Compiles Java bytecode to JavaScript, WebAssembly and C".
- **Bytecoder** (https://github.com/mirkosertic/Bytecoder) — "Framework to interpret and transpile JVM bytecode to JavaScript, OpenCL or WebAssembly".
- **Java2Script** (https://github.com/java2script/java2script) — Eclipse-based Java-to-JavaScript transpiler.
- **Kotlin/JS** (https://kotlinlang.org/docs/js-overview.html) — official Kotlin-to-JavaScript compiler target.
- **Scala.js** (https://www.scala-js.org/) — Scala-to-JavaScript compiler.
- **CheerpJ** (https://leaningtech.com/cheerpj/) — commercial Java-to-WebAssembly/JavaScript runtime for browsers (not a transpiler to Java; notable because GaltaJS's browser playground itself runs through CheerpJ).
- **Doppio** (https://github.com/plasma-umass/doppio) — a JVM implemented in JavaScript, i.e. Java in the browser, not Java from JavaScript.

Two more items are commonly confused with JavaScript-to-Java conversion:

- **DukeScript's "Transpile JavaScript to Java!"** (blog post, 2016-06-30, https://dukescript.com/update/2016/06/30/transcript-to-java.html) proposed exposing JavaScript libraries as Java APIs, but by converting *TypeScript typings* ("Definitely Typed Java Libraries", a Maven Typings Plugin) into Java APIs, not by compiling JavaScript source. The author's stated reason: "Java needs some static type information and that isn't available when parsing JavaScript source."
- **`js-to-java`** (npm, v2.8.0, https://github.com/node-modules/js-to-java) is "an easy way to wrap js object to java object" for `hessian.js`; it is a serialisation helper, not a compiler.

### 3.18 Individual snippets and smaller utilities (not counted separately)

- **Javenode** (https://github.com/caoccao/Javenode) — a companion to Javet that polyfills Node.js APIs in Javet's V8 mode (listed in the Javet README).
- **swc4j** (https://github.com/caoccao/swc4j) — "ultra-fast JavaScript and TypeScript compilation and bundling tool on JVM" (SWC bindings); it transforms JS/TS to JS, not to Java, and is used by Javet for AST/TS/JSX tooling.
- **JSR-223 (`javax.script`)** — the JDK's scripting API remains in the platform (`java.scripting` module), but since JEP 372 removed Nashorn in JDK 15 no JavaScript engine ships with the JDK. Engines are plugged in through `ScriptEngineManager` (`nashorn` from `nashorn-core`, `nashorn-monflabs` from the Monflabs fork, `Graal.js` from GraalJS's `js-scriptengine`, `rhino-engine` from Rhino). For GraalJS, the docs note the `engine` and `context` JavaScript globals no longer keep the engine alive (changelog 25.7).
- **Rhino's parser/AST and Nashorn's Parser API** — Rhino exposes its parser and AST classes (the same compiler API that `jsc` drives through `CompilerEnvirons`/`ClassCompiler`), and Nashorn's "Parser API … enables applications … to parse and analyze ECMAScript code", returning a `CompilationUnitTree`; both are reusable front ends for anyone building a JavaScript-to-Java tool.

---

## 4. Gaps and observations

### 4.1 There is no JavaScript-to-idiomatic-Java converter — and one project shows why

The only active JavaScript-to-Java-*source* transpiler found is GaltaJS, and its own transpiler documentation is candid about what the output is: Java source in which a script becomes a class extending `JSTranspiledUnit`, functions become local classes, scopes are `Object[]` arrays, and every operator and property access is a static call into a runtime library (`memberGet`, `invokeFunction`, `asNumber`, `createObject().litProp(...)`). That is a reasonable compilation target — it gives Java stack traces, profiling and the Java compiler's optimisations — but it is not Java a person would write or maintain, and it cannot be used without GaltaJS's runtime on the classpath. Rhino's `jsc` and Nashorn avoid Java source altogether and emit JVM bytecode. Every other implementation in this document runs JavaScript rather than translating it.

The reason is visible in the language gap. JavaScript's semantics are defined by a runtime: IEEE-754 doubles with `NaN`, `-0` and `2^53` limits; coercions between numbers, strings, booleans, `null`, `undefined`, symbols and objects; prototype chains and property descriptors; getters and setters; closures capturing mutable bindings; exceptions that can be any value; dynamic `eval`; `arguments`; `this` binding; generators and `async` functions; modules; and `Intl`. A translator to plain Java would have to either (a) restrict the input to a typed subset and reject the rest, or (b) ship a runtime that implements all of the above and generate Java that calls it. Approach (b) is what GaltaJS, Rhino's compiler and Nashorn's bytecode generator do. Approach (a) has no active JavaScript implementation; the nearest historical idea is DukeScript's 2016 proposal to convert *TypeScript typings* into Java APIs "because Java needs some static type information and that isn't available when parsing JavaScript source".

### 4.2 What "coverage" really means across the implementations

- **Full ECMAScript 2026 is claimed by two pure-Java implementations and inherited by one binding family.** GraalJS (Oracle) and the Monflabs Nashorn fork both claim ECMAScript 2026; GaltaJS claims zero failing test262 files (excluding `intl402` and `staging`); Javet inherits V8 15.9's language level; the J2V8 and QuickJS bindings inherit their engine. None of these claims was independently verified by a test262 run for this report.
- **ECMA-402 (`Intl`) is the most common hole.** GraalJS enables it by default. Monflabs Nashorn explicitly excludes ECMA-402. GaltaJS excludes `intl402` and supports only the ISO 8601 calendar for Temporal. OpenJDK Nashorn does not claim it. Javet ships i18n and non-i18n native variants, so `Intl` depends on the artifact chosen. For QuickJS bindings and browser engines, the `Intl` level is that of the underlying engine build and was not verified here.
- **The legacy engines are far behind.** OpenJDK Nashorn is frozen at ECMAScript 5.1 plus a short ES6 list. Rhino, despite active 2026 releases, still refuses `class` syntax and `async`/`await`, and its own compatibility table reports 71%/71% for 1.9.0. Any code written after roughly 2017 (classes, `async`/`await`, modules, optional chaining) cannot be assumed to run on either; in particular, `class` and `async`/`await` are listed as errors in Rhino 1.9.0's table.
- **The new pure-Java options are young.** Monflabs Nashorn's first Maven release is `2026.0.0` (2026-09-16) and requires JDK 25+; GaltaJS's `0.8.0` is from 2026-10-02 and is self-described as a prototyping library without production support; both are concentrated in one organisation (Monflabs).
- **Native bindings are complete by construction but constrained by their engine.** V8 and QuickJS are single-threaded per isolate, native libraries are platform-specific (Javet has no Windows arm64 build; quickjs-java ships Linux and Windows-x86_64 binaries; quickjs-wasm-java requires `wasm32-wasip1`; Java-GI needs GNOME/WebKitGTK libraries), and the binding's memory model (explicit `close()`, `release()`, weak handles) leaks into application code.

### 4.3 The semantic boundary: what breaks when JavaScript crosses into Java

- **Numbers are boxed, not `double`.** No implementation found represents JavaScript numbers uniformly as Java `double`. Nashorn produces `Integer`, `Long` or `Double` depending on the value and computation (`Number(x)` forces a `Double`); GaltaJS narrows whole values to `Integer` and uses `Long`/`Double` on overflow; J2V8 returns 32-bit integers and 64-bit doubles as primitives when it can; GaltaJS also supports `BigDecimal` and `BigInteger` as extensions. A Java caller must therefore inspect or convert types rather than assume `Double`.
- **`undefined` and `null` are distinct in JavaScript and awkward in Java.** GaltaJS uses a singleton `RuntimeUtil.UNDEFINED`; quickjs-java maps both `null` and `undefined` to Java `null` (a documented limitation); Nashorn and GraalJS return JavaScript `undefined` through their own wrapper types or language-specific mapping.
- **Strings are both UTF-16, but the object model is not Java's.** Nashorn represents JavaScript strings as `java.lang.String`; GraalJS says JavaScript strings are internally Java strings; GaltaJS maps `string` to `String`. JavaScript objects, however, have prototype chains, property descriptors, accessors and identity semantics; GaltaJS exposes them as `JSObject` (which also implements its `JsonObject`), GraalJS as `TruffleMap` (which implements `Map`), and J2V8 as native handles that must be released. A JavaScript object is never a plain Java bean unless a bridge or accessor says so.
- **Closures versus lambdas.** Java lambdas capture effectively final values; JavaScript closures capture mutable bindings. GaltaJS's transpiler solves this by turning each function into a local class that captures the enclosing `Object[]` scope arrays; Nashorn and Rhino/JSC use their own runtime environments; GraalJS and the other engines keep closures inside the engine's object model.
- **Exceptions.** `eval` in Java's `javax.script` wraps script errors in `ScriptException` (as the Nashorn guide shows); GraalJS notes that "Java exceptions caught from JavaScript are Java objects"; quickjs-java says the JavaScript stack trace "is lost" for exceptions crossing the boundary; quickjs-wasm-java says the original Java stack trace is lost in callbacks; Android's engine distinguishes `JavaScriptException`, `SandboxDeadException`, `IsolateTerminatedException` and `MemoryLimitExceededException`. There is no uniform exception model.
- **`eval`, `Function` and dynamic code.** An interpreter can evaluate strings trivially; a source-to-Java compiler must either fall back to an interpreter at runtime or compile at runtime. GaltaJS keeps all four back-ends (interpreter, optimiser, transpiler, decompiler) in the same AST; browser engines and V8/QuickJS engines handle `eval` natively.
- **Asynchrony and threads.** JavaScript is single-threaded with an event loop, while the JVM is threaded. Every project answers differently: GraalJS uses a "share-nothing" model where a `Context` is used by one thread at a time (plus Node `Worker`s); Javet and J2V8 state that one V8 runtime must be used from one thread, with Javet explicitly warning that "Kotlin Coroutines and Java 21 Virtual Threads are incompatible with V8's threading model" and offering an engine pool and `V8Locker`; JavaFX requires `WebEngine` and its JavaScript objects to be accessed "solely from the JavaFX Application thread"; Android runs each sandbox out of process and documents thread-safety at the sandbox/isolate level; Monflabs Nashorn adds an optional per-realm event loop and suspends generators/`async` functions on virtual threads; GaltaJS runs `evaluateScript` on an event loop and generators/`async` on virtual threads; Rhino's 1.9.0 notes mention thread-safety improvements without a documented model.
- **JVM code-size limits.** Java caps methods and constant pools at 64K, and the JIT does not compile methods larger than 8000 bytes of bytecode (as GaltaJS's transpiler documentation notes). Any JavaScript-to-Java or JavaScript-to-bytecode compiler must split large bundles — GaltaJS documents four kinds of code splitting and a "method budget" mechanism, and says the TypeScript compiler had 17 methods above 8000 bytes before method splitting, after which it "runs about 25% faster".
- **Debuggability and tooling.** A source-to-source compiler needs source maps or line comments to preserve stack traces. GaltaJS emits `// line: N, col C` comments, has a Chrome DevTools Protocol server, and a decompiler for round-trip testing; GraalJS, Javet and Monflabs Nashorn all advertise Chrome DevTools debugging.

### 4.4 Common failure modes seen in the landscape

- **Stale artifacts contradict live repositories.** J2V8's 6.3.x line (November 2025) is an Android `.aar`; the Linux/macOS/Windows platform artifacts on Maven Central remain 4.8.0/4.6.0 from 2016–2017. Anyone following an old tutorial to add `j2v8_win32_x86_64` gets a release from 2016.
- **"Maintained" is not the same as "current".** OpenJDK Nashorn still receives commits but its language is frozen at ES5.1-plus; DynJS's repository is not archived yet its last substantive commit says "this project is unmaintained atm"; Nodyn's README declares itself unmaintained; J2V8 went four years between releases.
- **Documentation lags releases.** Rhino's README still names 1.9.1 as "the current release" while the Releases feed and Maven Central list 1.9.3.
- **Conformance claims are self-reported.** GraalJS ("fully compatible with ECMAScript 2026"), Monflabs Nashorn ("none fail" of ~78,600 selected test262 executions), GaltaJS ("0 failing files" in three modes) and Rhino (71%/71% in a kangax-based table) are all project-authored numbers.
- **Licence diversity matters for embedding.** GraalJS source is UPL 1.0 but Oracle GraalVM artifacts are GFTC; the Nashorn lineage is GPLv2 with Classpath Exception; Rhino is MPL 2.0; J2V8 is EPL-1.0; Javet, GaltaJS, quickjs4j, quickjs-kt and Android's `JavaScriptEngine` are Apache-2.0; quickjs-java and quickjs-wasm-java are MIT; the Java-GI binding is LGPL-2.1; JxBrowser is commercial.
- **Host-access security is easy to get wrong.** GraalJS is secure by default and requires explicit host access; Rhino's LiveConnect and Nashorn's `Java.type` expose Java by default (Nashorn adds `ClassFilter`; Monflabs Nashorn removes the Java bridge unless the `java` library is supplied; Rhino 1.9.3 and 1.9.2 tightened class access and serialisation). Embedding untrusted JavaScript is a separate design problem from running JavaScript.

### 4.5 What a new JavaScript-to-Java converter would have to solve that existing ones do not

1. **Front end.** A complete, current ECMAScript parser (ES2026, including decorators/import attributes as desired) with early-error checking. Existing reusable front ends: GraalJS's `com.oracle.js.parser` (UPL 1.0), GaltaJS's JavaCC grammar (Apache-2.0), Rhino's parser/AST (MPL 2.0), Nashorn's Parser API (GPLv2+CE), or `swc4j` (native SWC bindings, used by Javet) if a non-Java parser is acceptable.
2. **A value model and runtime library.** Since JavaScript semantics cannot be expressed in plain Java expressions, the converter must ship a runtime (like GaltaJS's `RuntimeUtil` and `JSTranspiledUnit`) or target bytecode with an accompanying runtime (like Nashorn's script classes). It must decide how `number`, `BigInt`, `Symbol`, `undefined`, objects/prototypes, property descriptors, arrays, `Map`/`Set`/`WeakMap`/`WeakRef`, typed arrays, `Promise`, `RegExp` and modules are represented, and how the JVM garbage collector interacts with them.
3. **An explicit interop contract.** Mapping Java classes and objects into JavaScript and back (GraalJS `HostAccess`/`Java.type`, Javet's `JavetProxyConverter`, Nashorn's `Java.type`/`Java.extend`, Rhino's LiveConnect) with a security boundary (e.g., a `ClassFilter`) and a documented conversion table. No existing converter generates idiomatic Java interop code; GaltaJS relies on `Java.type` at runtime.
4. **Asynchrony.** Generators, `async`/`await`, async generators, top-level `await`, promises and timers need a concrete execution model: an event loop driven by the host, virtual threads (as Monflabs Nashorn and GaltaJS do on Java 21/25), or a compiler-built state machine (which the Monflabs README says it avoided). The threads that call into JavaScript must respect the engine's confinement rules.
5. **Code-size and compile-time engineering.** Handling 64K method/constant-pool limits, the 8000-byte JIT threshold, large bundles (TypeScript/JSX output), in-memory compilation (`javax.tools.JavaCompiler`), Maven/Gradle build-time plugins, incremental compilation and source maps. GaltaJS is the only project that documents this end to end.
6. **Conformance methodology.** A pinned test262 harness with strict negative-test checking is the only credible way to back a compatibility claim; GaltaJS and Monflabs Nashorn both describe exactly this, while older engines rely on a kangax-era table (Rhino) or a listed subset (OpenJDK Nashorn).
7. **Idiomatic output — nobody does this.** Emitting Java classes with fields and methods that correspond to JavaScript functions and objects would require type inference (the TypeScript-typings idea) or annotations. No active project attempts it, so "JavaScript to Java" in the sense of "rewrite my JS as Java classes" has no turnkey tool: existing options either execute the JavaScript or compile it to a runtime-backed artefact.

---

## 5. Sources

All URLs below were fetched on 2026-12-20 unless noted. GitHub API endpoints marked "(WebFetch)" were retrieved through the page-fetch tool; `api.github.com` via direct HTTP was rate-limited on the research host, so commit dates were taken from GitHub's Atom feeds (`commits/<branch>.atom`, `tags.atom`) and Maven Central `maven-metadata.xml` files.

**GraalJS / GraalVM**
- https://github.com/oracle/graaljs — repository description, goals, licence summary (UPL 1.0 / GFTC), Maven coordinates, supported distributions.
- https://raw.githubusercontent.com/oracle/graaljs/master/README.md — "implemented in Java on top of GraalVM", ECMAScript 2026 compatibility, Maven setup, Node.js runtime, standalone distributions, stock-JDK caveat.
- https://www.graalvm.org/javascript/docs/ — ECMAScript 2026 statement, ES5+ selectable, ECMA-402 list, modules, Context API, `TruffleMap`, share-nothing multithreading, Graal JIT performance, Polyglot API version example.
- https://raw.githubusercontent.com/oracle/graaljs/master/docs/user/JavaInteroperability.md — `Context.newBuilder("js")` snippet, `Java.type`, `Java.extend`, `Java.super`, `HostAccess`, overload resolution, `TruffleMap`, promise interop.
- https://raw.githubusercontent.com/oracle/graaljs/master/docs/user/Multithreading.md — share-nothing model.
- https://raw.githubusercontent.com/oracle/graaljs/master/docs/user/JavaScriptCompatibility.md — ECMAScript 2026 compliance, ECMA-402, modules.
- https://raw.githubusercontent.com/oracle/graaljs/master/docs/user/RunOnJDK.md — stock-JDK support status and performance, `js-scriptengine`, engine names.
- https://raw.githubusercontent.com/oracle/graaljs/master/CHANGELOG.md — 25.7 experimental bytecode interpreter, 25.1.3 ECMAScript 2026 default, Temporal, macOS x86-64 removal, Node.js updates.
- https://www.graalvm.org/latest/graalvm-as-a-platform/language-implementation-framework/ — Truffle as AST-interpreter framework with partial evaluation and Graal compiler.
- https://www.graalvm.org/release-notes/ — list of GraalVM releases, most recent 25.6.5.1 (no dates shown).
- https://github.com/oracle/graaljs/tags.atom — tag "GraalJS 25 Innovation 6 (25.6.5.1)" dated 2026-11-24.
- https://github.com/oracle/graaljs/commits/master.atom — latest commit 2026-12-19.
- https://raw.githubusercontent.com/oracle/graaljs/master/LICENSE — UPL 1.0.
- https://repo1.maven.org/maven2/org/graalvm/polyglot/polyglot/maven-metadata.xml, https://repo1.maven.org/maven2/org/graalvm/polyglot/js/maven-metadata.xml, https://repo1.maven.org/maven2/org/graalvm/polyglot/js-community/maven-metadata.xml, https://repo1.maven.org/maven2/org/graalvm/js/js-language/maven-metadata.xml — latest 25.6.5.1, `lastUpdated` 2026-11-24.

**OpenJDK Nashorn**
- https://github.com/openjdk/nashorn — repository page, GPLv2+CE, 15.7, activity.
- https://raw.githubusercontent.com/openjdk/nashorn/main/README.md — ES5.1 + ES6 feature list, Java 11+ suitability, Ant build, test262, module/ASM notes.
- https://openjdk.org/jeps/174 — Nashorn design: lexer/parser/AST/ASM bytecode/`invokedynamic`, goals, non-goals, JDK 8 integration.
- https://openjdk.org/jeps/335 — deprecation in JDK 11.
- https://openjdk.org/jeps/372 — removal in JDK 15.
- https://docs.oracle.com/en/java/javase/14/nashorn/introduction.html — ES5.1 + ES6 features, `ScriptEngineManager` example, `jjs`/`jrunscript`, Parser API.
- https://docs.oracle.com/en/java/javase/14/nashorn/nashorn-java-api.html — `Java.type`, `Packages`, overload syntax, JavaBeans, arrays/`Java.to`, strings/numbers mapping, `Java.extend`, SAM conversion, `ClassFilter`.
- https://github.com/openjdk/nashorn/commits/main.atom — commit dates and titles (15.7 release 2025-08-21; 2026-12-12 commits).
- https://repo1.maven.org/maven2/org/openjdk/nashorn/nashorn-core/maven-metadata.xml — versions 15.0–15.7, latest 15.7, `lastUpdated` 2025-08-21.
- https://repo1.maven.org/maven2/org/openjdk/nashorn/ — only `nashorn-core` published.

**Nashorn Monflabs**
- https://github.com/monflabs/nashorn — repository page and summary.
- https://raw.githubusercontent.com/monflabs/nashorn/main/README.md — fork statement, ECMAScript 2026 + Annex B, exclusions (tail calls, ECMA-402), JDK 25+, `java.lang.classfile`, `invokedynamic`, virtual threads, embedding API, conformance claim (~78,600 executions), removed `jjs`/scripting mode, versioning, module layout.
- https://github.com/monflabs/nashorn/tags.atom — `2026.0.0` dated 2026-09-16; earlier `v2025.0.1`, `v2024.0.0`, `v2023.0.1`, `v2021.0.0`.
- https://github.com/monflabs/nashorn/commits.atom — latest commit 2026-10-02.
- https://repo1.maven.org/maven2/org/monflabs/nashorn/nashorn-core/maven-metadata.xml (and `nashorn-parent`, `nashorn-node`) — 2026.0.0, `lastUpdated` 2026-09-16.
- https://github.com/orgs/monflabs/repositories — Monflabs repositories (`Galta-Java`, `nashorn`, `rhino`, `JavascriptPerformance`, `pocketkit`, `medusa`).

**Rhino**
- https://github.com/mozilla/rhino and https://raw.githubusercontent.com/mozilla/rhino/master/README.md — description, MPL 2.0, release table (1.9.1 … 1.7.5), modules, Java 17+/21+ requirements, `--add-opens` note, `rhino-tools` warning.
- https://api.github.com/repos/mozilla/rhino/releases?per_page=5 (WebFetch) — release dates: 1.9.3 (2026-12-11), 1.9.2 (2026-10-27), 1.9.1 (2026-02-15), 1.9.0 (2025-12-22), 1.8.1 (2025-12-03).
- https://github.com/mozilla/rhino/releases/tag/Rhino1_9_3_Release — 1.9.3 notes.
- https://raw.githubusercontent.com/mozilla/rhino/master/RELEASE-NOTES.md — 1.9.0, 1.8.1, 1.8.0 (VERSION_ES6 default, modules, Proxy/Reflect), 1.7.15, 1.7.14 (Promise, BigInt, template literals, `globalThis`).
- https://mozilla.github.io/rhino/compat/engines.html — compatibility table (1.9.0: 71%/71%; classes/async unsupported; supported/partial features).
- https://rhino.github.io/ — documentation index.
- https://rhino.github.io/tools/javascript_compiler/ — `jsc` documentation, usage, options, limitations.
- https://rhino.github.io/tutorials/embedding_tutorial/ — embedding example, LiveConnect, `Context.javaToJS`, host-object annotations.
- https://raw.githubusercontent.com/mozilla/rhino/master/rhino-tools/src/main/java/org/mozilla/javascript/tools/jsc/Main.java — `jsc` source exists in `rhino-tools`.
- https://github.com/mozilla/rhino/commits/master.atom — latest commit 2026-12-20.
- https://repo1.maven.org/maven2/org/mozilla/rhino/maven-metadata.xml, https://repo1.maven.org/maven2/org/mozilla/rhino/1.9.3/rhino-1.9.3.pom, and metadata for `rhino-engine`, `rhino-tools`, `rhino-all`, `rhino-kotlin` — 1.9.3, MPL 2.0, `lastUpdated` 2026-12-11.

**GaltaJS / Galta**
- https://github.com/monflabs/Galta-Java — repository page, description, licence (Apache-2.0), Java 21+, 0.8.0.
- https://raw.githubusercontent.com/monflabs/Galta-Java/master/README.md — Galta/GaltaJS description, modules, BOM, prototyping disclaimer.
- https://raw.githubusercontent.com/monflabs/Galta-Java/master/docs/GaltaJS/README.md — GaltaJS highlights (no wrapper types, two execution modes, async model, modules, extensions).
- https://raw.githubusercontent.com/monflabs/Galta-Java/master/docs/GaltaJS/KnownGaps.md — test262 status (re-verified 2026-09-30; 0 failing files in three modes), ECMA-402/Temporal exclusions, decorators, `import`/`export` in scripts.
- https://raw.githubusercontent.com/monflabs/Galta-Java/master/docs/GaltaJS/UserGuide/ExecutionModes.md — interpreted/optimized/transpiled modes, `JSTranspiler`, code sample, "why a transpiler rather than a bytecode compiler".
- https://raw.githubusercontent.com/monflabs/Galta-Java/master/docs/GaltaJS/UserGuide/Values.md — value mapping table, `UNDEFINED` sentinel, conversions.
- https://raw.githubusercontent.com/monflabs/Galta-Java/master/docs/GaltaJS/UserGuide/GettingStarted.md — Maven coordinate, `JSEnvironment` example, `evaluateExpression` vs `evaluateScript`.
- https://raw.githubusercontent.com/monflabs/Galta-Java/master/docs/GaltaJS/Architecture/Pipeline.md — JavaCC parser, AST, optimizer, four back-ends, scoping, TDZ, closures.
- https://raw.githubusercontent.com/monflabs/Galta-Java/master/docs/GaltaJS/Architecture/Transpiler.md — generated class layout, code splitting, method regions, 64K/8000-byte limits.
- https://raw.githubusercontent.com/monflabs/Galta-Java/master/CHANGELOG.md — "## 0.8.0 (2026-10-02)", "Unreleased" entries.
- https://github.com/monflabs/Galta-Java/commits.atom — latest commit 2026-12-01.
- https://repo1.maven.org/maven2/org/monflabs/galta/js/maven-metadata.xml — 0.8.0, `lastUpdated` 2026-10-06.

**Javet**
- https://github.com/caoccao/Javet and https://raw.githubusercontent.com/caoccao/Javet/main/README.rst — description, Apache-2.0, Node.js v26.14.0 + V8 v15.9.128.65, feature list, platform matrix, Maven coordinates, Hello Javet example.
- https://raw.githubusercontent.com/caoccao/Javet/main/docs/reference/tips/best_practices.rst — threading model, `V8Locker`, virtual threads warning, resource management, GC.
- https://raw.githubusercontent.com/caoccao/Javet/main/docs/tutorial/basic/hello_javet.rst — mode examples.
- https://raw.githubusercontent.com/caoccao/Javet/main/docs/tutorial/advanced/java_and_javascript_interop.rst — `JavetProxyConverter`, injecting classes/enums.
- https://raw.githubusercontent.com/caoccao/Javet/main/docs/faq/background/history_with_j2v8.rst — J2V8 history and comparisons.
- https://raw.githubusercontent.com/caoccao/Javet/main/docs/faq/development/can_native_image_be_supported.rst — native image support.
- https://raw.githubusercontent.com/caoccao/Javet/main/docs/tutorial/basic/installation.rst — native binaries, JNI/reflection native-image configuration.
- https://api.github.com/repos/caoccao/Javet/releases?per_page=5 (WebFetch) — releases 6.0.5 (2026-12-13), 6.0.4, 6.0.3, 6.0.2, 6.0.1 with summaries.
- https://github.com/caoccao/Javet/commits/main.atom — latest commit 2026-12-13.
- https://repo1.maven.org/maven2/com/caoccao/javet/javet/maven-metadata.xml — 6.0.5, `lastUpdated` 2026-12-13.

**J2V8**
- https://github.com/eclipsesource/J2V8 and https://raw.githubusercontent.com/eclipsesource/J2V8/master/README.md — description, EPL-1.0, "primitive first", tabris.js origin, build requirements, users list.
- https://eclipsesource.com/blogs/tutorials/getting-started-with-j2v8/ — tutorial: coordinates, Hello World, `V8.createV8Runtime()`, `release()`, single-thread-per-runtime, lazy transfer, leak reporting.
- https://github.com/eclipsesource/J2V8/commits/master.atom — latest commit 2025-11-14; 2025-11 activity.
- https://api.github.com/repos/eclipsesource/J2V8/releases?per_page=5 (WebFetch) — empty.
- https://repo1.maven.org/maven2/com/eclipsesource/j2v8/j2v8/maven-metadata.xml and directory listing — 6.2.1 (2021-08-10), 6.3.0–6.3.4 (2025-11-13/14).
- https://repo1.maven.org/maven2/com/eclipsesource/j2v8/j2v8/6.3.4/j2v8-6.3.4.pom — packaging `aar`, `os=android`, `arch=arm64-v8a`, EPL-1.0.
- Metadata for `j2v8_linux_x86_64` (4.8.0, 2017-06-19), `j2v8_macosx_x86_64` and `j2v8_win32_x86_64` (4.6.0, 2016-09-21), `j2v8_android_arm64-v8a` (6.3.0, 2025-11-13).

**QuickJS bindings**
- https://github.com/StefanRichterHuber/quickjs-java — description, MIT licence, Rust `rquickjs` + `jni-rs`, sandbox/time-memory limits, Maven coordinate, platforms, limitations/TODOs.
- https://github.com/StefanRichterHuber/quickjs-wasm-java — Chicory WASM runtime, MessagePack, Maven coordinate, not-thread-safe statement, limitations.
- https://github.com/roastedroot/quickjs4j — Apache-2.0, Javy + Endive pipeline, Maven coordinates, `Runner` example, sandboxing, `HostRef`, limitations.
- https://github.com/dokar3/quickjs-kt — Apache-2.0, Kotlin Multiplatform, Zig JNI builds, usage, limitations.
- Maven metadata: https://repo1.maven.org/maven2/io/github/stefanrichterhuber/quickjs-java/maven-metadata.xml (2.1.0, 2026-10-17), https://repo1.maven.org/maven2/io/github/stefanrichterhuber/quickjs-wasm-java/maven-metadata.xml (1.4.0, 2026-12-01), https://repo1.maven.org/maven2/io/roastedroot/quickjs4j/maven-metadata.xml (0.2.0, 2026-12-11), https://repo1.maven.org/maven2/io/github/dokar3/quickjs-kt/maven-metadata.xml (1.1.4, 2026-12-18).

**JavaScriptCore via Java-GI**
- https://github.com/jwharm/java-gi — Java-GI description, FFM API (JEP 454), LGPL-2.1, OpenJDK 25+, 1.0.0-RC3 bindings, WebKitGTK 2.52, limitations.
- https://repo1.maven.org/maven2/io/github/jwharm/javagi/javascriptcore/maven-metadata.xml and https://repo1.maven.org/maven2/io/github/jwharm/javagi/javascriptcore/0.12.2/javascriptcore-0.12.2.pom — 0.12.2, LGPL-2.1, description, `lastUpdated` 2025-05-07.

**JavaFX WebView**
- https://openjfx.io/ — JavaFX 27 is the current version.
- https://openjfx.io/javadoc/27/javafx.web/javafx/scene/web/WebEngine.html — `WebEngine` description, `executeScript`, result mapping, `JSObject` bridge, weak references, public-method rule, varargs, JavaFX Application thread rule, background loading.
- https://github.com/openjdk/jfx/tags.atom — newest tags `28+21` (2026-12-17) and earlier.
- https://raw.githubusercontent.com/openjdk/jfx/master/LICENSE — GPL v2 text with the Classpath Exception.

**JCEF**
- https://github.com/JetBrains/jcef and https://raw.githubusercontent.com/JetBrains/jcef/dev/README.md — description, JetBrains fork of java-cef, part of JetBrains Runtime, build platforms.
- https://github.com/JetBrains/jcef/commits/dev.atom — latest commit 2026-12-17.
- https://raw.githubusercontent.com/JetBrains/jcef/dev/LICENSE.txt — BSD-style CEF licence text.

**JxBrowser**
- https://www.teamdev.com/jxbrowser — description, Chromium build 159.0.8154.108, version 9.7.1, platforms and Java 17+, separate-process architecture, JS/Java bridge, pricing and licence terms.

**Android JavaScriptEngine**
- https://developer.android.com/jetpack/androidx/releases/javascriptengine — release history: 1.0.0 (2025-07-02), 1.1.0/1.1.1 (2026), 1.2.0-alpha01 (2026-11-18); "Make `JavaScriptIsolate` thread safe" in 1.0.0-alpha06; message ports in 1.1.0-alpha02.
- https://developer.android.com/develop/ui/views/layout/webapps/jsengine — guide: out-of-process sandbox, `JavaScriptSandbox`, `JavaScriptIsolate`, string/`Promise` results, `provideNamedData`, WebAssembly, API 26+ with WebView support, isolate independence, max heap size.
- https://developer.android.com/reference/kotlin/androidx/javascriptengine/JavaScriptSandbox — reference: sandbox implementation provided by the installed WebView version, feature flags, thread-safety annotation, shared/dedicated sandboxes.
- https://dl.google.com/dl/android/maven2/androidx/javascriptengine/javascriptengine/1.1.1/javascriptengine-1.1.1.pom — Apache-2.0 licence.

**DynJS**
- https://github.com/dynjs/dynjs — repository description, Apache-2.0, 2,475 commits.
- https://raw.githubusercontent.com/dynjs/dynjs/master/README.markdown — usage, JDK 7 build notes.
- https://raw.githubusercontent.com/dynjs/dynjs/master/pom.xml — version `0.3.2-SNAPSHOT`, dependencies (`jitescript`, `rephract`, `invokebinder`, `dirgra`, etc.).
- https://github.com/dynjs/dynjs/commits/master.atom — last commit 2016-06-07; "this project is unmaintained atm" (2016-01-27).
- https://repo1.maven.org/maven2/org/dynjs/dynjs/maven-metadata.xml — latest 0.3.1, `lastUpdated` 2014-10-17.
- http://dynjs.org/ — connection timed out.

**RingoJS**
- https://github.com/ringo/ringojs and https://ringojs.org/ — description, Rhino base, CommonJS, Jetty HTTP server, multithreaded Rhino enhancements, Java 6 historical note.
- https://raw.githubusercontent.com/ringo/ringojs/main/build.gradle — `org.mozilla:rhino:1.7.14` dependency.
- https://raw.githubusercontent.com/ringo/ringojs/main/LICENSE.txt — Apache-2.0.
- https://github.com/ringo/ringojs/tags.atom — `v4.1.0` dated 2026-11-05; `v4.0.0` dated 2022-09-07.
- https://github.com/ringo/ringojs/commits/main.atom — latest commit 2026-11-05.

**Nodyn**
- https://github.com/nodyn/nodyn and https://raw.githubusercontent.com/nodyn/nodyn/master/README.md — "no longer being actively maintained", "doesn't yet have an initial release", Node.js-compatible framework on the JVM.
- https://raw.githubusercontent.com/nodyn/nodyn/master/LICENSE — Apache-2.0.
- https://github.com/nodyn/nodyn/commits/master.atom — last commit 2015-06-12.

**Reverse direction and name collisions**
- https://github.com/google/j2cl, https://github.com/cincheo/jsweet, https://github.com/gwtproject/gwt, https://github.com/konsoletyper/teavm, https://github.com/mirkosertic/Bytecoder, https://github.com/java2script/java2script, https://kotlinlang.org/docs/js-overview.html, https://www.scala-js.org/, https://leaningtech.com/cheerpj/, https://github.com/plasma-umass/doppio — URL existence verified (HTTP 200) on 2026-12-20; project descriptions as given in search results and repository titles.
- https://github.com/node-modules/js-to-java and https://raw.githubusercontent.com/node-modules/js-to-java/master/README.md, `package.json` — "Easy way to wrap js object to java object", version 2.8.0, hessian.js context.
- https://dukescript.com/update/2016/06/30/transcript-to-java.html — DukeScript 2016 post on transpiling JavaScript libraries via TypeScript typings, Maven Typings Plugin.
- https://github.com/caoccao/Javenode — Javet's V8-mode Node.js polyfill (HTTP 200).
- https://www.caoccao.com/Javet/ — Javet documentation portal (HTTP 200).
- https://github.com/dfreddy/JS2JAVA — public repository described as a "JavaScript parser and AST generator built in JavaScript".

---

## 6. Unverified / could not confirm

- **`margelo/typescript-art`** — search results (including issue titles) describe a repository that "compile[s] a restricted TypeScript subset to JVM bytecode and Android ART" via Java source, which would be directly relevant to the JavaScript-family → Java category. On 2026-12-20 `https://github.com/margelo/typescript-art`, its `/issues/59`, its raw README and a GitHub search API query all returned 404/zero results (the API was also rate-limited on the host). It is therefore excluded from the landscape and left here as an unverified lead.
- **Avatar.js** (`avatar-js/avatar-js`, the old Nashorn-based Node.js port) — the GitHub URL returned 404; not verified and not counted.
- **`dfreddy/JS2JAVA`** — the repository exists, but its README only claims a "JavaScript parser and AST generator built in JavaScript"; it has no licence file, no releases, no description and no evidence of emitting Java. Not counted as a Java converter.
- **DynJS** — `dynjs.org` timed out; the ECMAScript edition DynJS implemented and its test262 results could not be verified from the sources fetched (README, POM, commit feed, Maven metadata only).
- **J2V8** — the V8 version bundled in 6.3.4 could not be verified; whether 6.3.x desktop artifacts exist outside Maven Central (e.g., as GitHub release assets — the Releases API returned no releases) was not verified. The "doesn't fully support ES6" remark about version 4.6.0 comes from a competing project's documentation (Javet), not from J2V8 itself.
- **Rhino coverage beyond the compatibility table** — ES modules (`import`/`export`), optional chaining, nullish coalescing, private class fields and `Intl` are not covered by the kangax-based table fetched; whether Rhino supports them could not be confirmed either way. (BigInt support is confirmed by the 1.7.14 release notes; `class` and `async`/`await` are confirmed unsupported in the 1.9.0 table.)
- **OpenJDK Nashorn interop items** — `Java.from`, `Java.super`, `JavaImporter` and `ScriptObjectMirror` were not covered on the Oracle Java 14 guide page fetched, so they are not described in detail in this document (the page does document `Java.type`, `Java.extend`, `Java.to`, `Packages` and `ClassFilter`).
- **GraalJS** — the ECMAScript 2026 "fully compatible" claim and the absence of a published test262 pass rate were not independently verified. Release dates for GraalVM versions are not shown on the release-notes page; the 25.6.5.1 date (2026-11-24) comes from the `oracle/graaljs` tags feed and Maven Central metadata. The claim that `graal-js` sources are the Truffle implementation is based on package names (`com.oracle.truffle.js`) and GraalVM's Truffle documentation rather than a single explicit sentence in the GraalJS README.
- **Nashorn Monflabs** — the conformance claim ("Of the ~78,600 selected executions, none fail with the engine's defaults") is the project's own and was not reproduced. Maven Central lists only version `2026.0.0`; earlier tags (`v2021.0.0`, `v2023.0.1`, `v2024.0.0`, `v2025.0.1`) appear in the tags feed dated September 2026 and their publication status was not verified. The relationship between Monflabs's `nashorn`/`rhino` forks and upstream is stated only in their READMEs; the `monflabs/rhino` fork's purpose could not be determined (its page points to upstream and documents no fork-specific changes).
- **GaltaJS** — the test262 result ("0 failing files" in three modes, re-verified 2026-09-30) is the project's own and was not reproduced. The documentation site (`monflabs.github.io/Galta-Java/`) is a client-rendered docsify site that returned only its title to the fetch tool; the content cited here was read from the repository's raw Markdown. The 0.8.0 release date comes from `CHANGELOG.md` (2026-10-02) and Maven metadata `lastUpdated` (2026-10-06), not from a GitHub release page.
- **QuickJS bindings** — none of the four READMEs itemises the ECMAScript edition or feature set of the bundled QuickJS; GitHub release dates for quickjs-java and quickjs-wasm-java were not shown on the repository pages fetched, so only Maven Central `lastUpdated` dates are given. The QuickJS engine version bundled by each binding was not verified.
- **JCEF** — no releases/tags were listed; the licence is the CEF BSD-style text without an explicit SPDX identifier on the page; the README fetched does not describe its JavaScript APIs, so no `executeJavaScript`-style API is claimed here.
- **JavaFX WebView** — the underlying web-engine name/version and its ECMAScript coverage were not verified from the javadoc fetched (the document deliberately avoids naming the engine). The JavaFX 27 release date was not shown on openjfx.io.
- **Android `JavaScriptEngine`** — the fetched pages state that the sandbox implementation "is provided by the version of WebView installed on the device" but do not name V8/Chromium; attributions to V8 appear only in secondary search results and blogs, so the engine identity is unverified. Its exact stable-release date (2026-09-23) is from the release-notes page; the table on the same page says "Latest Update November 18, 2026".
- **Licences of reverse-direction tools** — J2CL, JSweet, GWT, TeaVM, Bytecoder, Java2Script, Kotlin/JS, Scala.js, CheerpJ and Doppio were URL-checked only; their licences were not fetched and are marked "not checked here".
- **Search-result-only claims** — claims such as "V8 is the engine behind Android JavaScriptEngine", "Javet supports QuickJS", or "typescript-art emits Java source" came from search-engine summaries and were not confirmed by primary sources; they are either flagged above or excluded.
- **Independent conformance testing** — this research performed no test262 or benchmark runs; every conformance figure in the document is a project claim, labelled as such.