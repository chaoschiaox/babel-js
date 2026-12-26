# Phase 7 Design: the `BJS` Hub Form and the Zero-Sidecar `JS <=> BJS <=> C# 13` Lens

**Date:** 2026-12-26  
**Status:** Design proposal for owner review. No code under `sources/` implements it, and the Phase 6 footer lens is still the only converter that exists. Section 23 states exactly which claims in this document were executed on a machine and which were not.  
**Scope:** a textual hub form for `babel-js`; a byte-identical conversion `JavaScript <=> BJS <=> C# 13` that keeps no sidecar; the object model the hub form carries (records, `type` aliases, classes, marked optionals, an explicit dynamic tier); and lifetime management, including scope-tied disposal with `using`. The model is the zero-sidecar design of the sibling `babel` project (`C++ <=> Babel <=> Rust`, gates `BSG-1` to `BSG-6`).

## How to read this document

Every design choice carries one of three labels.

- *(owner, Qn)*: decided by the repository owner in the interview of 2026-12-25/26. The numbers refer to the table in section 2.
- *(default)*: what this document proposes where the owner was not asked. It stands until the owner says otherwise.
- *(open, OI-n)*: needs an owner decision. Section 25 lists each one with a recommendation.

Statements about what a tool did are confined to section 23. Everywhere else, "is", "maps" and "must" describe the design.

---

# Part I: Scope and decisions

## 1. What changes

Phase 6 makes a generated C# file reversible by appending the JavaScript to it. `compile --roundtrip` writes MIR-shaped C#, then a comment footer (`// @babel-js-roundtrip-v1`, `// @rt-seal:`, `// @rt-data:` hex lines) holding a `BJR1` token-and-trivia stream. The reverse direction decompiles the live code to `JS-MIR`, rebuilds the payload pools from it and decodes the footer.

Phase 7 removes the footer. The JavaScript bytes are carried by the C# text itself: every JavaScript token maps to a C# token or a fixed token cluster, and every run of whitespace and comments is moved, byte for byte, to a matching position in the C#.

| | Phase 6 (today) | Phase 7 (this design) |
|---|---|---|
| Where the source bytes live | hex payload in a comment footer, sealed with SHA-256 | live tokens and the gaps between them; no footer, no payload |
| Shape of the C# | closure-converted, alpha-renamed, fully parenthesized | source-shaped: the same lines, names, comments and layout as the JavaScript |
| Reverse direction | decompile to `JS-MIR`, rebuild pools, decode payload, recompile, compare | invert the token mapping; comments are never decoded |
| C#-origin text | wrapped into JavaScript with a `BJN1` footer | accepted only if it is exactly what the lens writes |
| A spelling the target cannot host | impossible: the payload carries anything | refused with its position, or rewritten by an explicit lossy command |
| Hub | none: `JS-MIR` is semantic, not textual | `BJS`, a textual, typed, fully elaborated form between the two languages |

The price of zero-sidecar is a **strict domain**. A JavaScript spelling that has no place in C# (two different shapes that would produce the same C#, or a construct C# rejects) cannot be carried silently. It is refused, and a separate command that normalizes it must say that it is lossy (section 11).

## 2. Owner decisions

| Q | Topic | Decision *(owner, 2026-12-25/26)* |
|---|---|---|
| Q1 | Sidecar policy | Zero-sidecar, strict. No payload footer; a spelling that cannot be hosted is refused or normalized under an explicit lossy flag. |
| Q2 | Deliverable of this session | This document plus checked examples: the samples converted to the hub form and to C#, the C# built and run by the local `dotnet` and compared with `babel-js run`. |
| Q3 | Hub spelling | Babel forms (`fn`, `->`, `num`) with JavaScript `let` / `const` keeping their JavaScript meaning. |
| Q4 | C++ leg | C# now, C++ later. The hub is designed so that a C++20 lens can be added; C++ stays on the Phase 6 footer lens meanwhile. |
| Q5 | Object tiers | Static plus explicit dynamic. Records and classes have a closed typed shape; a separately named dynamic object type exists; crossing between the tiers is always an explicit checked step. |
| Q6 | Dynamic objects in C# | Own runtime types (`JsObj` with JavaScript key order, `JsVal` tagged value), not C# `dynamic`. |
| Q7 | Absent values | Marked optionals. An unmarked type is never absent; a marked type must be tested before use. |
| Q8 | Lifetime model | Unobservable, chosen by the target. The hub text carries no lifetime syntax; semantics are reachability-based; C# uses the CLR collector; C++ and native use counting plus a cycle collector, and ownership found by an untrusted analysis may remove counting only where a checker validates it. *The native half was revised by Q16 after the research of section 17.* |
| Q9 | Spellings C# cannot host | Refuse, plus a separate `normalize` tool that is explicitly lossy and records `strict_source_byte_identical: false`. |
| Q10 | Relation to the footer lens | Replace from the start. For C# the footer lens is superseded, and Core Principle 6 is to be reworded for C# around the zero-sidecar gates. |
| Q11 | C#-origin domain | Lens image only: exactly the dialect the lens writes. Everything else is refused. |
| Q12 | Classes | Classes with single inheritance: `class`, fields, constructor, methods, `this`, `new`, `extends` / `super`, virtual dispatch, mapped to C# class inheritance. |
| Q13 | Kinds of absence | Both, kept distinct: `T \| null \| undefined`. Optionals become prelude wrapper types, not native C# nullability. |
| Q14 | Parameter names in function types | A generated `using` alias, for example `using JsFn_x = System.Func<double, double>;`. |
| Q15 | Missing commas accepted by the parser | Fix the frontend when Phase 7 is implemented; the lens refuses them from the start. |
| Q16 | Native lifetime strategy | Decide with the C++ leg. The contract of Q8 stays. Intrusive, non-atomic counting is the native baseline, and a cycle it leaks is still correct. Whether cycles are reclaimed by a pass over the counts or by a tracing collector is chosen when the C++ lens is designed, with measurements (section 18.3). |
| Q17 | Home of the lifetime research | Ingest it into the research wiki under the rules of `docs/SCHEMA.md` (section 17 says where it went). |
| Q18 | Class features in the first version, beyond Q12 | Interfaces, static members and accessors (section 14). |
| Q19 | Constructor layout | Order-preserving: the brace lands where `super(…);` was, and ordered comment conservation needs no exception (section 14). |
| Q20 | Base list of a class that implements interfaces and extends nothing | `: object,` followed by the interfaces, so that reading the C# back needs no table of interface names (section 14.1). |
| Q21 | Name of a setter's parameter | `value`, the name C# gives it. Any other name is refused, and `normalize` can rename it (section 14.3). |
| Q22 | Surface of the dynamic tier | `unknown` and `Record<string, unknown>` in JavaScript. A dynamic object is reached by computed access only; `o.name` on it is refused (section 16). |
| Q23 | `using` declarations | In the first version, with `Disposable` classes (section 14.4). |
| Q24 | Name and extension of the hub form | `BJS`, in files named `.bjs`. |
| Q25 | Spellings of the marks and of the hub's dynamic types | As written in section 6: `.@name`, `x!`, `x!num`, `for fresh`, `dyn(…)`, `dict{`, `@instanceof`, and the type names `dyn` and `dict`. |
| Q26 | Further class features in the first version | `readonly` fields, private `#` names, and abstract classes and members (section 14.5). Generic classes were not offered and stay out. |
| Q27 | `type` aliases of other types than records; a function type inside a function type | Both are hosted (sections 10.1 and 10.5). |
| Q28 | Where the two kinds of alias line stand | Every C# file gets the fixed line `namespace BabelJsProgram;`. The lines for `type` aliases stand in front of it and the generated lines behind it, so a generated alias can mention a `type` alias (section 10.1). |
| Q29 | Details of `using` | A resource of optional type is hosted in the first version. An explicit `x[Symbol.dispose]()` call stays allowed (section 14.4). |
| Q30 | Wording of the wiki's control documents | `docs/SCHEMA.md`, `docs/raw/README.md`, `docs/wiki/conventions.md` and `CLAUDE.md` say that the corpus has four bodies of research and that the fourth is dated 2026-12-26. |

Q16 to Q19 answer what earlier drafts of this document listed as open issues OI-7, OI-9, OI-3 and OI-10. Q20 to Q23 answer OI-15, OI-16, OI-4 and OI-8. Q24 to Q27 answer OI-1, OI-2, the rest of OI-3, and OI-5 with OI-6; Q29 answers OI-17.

## 3. What stays as it is

- **`JS-MIR`, the optimizer, the Z3 gate, the interpreter.** The lens is a source-level layer above them. Both origins lower through the existing pipeline.
- **C++20.** It keeps the sealed-footer lens (`BJR1`, `BJC1`) until a C++ respelling of the hub exists *(owner, Q4)*.
- **Optimized output.** The lens writes unoptimized, source-shaped C#. Code emitted from optimized `JS-MIR` is already irreversible today (`tier=verified-opt` cannot be reversed) and stays a separate, non-reversible output *(open, OI-12)*.
- **Core Principle 6.** Its wording changes only when Phase 7 is implemented and gated, so that `CLAUDE.md` never claims a gate that does not run. Section 22.3 proposes the text.

---

# Part II: The hub form

## 4. Three texts, two legs

```text
 typed JS (.js)  ◄──── erase ─────  BJS hub form (.bjs)  ───── respell ────►  C#-S (.cs)
                 ──── elaborate ──►                      ◄──── respell ─────
     leg E: needs types one way only                         leg R: needs no types either way
                                         │
                                         └─ lower ─► JS-MIR ─► interpreter, optimizer + Z3 gate, MIR-shaped C++20 / C#
```

`BJS` is JavaScript with everything written down that a statically typed target needs and JavaScript leaves implicit: types in a target-neutral vocabulary, the type of every literal, which member accesses are builtins, which loops need a fresh binding per iteration, where a tested optional is read. `C#-S` ("source-shaped C#") is the C# 13 dialect the lens reads and writes.

The hub earns its place three ways.

1. **It confines type-directed work to one direction of one leg.** `elaborate` needs the type checker. Its inverse, `erase`, deletes marks and respells tokens, so a checker that knows nothing about types can verify `erase(bjs) == js`. Both directions of leg R are local respellings. The isolated verifier can therefore recompute everything except `elaborate` (section 20).
2. **A second target is a second leg R.** A C++20 lens adds `BJS <=> C++-S` and no new type-directed code *(owner, Q4)*. That is why a builtin member is marked in the hub even where C# does not need the mark.
3. **One place for the rules.** The strict domain, the one-spelling rules and the lowering to `JS-MIR` are defined on the hub, so both origins meet the same checks.

The three sets of accepted texts are in bijection, and the composites the project already mandates follow from the legs:

```text
JS -> C# -> JS :  erase(respell⁻¹(respell(elaborate(js)))) == js          (bytes)
C# -> JS -> C# :  respell(elaborate(erase(respell⁻¹(cs)))) == cs          (bytes)
```

Core Principle 6 requires both composites, so `ZSG-1` gates them explicitly and not only the single legs.

## 5. Text model: tokens, gaps, slots, laws

A text is `[BOM] g0 t1 g1 t2 ... tn gn`. A **token** is an identifier, keyword, literal or punctuator. A **gap** is a maximal run of whitespace, line terminators and comments, possibly empty. A **rule** maps one token (or a fixed group of tokens) of one form to a **cluster** of the other: one or more tokens with fixed gaps between them. A **slot** is a gap position relative to a rule instance.

- A **free** slot is copied verbatim to its host slot in the other form.
- A **rigid** slot has fixed content in the form that owns it, usually empty or one space.

Four laws hold for each leg in each direction.

| Law | Statement |
|---|---|
| Token law | Every input token belongs to exactly one rule instance, and every output token is produced by exactly one rule instance. |
| Gap law | Emission moves text and does not print it: the k-th free gap of the output is a byte-for-byte copy of the k-th free gap of the input. |
| Rigid law | Every rigid slot of the output holds its fixed content. An input whose rigid slot holds anything else is outside the strict domain and is refused with its position. |
| Round-trip law | `erase ∘ elaborate`, `elaborate ∘ erase`, and both compositions of the two respellings are the identity on bytes over the accepted sets. |

These give the properties the gates test: comments are conserved in order, line structure is conserved up to the scaffold, and the output tokens are a function of the input tokens alone, so nothing can be smuggled through whitespace or comments.

**Why some slots are rigid.** There are two reasons.

1. *Counting.* A rule can be inverted only if both sides have the same number of free slots. JavaScript `let x: T = e` has four gap positions inside the declaration and C# `T x = e` has two, so two JavaScript positions must be rigid.
2. *Order.* The gap law pairs the k-th free gap with the k-th free gap, so no rule may let one gap overtake another. C# writes a return type in front of the name and the parameters, where JavaScript writes it behind them. A free gap next to the return type would have to jump over the gaps of the parameter list, so the gaps that touch the moved type are rigid on both sides. This is what keeps comments in order in every rule.

Following the sibling design, the gap between a C# type and the name it declares hosts the gap after the JavaScript colon (parameters, bindings, fields), and a form prescribes spacing only where the other language has no counterpart.

| Construct | JavaScript | `BJS` | C#-S | Rigid slots |
|---|---|---|---|---|
| Function header | `function⟨a⟩f⟨b⟩(…)∅:␣R⟨d⟩{` | `fn⟨a⟩f⟨b⟩(…)␣->␣R⟨d⟩{` | `static␣R'⟨a⟩f⟨b⟩(…)⟨d⟩{` | nothing before and one space after the return-type colon; one space on each side of `->`; one space after `static` |
| Parameter | `⟨p⟩x∅:⟨q⟩T⟨r⟩` | same | `⟨p⟩T'⟨q⟩x⟨r⟩` | nothing before the colon |
| Annotated binding | `let␣x∅:⟨q⟩T⟨r⟩=` | same | `T'⟨q⟩x⟨r⟩=` | one space after `let` / `const`; nothing before the colon |
| Unannotated binding | `let⟨a⟩x⟨r⟩=` | same | `var⟨a⟩x⟨r⟩=` | none |
| Arrow with return type | `(…)∅:␣R⟨d⟩=>` | `(…)␣->␣R⟨d⟩=>` | `R'␣(…)⟨d⟩=>` | as the function header; one space between the C# return type and `(` |
| Record field | `f∅:⟨q⟩T⟨r⟩,` | same | `public␣T'⟨q⟩f⟨r⟩;` | nothing before the colon |
| Record literal field | `f∅:⟨q⟩e` | same | `f␣=⟨q⟩e` | nothing before the colon |

`⟨x⟩` is a free slot, `∅` a rigid empty slot, `␣` a rigid single space, `T'` the C# spelling of `T`. Type atoms are rigid inside: each has one canonical spelling per form (section 6.1). Every synthetic C# cluster (`Js.I(`, `new JsArr<double> {`, `: JsRec`) is rigid inside.

A comment in the first stress file shows the effect: `function /* fn name next */ makeCounter(start: /* first */ number, …` becomes `static Func<double> /* fn name next */ makeCounter(double /* first */ start, …`. The comments keep their order, and the first still stands directly in front of the function name.

## 6. `BJS` vocabulary

### 6.1 Type atoms

| JavaScript (canonical spelling) | `BJS` | C#-S |
|---|---|---|
| `number` | `num` | `double` |
| `boolean` | `bool` | `bool` |
| `string` | `str` | `string` |
| `void` | `void` | `void` |
| `Array<T>` | `Array<T>` | `JsArr<T'>` |
| `() => R` | `() -> R` | `Func<R'>` (`Action` when `R` is `void`) |
| `(x: A, y: B) => R` | `(x: A, y: B) -> R` | generated alias `JsFn_x_y` *(owner, Q14)*, section 10.1 |
| `(f: (x: A) => R) => S` | `(f: (x: A) -> R) -> S` | generated alias `JsFn_f_x` *(owner, Q27)*, section 10.1 |
| record alias `P` | `P` | `P`, a `public sealed class P : JsRec` |
| `type` alias `N` of any other type *(owner, Q27)* | `N` | `N`, a `using` alias (section 10.5) |
| class `C` | `C` | `C` |
| interface `I` *(owner, Q18)* | `I` | `I` |
| `Disposable` *(owner, Q23)* | `Disposable` | `IDisposable` |
| `T \| undefined` | `T \| undefined` | `JsOptU<T'>` |
| `T \| null` | `T \| null` | `JsOptN<T'>` |
| `T \| null \| undefined` | `T \| null \| undefined` | `JsOpt<T'>` |
| `unknown` | `dyn` | `JsVal` |
| `Record<string, unknown>` | `dict` | `JsObj` |

The spellings `fn`, `->`, `num`, `bool`, `str` are *(owner, Q3)*. The JavaScript-side spellings `unknown` and `Record<string, unknown>` are *(owner, Q22)*. The hub spellings `dyn` and `dict` are *(owner, Q25)*, and so is the name of the hub form itself, `BJS` in `.bjs` files *(owner, Q24)*.

### 6.2 Token respellings between JavaScript and `BJS`

| JavaScript | `BJS` | Note |
|---|---|---|
| `function` | `fn` | declarations; methods, accessors and interface signatures gain `fn␣` in front of the member name |
| `:` before a return type | `->` | with the rigid slot change of section 5 |
| `=>` inside a function type | `->` | the arrow of an arrow function stays `=>` |
| `===`, `!==` | `==`, `!=` | the frontend already refuses loose equality |
| type names | section 6.1 | |

Every other token is identical in the two forms.

### 6.3 Elaboration marks

A mark is a `BJS` token with no JavaScript counterpart. `elaborate` inserts it from type or scope information, `erase` deletes it, and each mark is attached to a neighbouring token by a rigid slot, so inserting or deleting it changes no free gap.

| Mark | Meaning | Inserted when | C#-S image |
|---|---|---|---|
| `<T>[ … ]` | array literal with element type `T` | every array literal | `new JsArr<T'> { … }` |
| `P{ … }` | record literal of record type `P` | every record literal | `new P { … }` |
| `.@name` | builtin member | the member resolves to a builtin of an array or a string | builtin table: `@length` ↔ `length()`, `@push` ↔ `push` |
| `for fresh (` | the per-iteration binding of this loop is observable | a closure created in the body captures the loop variable | the `JsIt_` pattern, section 9 |
| `x!` | read of an optional after a presence test | the read is dominated by the test | `x.Value` |
| `x!num`, `x!str`, `x!bool`, `x!obj` | read of a `dyn` value after a `typeof` test | the read is dominated by the test | `x.Num`, `x.Str`, `x.Bool`, `x.Obj` |
| `x!C` | read of a class value after an `instanceof` test | the read is dominated by the test | `Js.As<C>(x)` |
| `dyn(e)` | injection into the dynamic tier | a static value flows into a `dyn` position | `Js.Dyn(e)` |
| `dict{ … }` | dynamic object literal | the literal has type `dict` | `new JsObj { … }` |
| `@instanceof` | class test on a `dyn` operand | the left operand has type `dyn` | `x.Is<C>()` |

The first four marks are exercised by the checked examples. The spellings of all marks are *(owner, Q25)*.

A mark never names a `type` alias. A literal mark spells the type the alias stands for, so `let o: Origin = { x: 3, y: 4 };` with `type Origin = Point;` is elaborated to `Point{ x: 3, y: 4 }` (section 10.5).

Marks are **claims, not trusted facts**. A `BJS` text that did not come from `elaborate` is type-checked with its marks as claims (a wrong `<str>[1, 2]` is a type error), and the round-trip law `elaborate(erase(b)) == b` rejects a text whose marks are missing or superfluous.

### 6.4 Identifiers in the hub

User identifiers are spelled as in JavaScript. A hub word is a keyword only where the reader of section 8.1 looks for it, so a JavaScript variable named `str`, `num` or `fn` needs no escape.

- `num`, `bool`, `str`, `dyn`, `dict` are keywords in type position, and `obj` after a narrowing `!`.
- `fn` is a keyword at the start of a statement in front of a name, and at the start of a class or interface member in front of a member name. `fresh` is one directly after `for`.
- `dyn` is a keyword directly in front of `(` where an operand starts. This is the one place where a hub word and a JavaScript identifier collide: the call `dyn(41)` of a user function named `dyn` is the hub text of the injection mark, and `erase` turns it into `41` (theorem `h01_dyn_collision`, section 23.5). The strict domain therefore refuses a variable, a parameter or a function named `dyn` (section 11). A *member* named `dyn` is unaffected: a name after `.` is never read as a mark.
- `using` is a keyword only where JavaScript reads it as one: at the start of a statement, with a name after it on the same line.

A user *type* whose name is `num`, `bool`, `str`, `dyn`, `dict` or `obj`, or one of these followed by underscores, takes one more underscore in the hub *(default)*: `class num` is `class num_`. `obj` belongs to the set because `x!obj` is the narrowing tag of an object value, and a class of that name would give `x!obj` a second meaning. The rule applies in type position only: the declared name, annotations, `extends` and `implements`, the name after `new` and after `instanceof`.

## 7. Worked example

Sample 03 in the three forms. The files are `sources/samples/03_closures_counter.js`, `phase7-ir-lens/samples/03_closures_counter.bjs` and `.cs`; the listings show the first twelve lines of the JavaScript and the lines that correspond to them.

```js
// Sample 03: First-class closures with mutable captured cells & immutable captures
function makeCounter(start: number, step: number): () => number {
    let count: number = start;
    return (): number => {
        count = count + step;
        return count;
    };
}

function makeAdder(offset: number): (x: number) => number {
    return (x: number): number => x + offset;
}
```

```text
// Sample 03: First-class closures with mutable captured cells & immutable captures
fn makeCounter(start: num, step: num) -> () -> num {
    let count: num = start;
    return () -> num => {
        count = count + step;
        return count;
    };
}

fn makeAdder(offset: num) -> (x: num) -> num {
    return (x: num) -> num => x + offset;
}
```

```csharp
namespace BabelJsProgram;
using JsFn_x = System.Func<double, double>;
static partial class Program {
// Sample 03: First-class closures with mutable captured cells & immutable captures
static Func<double> makeCounter(double start, double step) {
    double count = start;
    return double () => {
        count = count + step;
        return count;
    };
}

static JsFn_x makeAdder(double offset) {
    return double (double x) => x + offset;
}
```

Records, array literals, builtin members and bit operations, from samples 05, 06 and 08:

| JavaScript | `BJS` | C#-S |
|---|---|---|
| `type Point = { x: number, y: number };` | `type Point = { x: num, y: num };` | `public sealed class Point : JsRec { public double x; public double y; };` |
| `let p: Point = { x: 3, y: 4 };` | `let p: Point = Point{ x: 3, y: 4 };` | `Point p = new Point { x = 3d, y = 4d };` |
| `let data: Array<number> = [42, 7, 19, 3, 88, 15];` | `let data: Array<num> = <num>[42, 7, 19, 3, 88, 15];` | `JsArr<double> data = new JsArr<double> {42d, 7d, 19d, 3d, 88d, 15d};` |
| `let hi: number = arr.length - 1;` | `let hi: num = arr.@length - 1;` | `double hi = arr.length() - 1d;` |
| `data.push(25);` | `data.@push(25);` | `data.push(25d);` |
| `if (v === target) {` | `if (v == target) {` | `if (v == target) {` |
| `return (x << r) \| (x >>> (32 - r));` | `return (x << r) \| (x >>> (32 - r));` | `return Js.I((Js.I(x) << r)) \| (Js.I(x) >>> (32d - r));` |

---

# Part III: The lens

## 8. Leg E: `JS <=> BJS`

`elaborate` parses and type-checks the JavaScript, then rewrites tokens in place: the respellings of section 6.2 and the marks of section 6.3. It never reprints an expression. `erase` is its inverse and uses no types: delete the marks, undo the respellings.

Five kinds of mark come from analysis; everything else is token respelling.

| Mark | Analysis that produces it |
|---|---|
| literal marks | the expected type of the literal, or the type inferred from its elements; an empty array literal or a record literal with no expected type is refused |
| builtin-member marks | the type of the receiver: `r.length` on a record with a field `length` stays unmarked |
| `for fresh` | scope analysis: a closure created in the loop body captures the loop variable |
| narrowing marks | flow analysis: the read is dominated by a test of the same local, with no assignment and no capturing closure in between |
| `dyn(…)`, `dict{`, `@instanceof` | the static types on both sides of a tier crossing |

`override` is not inferred. The JavaScript source must write it (TypeScript's `override` modifier), the checker verifies it, and the lens maps it token for token (section 14). `static`, `get`, `set`, `interface` and `implements` are ordinary tokens in the same way: the source writes them, and the class features of Q18 add no mark. Neither do `using` and `[Symbol.dispose]` *(owner, Q23)*, nor `readonly`, `abstract` and private names *(owner, Q26)*. The scaffold of the C# file is not an input of `elaborate` either: `respell` computes its alias lines from the function-type atoms and the `type` declarations of the hub text.

### 8.1 How a hub text is read without types

`erase` is the definition of how a hub text relates to a JavaScript text, so it has to be exact. It is not a token-by-token substitution: `->` stands for a return-type colon in one place and for the arrow of a function type in another, `fn` is a keyword, a member marker or a plain name, and `Point{` is a literal mark in an expression and a type in front of a body in `fn f() -> Point{`. The reader below decides each case from syntax alone. It is the function `scan` of the Lean model `phase7-ir-lens/lean/JsBjsLens.lean`; section 23.5 says what was proved about it and what it was run on.

**Lexemes.** Both texts are cut by one lexer into whitespace runs, line terminators, line comments, block comments, words, numbers, strings and punctuators. A byte order mark is a lexeme of its own and may only come first. The punctuators of more than one character are `===`, `!==`, `<<=`, `==`, `!=`, `=>`, `->`, `<<`, `<=`, `++`, `--`, `&&` and `||`, longest first. `>` is always one lexeme, so that a type may end in `>>` and a type may be followed directly by `=` or `=>`. A word starts with a letter, `_`, `$`, `#` or a byte above 127. These lexemes are finer than ECMAScript tokens in places (`>>>` is three lexemes) and coarser in none that a rule touches.

**The reader** walks the lexemes once. It keeps a stack of the open brackets with the kind of each (parameter list, grouping or call, control head, `dyn(` mark, block, class body, record type, record literal, square bracket) and a few facts about the last two tokens. Its answer is an edit script: keep, delete or insert, one entry per lexeme.

| Hub lexemes | Read as | Where | Edit |
|---|---|---|---|
| `fn`, a gap, a name | function declaration | at the start of a statement, at top level or in a block | `fn` becomes `function` |
| `fn␣` and a member name or `[` | member marker | at the start of a class or interface member, after its modifiers | deleted with its space |
| `)␣->␣T` | return type | the `)` closes a parameter list | the first space and `->` become `:`; `T` is respelled |
| `(…)␣->␣T` | function type | inside a type atom | `->` becomes `=>` |
| a word | type name | in type position: after an annotation colon, in a return type, in a `type` declaration, in a class header, after `new` and after `instanceof` | section 6.1, and the underscore rule of section 6.4 |
| `==`, `!=` | equality | everywhere | `===`, `!==` |
| `<T>[` | array literal mark | where an operand starts | `<T>` deleted |
| a word and `{` | record or dynamic object literal mark | where an operand starts, but not at the start of a statement and not after `=>` | the word deleted |
| `dyn(` … `)` | injection mark | where an operand starts | `dyn(` and its `)` deleted |
| a word, `!`, optionally a word | narrowing mark | the first word is not a keyword | `!` and the tag deleted |
| `@` and a word | builtin member, `@instanceof` | after `.`, or in front of `instanceof` | `@` deleted |
| `for␣fresh`, a gap, `(` | fresh loop | | the space and `fresh` deleted |

- *A parameter list* is the `(` after `fn name`, after `constructor`, and a `(` where an operand starts whose matching `)` is followed by `␣->␣`: every arrow function of the strict domain writes its return type.
- *An annotation colon* is a `:` directly inside a parameter list, a record type or a class body outside an initializer, and the `:` after the name of a `let`, `const` or `using` binding. A type atom follows, in its one spelling. Every other `:` is kept as it is.
- *A member name* is the word after `.`, after `.@` and after the member marker, and the key of a record literal. It is never read as a keyword or as a mark, so `o.dyn(1)`, `o.fn` and `{ type: 1 }` are ordinary.
- *An operand starts* after an operator, an opening bracket, a comma, a keyword such as `return`, the `)` of a control head, and the `}` of a block. It does not start after a name, a literal, the `)` of a call or grouping, `]`, or the `}` of a record literal.

The reader refuses a text with a JavaScript spelling the hub respells (`function`, `===`, `!==`, `number`, a `:` after a parameter list), a literal bracket without its mark, a rigid slot that holds anything but its fixed content, a type atom followed by a token that cannot follow it, `->` or `@` anywhere else, and unbalanced brackets.

**Three checks stand between the reader and the result**, and they are what the conservation laws of section 5 rest on, whatever the reader does (theorems T05 to T07 hold for every reader):

1. *reads*: the script reads exactly the lexemes of the hub text;
2. *edits*: it inserts and deletes nothing but words and punctuators without a line terminator, and single spaces, so a comment, a line terminator, a string or a number can only be kept;
3. *relex*: the text it writes lexes into exactly the lexemes it wrote, so no two tokens fuse on the JavaScript side.

The same reader is the hub's own first step: the meaning of a hub text is the meaning the frontend gives its erasure, with the marks as claims that the type checker verifies. Leg R reads the hub with the same lexer and the same bracket kinds.

### 8.2 Token fusion

`elaborate` inserts a mark next to a token and copies the gap between them, which may be empty. The hub text must still be cut into the lexemes that were meant. Three insertions can fuse with a neighbour, and in each the reader then sees something else and refuses (theorems `h02` to `h04`):

| JavaScript | Hub text by the rules | What the lexer sees |
|---|---|---|
| `a<[1, 2].length` | `a<<num>[1, 2].@length` | `<<`, a shift |
| `return{ x: 1 }`, `return(v)` where the operand is injected into the dynamic tier | `returnPoint{ x: 1 }`, `returndyn((v))` | one word |
| `x===y` where `x` is a narrowed read | `x!==y` | `!==`, which the hub does not have |

The strict domain refuses these three spellings on the JavaScript side (section 11). One space resolves each, and `normalize` adds it. No other insertion and no respelling of section 6.2 can fuse: a mark that starts or ends with a punctuator meets no punctuator it could extend, the respelled words stay words, and the slots around `->` are rigid spaces. Should a case have been overlooked, the gate `erase(elaborate(js)) == js` refuses it, because `erase` reads the bytes and not the tokens that were meant.

## 9. Leg R: `BJS <=> C#-S`

Both directions are local: they need a parse (to find operand extents and statement kinds) and no types. The *Status* column says how far each rule has been exercised: **V** = applied in both directions by the transcription scripts to the checked examples, and the resulting C# compiled and run; **C** = written by hand, compiled and run; **D** = designed only.

| Form | `BJS` | C#-S | Status |
|---|---|---|---|
| Function | `fn f(a: num) -> num {` | `static double f(double a) {` | V |
| Annotated binding | `let x: num = e;` | `double x = e;` | V |
| Unannotated binding | `let x = e;` | `var x = e;` | C |
| Constant binding | `const k: num = e;` | `double k = Js.Const(e);` | C |
| Number | `1e3`, `0.5`, `12345678901234567890` | the same lexeme followed by `d` | V |
| Number beyond the double range | `1e999` | `Js.Num("1e999")` | C |
| String in the common escape subset | `"a\n\u0041"` | the same lexeme | V (with escapes: C) |
| Any other string | `'it\'s'`, `"\x41"`, `"\u{42}"` | `Js.Str(@"…")` carrying the JavaScript lexeme, quotes included | C |
| Equality | `==`, `!=` | `==`, `!=` | V (`!=`: C) |
| Arithmetic, comparison, logic, ternary, unary `-` and `!` | unchanged | unchanged | V (`>=`, `\|\|`, unary `!`: C) |
| Bitwise and shift | `L op R` | `Js.I(L) op R` | V |
| Bitwise not | `~x` | `~Js.I(x)` | C |
| Array type, literal, index | `Array<num>`, `<num>[a, b]`, `a[i]` | `JsArr<double>`, `new JsArr<double> {a, b}`, `a[i]` | V |
| Builtin members | `a.@push(v)`, `x.@length` | `a.push(v)`, `x.length()` | V |
| Record alias, literal, field | section 7 | section 7 | V |
| Arrow with return type | `(x: num) -> num => e` | `double (double x) => e` | V |
| Immediately invoked arrow | `(arrow)(args)` | `Js.Fn(arrow)(args)` | C |
| Loop with observable per-iteration binding | `for fresh (let i: num = 0; i < n; i = i + 1) {` … `}` | `for (double JsIt_i = 0d; JsIt_i < n; JsIt_i = JsIt_i + 1d) { double i = JsIt_i; try {` … `} finally { JsIt_i = i; } }` | C |
| Expression statement that is not a call or an assignment | `e;` | `Js.Eval(e);` | C |
| Console output, global constants | `console.log(e)`, `undefined`, `NaN`, `Infinity` | unchanged | V, C |
| `null` | `null` | `Js.Null` | C |
| Function-type alias | `(x: num) -> num` | `JsFn_x` plus one scaffold line | V |
| Function type inside a function type *(owner, Q27)* | `(g: (x: num) -> num) -> num` | `JsFn_g_x` plus one scaffold line | C |
| `type` alias *(owner, Q27)* | `type Meters = num;` | `interface JsT_Meters : JsAlias<double> { };` plus one scaffold line (section 10.5) | C |
| Class, fields, constructor, methods | section 14 | section 14 | C |
| Interfaces, static members, accessors *(owner, Q18)* | section 14 | section 14 | C |
| `readonly` fields, private names, abstract classes *(owner, Q26)* | section 14.5 | section 14.5 | C |
| `using` declaration *(owner, Q23, Q29)* | `using r: Res = e;`, `using r = e;`, `using r: Res \| null = e;` | `using Res r = e;`, `using var r = e;`, `using JsOptN<Res> r = e;` | C |
| `Disposable` classes, the dispose member | section 14.4 | section 14.4 | C |
| Optionals | section 15 | section 15 | C |
| Dynamic tier | section 16 | section 16 | C |
| Identifier map | `class`, `length` (user), `a$b`, `#count` | `@class`, `length_`, `aZ24b`, `Z23count` | C |

Section 5 gives the slot assignment of the rules marked V. For the rules marked C and D this document fixes the tokens and shows one instance each; their slot assignments follow the two principles of section 5 (equal counts, no overtaking) and are written out in phases 7.1, 7.2 and 7.6. Where JavaScript needs white space around a keyword operator (`in`, `delete`, `typeof`, `instanceof`) and the C# cluster has punctuation instead, the JavaScript slot next to the keyword is rigid.

Notes on four rules.

- **Bit operations.** The operator token and both operand gaps stay where they are; only the left operand is wrapped. `JsBits`, the type of `Js.I(x)`, overloads `| & ^ << >> >>>` and `~` with ECMAScript `ToInt32` / `ToUint32` semantics and returns `double`, so no C# integer type ever appears in user expressions.
- **Per-iteration bindings.** JavaScript `for (let i …)` creates a fresh `i` for each iteration; C# `for` shares one. The cluster copies the carrier `JsIt_i` into a fresh `i` at the top of the body and copies it back in `finally`, which also covers `continue`. Inside the loop header, `i` is respelled `JsIt_i`. A plain C# `for` is used when no closure captures the variable, because the difference is then unobservable.
- **Builtin members.** `@length` is a method in C#-S because C# 13 has no extension properties and `string.Length` is an `int`. A user member named `length` or `push` is respelled by the identifier map (`length_`), so C# to hub needs no types.
- **Constant bindings.** C# has no immutable local for run-time values, so the `const` keyword is carried by a wrapper around the initializer.

## 10. Scaffold, prelude, names, literals

### 10.1 Scaffold

```text
C#-S file       :=  [BOM]  type-alias-line*  "namespace BabelJsProgram;" EOL  fn-alias-line*
                    "static partial class Program {" EOL  mapped-text  close
type-alias-line :=  "using " name " = " target ";" EOL
fn-alias-line   :=  "using " alias " = System." ("Func" | "Action") "<" … ">;" EOL
close           :=  "}" EOL        if the mapped text ends with a line terminator
                 |  EOL "}"        otherwise
```

- `EOL` is the first line terminator of the mapped text (`\n` if it has none). The BOM, if any, moves from the first byte of the JavaScript to the first byte of the C#.
- The mapped text is the JavaScript text, token-mapped, line for line. The C# file has exactly `K + 1` more lines than the JavaScript, where `K` is the number of scaffold lines before the mapped text. `K` is at least 2.
- The lens writes **no comment and no banner**, so the comment-conservation gate needs no exemption. A future incompatible dialect must change a live scaffold token (the namespace name is the natural one), never a comment *(default; open, OI-11)*.
- **The namespace line** *(owner, Q28)* is written in every file, whether or not the file has aliases, so that there is one prelude and one scaffold shape. It exists because a C# `using` alias sees the aliases of an enclosing scope and not those of its own (CS0246, H22). The lines for `type` aliases stand at file level, the namespace opens, and the generated lines stand inside it. A generated alias can then mention a `type` alias, and no line at file level has to mention a generated alias, because every target there is written out.
- **Lines for function types** *(owner, Q14, Q27)*. One line per distinct function type that has a parameter, in the order in which the aliases first occur in the mapped C# text. The alias is `JsFn` followed by `_name` for each parameter name; an underscore inside a name is written `Z5f`; a second signature with the same names takes the suffix `__2`, a third `__3`.
  - *A function type inside a function type.* The alias lists the parameter names of every function type inside it in pre-order: the outer type first, then the types inside it from left to right. `(f: (x: number) => number) => number` is `JsFn_f_x`. Reading the C# back, the names are dealt out in the same order to the `Func` and `Action` nodes of the target, each taking as many names as it has parameters, so the alias needs no separator between the levels.
  - *The target* names every type in full (`System.Func`, `BabelJs.JsArr`, `BabelJsProgram.Program.Point`). A function type inside it is written out, because a generated alias cannot mention another generated alias. A `type` alias is kept by name, because `(m: Meters) -> Meters` and `(m: num) -> num` are different hub texts: `using JsFn_m = System.Func<Meters, Meters>;`.
- **Lines for `type` aliases** *(owner, Q27)*. One line per alias declaration, in the order of the declarations. Section 10.5 gives the rule.

### 10.2 Runtime prelude

The second half of `partial class Program` (`Main`, which prints the `__RETURN__:` line in the format the current emitters use) and the namespace `BabelJs` live in one constant file, `BabelJs.Runtime.cs`, compiled next to the lens output. That half of `Program` stands in the namespace `BabelJsProgram`, the one the scaffold opens. The file supplies `global using System;`, `global using BabelJs;` and `global using static BabelJs.JsGlobals;`. The verifier pins the file by hash. The prototype in `phase7-ir-lens/runtime/` defines `JsArr<T>`, `JsRec`, `JsAlias<T>` (the empty interface behind the carriers of section 10.5), `JsBits`, `JsOptU<T>` / `JsOptN<T>` / `JsOpt<T>` (each implements `IDisposable` and passes disposal on to a present value, section 14.4), `JsVal`, `JsObj`, `Js` (`I`, `Fn`, `Const`, `Eval`, `Dyn`, `TypeOf`, `In`, `Delete`, `As`, `Num`, `Str`, `Trap`, `FmtNum`) and `JsGlobals` (`undefined`, `NaN`, `Infinity`, `console`, `JsObject`).

One invariant makes `var` and overload resolution safe: **no expression of C#-S has a static type outside the image of a hub type.** Every prelude member returns `double`, `bool`, `string`, a `Js*` type, a user type or a delegate; `JsBits` exists only as the left operand of an operator that returns `double`.

### 10.3 Identifier map (hub ↔ C#)

The map is lexical, total on the frontend's identifier alphabet (`[A-Za-z0-9_$]`) and injective. Rules apply in this order.

1. `$` ↔ `Z24`. A source `Z` that is followed by two hexadecimal digits ↔ `Z5a` followed by those digits. The `#` of a private name ↔ `Z23`, so `#count` ↔ `Z23count` *(owner, Q26)*. Any other `Zhh` in C# is outside the image.
2. A C# keyword, reserved or contextual ↔ the same word with `@` in front (`class` ↔ `@class`, `value` ↔ `@value`). The list is that of C# 13 plus `field`, which C# 14 reads as a keyword inside an accessor. The rule has no exception for accessors: the parameter of a setter is written `@value` in its body, and the compiler binds that to the setter's implicit parameter (class-feature example, section 23).
3. A name in the reserved family `Js`, `Js[A-Z_]…`, or in the bare list (`Program`, `BabelJsProgram`, `Main`, `Func`, `Action`, `System`, `BabelJs`, `IDisposable`, `Dispose`, `length`, `push`) ↔ the same name with one more trailing underscore. The rule is closed under trailing underscores (`length_` ↔ `length__`), which keeps it injective.
4. The global `Object` ↔ `JsObject`, and the builtin interface `Disposable` ↔ `IDisposable`. Declaring an identifier named like a builtin (`console`, `undefined`, `NaN`, `Infinity`, `Object`, `Symbol`, `Disposable`) is refused, so the respelling cannot collide.

Rules 2 and 3 do not apply to a private name: its `Z23` prefix already takes it out of every reserved set (`#class` ↔ `Z23class`, `#length` ↔ `Z23length`). The names the lens generates stay clear of rule 3 because they never end in an underscore: in `JsFn_…` and `JsT_…` an underscore of the source name is written `Z5f`, while a user name of the reserved family always ends in one.

The verifier re-implements the map independently, as it does today for `sanitize_ident`.

### 10.4 Literals

- **Numbers.** The frontend's numeric lexemes are `digits [. digits] [e|E [+|-] digits]` with no leading zeros, hexadecimal or separators, so the lexeme plus `d` is always a C# real literal. C# rejects a decimal literal beyond the `double` range where JavaScript yields `Infinity`; that lexeme is carried by `Js.Num("…")`. Lexemes below the range round to zero or to a subnormal in both languages.
- **Strings.** The lexeme is shared when it is double-quoted and uses only raw characters and escapes that mean the same in both languages: `\' \" \\ \0 \b \f \n \r \t \v \uXXXX`. Every other lexeme (single quotes, `\xHH`, `\u{…}`, line continuations, identity escapes, raw U+0085 / U+2028 / U+2029) is carried whole by `Js.Str(@"…")` and decoded by the prelude. Identity escapes are never passed through: `"\a"` and `"\e"` are the letters `a` and `e` in JavaScript and control characters in C# 13.
- **Canonical form.** The carried form is used only when the shared form is unavailable. A C# text that carries a lexeme it could have shared is outside the image and fails the round-trip law.

### 10.5 `type` aliases

*(owner, Q27, Q28)* `type P = { … };` declares a record, as before. Every other `type N = T;` is an alias: `N` and `T` are one type in JavaScript, in the hub and in C#, where a `using` alias is an exact synonym of its target. Today's frontend already accepts such declarations (section 23.4).

| JavaScript | `BJS` | C#-S, where the JavaScript declares it | C#-S, scaffold line |
|---|---|---|---|
| `type Meters = number;` | `type Meters = num;` | `interface JsT_Meters : JsAlias<double> { };` | `using Meters = double;` |
| `type Km = Meters;` | unchanged | `interface JsT_Km : JsAlias<Meters> { };` | `using Km = double;` |
| `type Origin = Point;` | unchanged | `interface JsT_Origin : JsAlias<Point> { };` | `using Origin = BabelJsProgram.Program.Point;` |
| `type Pred = (x: number) => boolean;` | `type Pred = (x: num) -> bool;` | `interface JsT_Pred : JsAlias<JsFn_x> { };` | `using Pred = System.Func<double, bool>;` |
| `type Nums = Array<number>;` | `type Nums = Array<num>;` | `interface JsT_Nums : JsAlias<JsArr<double>> { };` | `using Nums = BabelJs.JsArr<double>;` |
| `function twice(m: Meters): Meters {` | `fn twice(m: Meters) -> Meters {` | `static Meters twice(Meters m) {` | |
| `let o: Origin = { x: 3, y: 4 };` | `let o: Origin = Point{ x: 3, y: 4 };` | `Origin o = new Point { x = 3d, y = 4d };` | |

The slots of the declaration, in the notation of section 5: `type⟨a⟩N⟨b⟩=⟨c⟩T⟨d⟩;` ↔ `interface⟨a⟩JsT_N⟨b⟩:⟨c⟩JsAlias<T'>␣{␣}⟨d⟩;`. All four gaps are free and keep their order, and the semicolon stays, as it does behind a record.

- **Two places.** C# accepts a `using` alias in front of the declarations of a file or of a namespace and nowhere else (H48), so it cannot stand where the JavaScript declares the alias. The declaration is therefore written twice. In place stands a *carrier*: an empty interface that holds the tokens and the gaps of the declaration, so comments and lines are conserved without an exception. In the scaffold stands the alias the compiler uses. The carrier is never used as a type.
- **The scaffold line is derived, not free.** Its name is the alias name under the identifier map. Its target is the type the alias stands for, with every alias in it replaced by what that alias stands for, and every type named in full. The replacement is forced: aliases of one scope cannot mention one another (H22). Reading the C# back, the lens computes the lines again from the carriers and refuses a file whose lines differ (`ZF10`).
- **The carrier keeps what was written.** `JsAlias<Meters>` for `type Km = Meters;` is how the hub text gets `Meters` back, although the compiler sees `double` in the scaffold line.
- **The carrier name** is `JsT_` followed by the alias name, with an underscore written `Z5f` as in the generated function-type aliases (section 10.3).
- **Marks never name an alias.** A literal mark spells the type the alias stands for (last row of the table). A C# text that writes `new Origin {` is outside the image, which keeps one spelling per meaning.
- **An alias may share its name with a function**, because both languages look types and values up separately (H49). It may not share it with a record, a class, an interface or another alias.
- **What an alias cannot be** *(default)*: generic (`type Box<T> = …`), defined through itself, or declared anywhere but at top level. The base of a marked type is not itself marked, directly or through an alias: with `type Maybe = number | undefined;`, the type `Maybe | null` would be an optional of an optional in C# while JavaScript flattens the union (H57). `Maybe` on its own is hosted and behaves as the optional it names (H59).

## 11. Strict domain

The strict domain is the set of JavaScript programs the lens accepts. A program outside it is refused with the position of the first offending token *(owner, Q1, Q9)*. The causes fall into three groups.

**One spelling per meaning.** Two JavaScript spellings that would produce the same C# cannot both be accepted.

| Rule | Refused spelling |
|---|---|
| Return types are written, on functions, methods and arrows | `function f(a: number) {`, `(x: number) => x + 1` |
| Types have one spelling | `number[]`; spaces or parentheses inside a type atom; union members in another order than `T \| null \| undefined` |
| Record types are declared, comma-separated, with no separator after the last field | an inline record type; `;` or a line break as separator; `{ x: number, }` |
| A `type` alias stands at top level, has no type parameters and is not defined through itself | `type Box<T> = Array<T>;`, `type L = Array<L>;` (section 10.5) |
| A literal mark names the record or the element type, never an alias of it | C# `new Origin { … }` where `Origin` is an alias of `Point` |
| Rigid slots | `let  x: number`, `x : number`, `f() : number`, `f():number`, `f(): /* c */ number`, `{ x : 1 }`, `get area ()`, `set side( value: number )`, `using  r`, `[ Symbol.dispose ]` |
| Function-type parameters are named | `(number) => number` |
| `override` is written exactly on overriding methods and accessors, on both accessors of an overriding pair, and on every implementation of an abstract member | a missing or a superfluous `override` |
| Member modifiers have one order and one set of combinations: `static`, `override`, `abstract`, `readonly`, `static readonly` | `readonly static`; `abstract override`; the TypeScript keywords `public`, `protected` and `private` |
| `extends` names a class and `implements` names interfaces | `class A implements SomeClass` (TypeScript accepts it); `class A extends SomeInterface` |
| A class that declares `[Symbol.dispose]` reaches `Disposable` by name | a dispose method in a class that neither implements `Disposable` nor inherits it (TypeScript accepts it by shape) |
| Keys of a dynamic object literal | a quoted key that is an identifier (`{ "a": 1 }`), a numeric key |
| No trailing comma in parameter and argument lists | `f(a, b,)`. A trailing comma in an array or record literal is hosted, because C# initializers allow one |
| Commas are present | `f(a b)`, `[1 2]`: accepted by today's parser, a frontend defect *(owner, Q15)* |

**The hub cannot host it.** Each row is backed by a theorem about the reader of section 8.1 (section 23.5).

| Refused in JavaScript | Why |
|---|---|
| A variable, a parameter or a function named `dyn` | its call `dyn(…)` is the hub text of the injection mark, and `erase` would delete it (`h01_dyn_collision`) |
| `<` directly in front of an array literal: `a<[1, 2].length` | the mark fuses with it into `<<` (`h02_fusion_shift`) |
| A keyword directly in front of a record literal, of a dynamic object literal, or of an operand that is injected into the dynamic tier: `return{ x: 1 }`, `return(v)` | the mark fuses with the keyword into one word (`h04_fusion_keyword`) |
| A narrowed read directly in front of `===`: `x===y` | the mark fuses with `==` into `!==` (`h03_fusion_narrow_equal`) |
| A type named `number`, `boolean`, `string`, `unknown`, `Record` or `Array` | each has a hub spelling of its own; TypeScript refuses most of them as well |

**C# cannot host it.** Each row is backed by a compiler diagnostic or an observed behaviour (section 23.3).

| Refused in JavaScript | Why |
|---|---|
| An inner block that redeclares a name of an enclosing block, or an outer redeclaration after an inner block used the name | CS0136 |
| `f(a < b, c > (d))` and similar argument lists | C# reads a generic method call: CS0307 / CS0118 |
| A record or class with the name of a top-level function | one member namespace: CS0102 |
| A class member named like its class | CS0542 |
| Two members of one class with one name, a static and an instance member included (a getter and its setter count as one member) | CS0102; in JavaScript a static and an instance member live on different objects |
| A getter and a setter of one property that are not adjacent, or that differ in type, in `static` or in `override` | C# declares a property once, with one type: CS0102 for a second declaration |
| A setter parameter with another name than `value` | C# names it `value` and has no place for another name *(owner, Q21)* |
| `using` in the head of a `for` | C# has no such form (CS1525). JavaScript disposes that resource once, after the whole loop |
| A `using` binding whose type does not reach `Disposable`, or is `dyn` | CS1674 for a plain type. JavaScript looks the method up when the declaration runs. For an optional type the C# compiler accepts any base type (H56), so here the hub type checker is the only guard |
| A marked type whose base is itself marked, directly or through an alias | C# would nest the wrappers, and no conversion reaches the nested type (CS0029, H57); JavaScript flattens the union |
| `abstract` on a member with a private name; a private name used outside the class body that declares it | CS0621 (H55); CS0122 (H54). The second is an early error in ECMA-262 as well |
| A `readonly` field assigned anywhere but in its initializer or directly in a constructor of its class: in a method, in a closure inside the constructor, in a derived class | CS0191 (H50) |
| `new` of an abstract class; an abstract member in a class that is not abstract; a class that is not abstract and leaves an inherited abstract member unimplemented | CS0144, CS0513, CS0534 (H51 to H53) |
| A `[Symbol.dispose]` member that is not an instance method without parameters returning `void` | `IDisposable.Dispose` has one signature: CS0738 |
| A property signature in an interface (`name: string;`); a field offered for an accessor signature | a C# interface declares no field (CS0525), and a field does not implement an interface property (CS0535) |
| An override that adds an accessor its base property lacks | CS0546 |
| An interface that receives one member name from two interfaces | a call through it is ambiguous: CS0121 |
| An interface that repeats a member it inherits | it builds and behaves the same, but C# reports the repeat as hiding (warning CS0108); refused so that the lens image stays free of warnings |
| A class used where an interface is expected that it does not reach through `implements` | C# interfaces are nominal (CS1503); TypeScript compares shapes |
| An `Array<Dog>` used as an `Array<Animal>` or as an array of an interface type | `JsArr<T>` is invariant: CS0029 |
| `this` or `super` in a static method | C# has neither there: CS0026 |
| A `for fresh` loop without a braced body, or with a closure over the loop variable in its test or update | the cluster needs the braces; the pattern models closures created in the body only |
| U+0085 in a `//` comment | C# ends the line comment there and compiles what follows |
| A hashbang line | the scaffold lines come first, and C# has no such line elsewhere |
| U+FEFF after the first byte | refused as a precaution; the two lexers were not compared on it |
| A function type with more than 16 parameters | no `Func` type |
| An unannotated binding whose initializer has no C# natural type | `let x = c ? 1 : undefined;`, `let xs = [];` |

**The meaning would change.**

| Refused in JavaScript | Why |
|---|---|
| Using a record of one alias where another alias with the same fields is expected | C# classes are nominal, and so are named records in today's frontend, which already refuses this (section 23.4) |
| In a constructor: `super(…)` not first; `this` used for anything but assigning a field, or reading one once every field of the class is assigned (so no method call, no accessor, no passing or capturing of `this`); a field left without initializer and without an assignment on some path; a non-literal field initializer | C# runs field initializers before the base constructor, JavaScript after it. A method called from a base constructor sees the derived fields initialized in C# and undefined in JavaScript |
| A member that redeclares a name of a base class without `override` | C# keeps two members, JavaScript one property of the instance |
| An override that drops an accessor its base property has | C# keeps the base accessor; in JavaScript the derived accessor property hides the whole base property |
| A static member reached through a derived class, through an instance, or unqualified | JavaScript gives each class its own properties, so `B.n = 5` leaves `A.n` alone; C# has one field |
| A static field without an initializer or with a non-literal one; a `static` block | JavaScript runs static initializers when the class definition is evaluated, C# at some point before the first use |
| A class that appears before the class it extends | JavaScript evaluates `extends` when it reaches the declaration and throws; C# does not care about order |
| An instance method used as a value (`const f = o.m`), `this` outside a method | no unbound `this` in the static tier. A static method may be used as a value, like a top-level function |
| Reading an optional or a `dyn` value without a dominating test | rule A, section 15 |
| `WeakRef`, `FinalizationRegistry` (already refused) | they would make lifetime observable, section 18 |
| `throw`, `try`, `catch`, `finally` (already refused) | with `using` in the language this refusal carries weight: when a disposer fails while another error is pending, JavaScript keeps both in a `SuppressedError` and C# replaces the earlier one (section 14.4) |
| Assigning to a `using` binding | it is constant in both languages (CS1656) |
| `Symbol` anywhere but in the member name `[Symbol.dispose]`; `await using`; `DisposableStack`; the test `#name in o` | not in the subset |

**The `normalize` command** *(owner, Q9)* rewrites a refused program into the strict domain where a rewrite exists (adds return types and braces, respells types, removes rigid-slot spacing, parenthesizes an ambiguous comparison, renames a shadowing local, renames a setter parameter to `value`). It is a separate command, its output is a different file, and its receipt records `strict_source_byte_identical: false`. It never runs implicitly.

## 12. Semantic obligations of the respelling

Byte identity says the texts correspond. It does not say the C# compiler gives the C#-S text the meaning `JS-MIR` gives the JavaScript. That is a separate obligation per rule.

| Rule | Obligation | Discharged by |
|---|---|---|
| Arithmetic, comparison, `%`, division by zero | C# `double` operators equal the `JS-MIR` operators, including `-0.0` and `NaN` | existing `Z3_T*` theorems; differential execution |
| Numbers | lexeme + `d` denotes the same binary64 as the frontend's parser | differential fuzzing of lexemes; both parsers are documented as correctly rounded |
| `Js.I(L) op R`, `~Js.I(x)` | `JsBits` operators equal ECMAScript `ToInt32` / `ToUint32` operators | the existing bit-precise theorems, re-targeted at the prelude |
| `Js.Str`, `Js.Num` | the decoders equal the frontend's literal semantics | Lean model plus live differential bridge |
| `==` | reference equality on records and classes, ordinal equality on strings, IEEE equality on numbers | the invariant of section 10.2; differential execution |
| `for fresh` | the copy-in / copy-out pattern equals the per-iteration environment of ECMA-262 for closures created in the body | Z3 bounded loop theorem; twin probe |
| Evaluation order | left to right in both languages for operands, arguments and initializers | Lean statement over the expression core; differential execution |
| `var` and overload resolution | the C# compiler infers the type the checker inferred | the invariant of section 10.2; a build failure is a refusal, never a silent change |
| Traps | index out of bounds and failed narrowing exit with code 101, as in every other engine | differential execution with `rattle_refines` |
| Method, accessor and interface dispatch | a call or a property access reaches the most derived member, as JavaScript's prototype lookup does; a property read or write runs the accessor once | the rules of section 11 that keep the two member models aligned; differential execution |
| Static members | one storage location per declaring class; initialization is unobservable | the access and initializer rules of section 14.2; differential execution |
| `using` | each disposer runs once, in reverse order of declaration, at every exit of the scope and after the operand of a `return`; an absent optional resource runs none; a trap or a resource limit runs none | the exit-path lowering of section 14.4 against the C# `using` declaration, by differential execution over a corpus that takes every kind of exit; the no-unwinding property per engine |
| `type` aliases | an alias and the type it stands for are one type everywhere | the hub checker replaces aliases before it compares types, and a C# `using` alias is a synonym of its target; the recomputation of the scaffold lines; differential execution |
| `readonly`, `abstract`, private names | none of them has a run-time effect of its own: they restrict what the program may write, and a private name is an ordinary member under a name nothing else can spell | the hub checker's rules agree with the C# compiler's (H50 to H55); the constructor rules of section 11 keep JavaScript's check that an object has the private member from ever failing; differential execution |
| Definite return, definite assignment | every program the checker accepts compiles | a comparison of the checker's structural rule with C#'s end-point rule in phase 7.0; a mismatch is a build failure, which is a refusal and never a silent change |

---

# Part IV: Object model

## 13. Two tiers and the step between them

*(owner, Q5)*

- **Static tier.** `num`, `bool`, `str`, arrays, records, classes, functions. Shapes are closed and known at compile time; `p.x` is a field access in every target.
- **Dynamic tier.** `dyn`, a tagged value, and `dict`, an object keyed by strings.
- **Crossing.** Static to dynamic is an *injection*, `dyn(e)`. It cannot fail, so JavaScript has no syntax for it; `elaborate` writes the mark and the hub and the C# always show it. Dynamic to static is a *projection*: a test the programmer writes in JavaScript (`typeof`, `instanceof`, a comparison with `undefined` or `null`) followed by a read that the hub marks as narrowed.

Nothing crosses silently in the hub or in C#. `JsVal` has no implicit conversion in either direction, so a crossing the lens did not spell does not compile.

## 14. Records and classes

**Records** are what the frontend has today: `type P = { … };` declares a closed set of typed, mutable fields; a value is created by a literal; equality is identity. They are nominal, as they already are in today's frontend (section 23.4), and in C#-S each is a `public sealed class P : JsRec` with public fields.

**Classes** *(owner, Q12)* add a constructor, methods, `this`, single inheritance and virtual dispatch.

| JavaScript | `BJS` | C#-S |
|---|---|---|
| `class Dog extends Animal {` | unchanged | `public class Dog : Animal {` |
| `name: string;` | `name: str;` | `public string name;` |
| `legs: number = 4;` | `legs: num = 4;` | `public double legs = 4d;` |
| `constructor(name: string) {` | `constructor(name: str) {` | `public Animal(string name) {` |
| `constructor(…)⟨a⟩{⟨b⟩super(args)∅;⟨c⟩` | unchanged | `public Dog(…)⟨a⟩: base(args)⟨b⟩{⟨c⟩` |
| `speak(): string {` | `fn speak() -> str {` | `public virtual string speak() {` |
| `override speak(): string {` | `override fn speak() -> str {` | `public override string speak() {` |
| `this.name`, `new Dog("rex", 2)` | unchanged | unchanged (numbers gain `d`) |
| `super.speak()` | unchanged | `base.speak()` |
| `a instanceof Dog` | unchanged | `a is Dog` |
| `a.tricks` after the test | `a!Dog.tricks` | `Js.As<Dog>(a).tricks` |

- **Constructor chaining** is the one place where a token changes sides of a brace: JavaScript calls `super(…)` inside the body, C# before it. The slots are assigned in order, so no gap overtakes another and ordered comment conservation needs no exception. The visible cost is that the opening brace lands where `super(…);` was *(owner, Q19)*:

  ```text
      constructor(name: string, tricks: number) {          public Dog(string name, double tricks) : base(name)
          super(name);                                          {
          this.tricks = tricks;                                 this.tricks = tricks;
  ```

- **Dispatch.** Every method is virtual, as in JavaScript. `override` must be written in the source and is checked, so it is an ordinary token for the lens and nothing about the class hierarchy has to be inferred.
- **Initialization order.** C# runs field initializers before the base constructor and JavaScript after it. The constructor rules of section 11 make the difference unobservable: initializers are literals, `super(…)` comes first, and inside a constructor `this` is used only to assign fields and to read them once all are assigned. In particular no method is called on `this` there and `this` is not passed on, because a method reached from a base constructor would see the derived fields initialized in C# and undefined in JavaScript (hazard probe H35). A derived class whose base constructor takes parameters must declare its own constructor, because C# does not inherit constructors.
- **Member names.** A C# class has one member namespace, shared by its static and instance members and by its base classes. Section 11 therefore refuses a member named like its class, two members with one name, and a redeclaration of a base-class name that is not an `override`. The last case would also change the meaning: C# keeps a second field where JavaScript has one property (H34).
- **Declaration order.** A class follows the class it extends, because JavaScript evaluates the `extends` clause where the declaration stands.
- **Accessibility** *(default; open, OI-18)*. Every record, class and interface declaration starts with `public` in C#-S: the cluster is `public␣`, rigid, in front of `sealed class`, `class`, `abstract class` or `interface`. A type nested in `Program` is private unless it says otherwise, and a `using` alias cannot name a private type (CS0122, H47). The generated aliases of section 10.1 and the `type` aliases of section 10.5 name user types, so the modifier is needed whether or not a given file has such an alias: the mapping of a declaration must not depend on the rest of the file. An earlier draft of this document wrote the declarations without it and would have failed on the first function type that takes a record.
- **Not in the first version** *(default)*: generic classes and interfaces, `static` blocks, auto-accessors (`accessor`), optional members, parameter properties, and the TypeScript keywords `public`, `protected` and `private`. Section 14.5 has what Q26 added.

### 14.1 Interfaces

*(owner, Q18)* An interface declares method signatures and accessor signatures. It is nominal: a class satisfies it only by naming it after `implements`, itself or through a base class or through an interface that extends it. It exists at compile time only, so there is no test for it. `instanceof` takes a class, and a value of interface type is narrowed to a class exactly as a value of a base-class type is.

| JavaScript | `BJS` | C#-S |
|---|---|---|
| `interface Shape {` | unchanged | `public interface Shape {` |
| `area(): number;` | `fn area() -> num;` | `double area();` |
| `interface Solid extends Shape, Scalable {` | unchanged | `public interface Solid : Shape, Scalable {` |
| `class Box extends Square implements Solid {` | unchanged | `public class Box : Square , Solid {` |
| `class Square implements Shape {` | unchanged | `public class Square : object, Shape {` |
| `let s: Shape = sq;` | unchanged | `Shape s = sq;` |
| `s instanceof Square`, then `s.side` | `s instanceof Square`, then `s!Square.side` | `s is Square`, then `Js.As<Square>(s).side` |

- **The base list.** C# writes the base class and the interfaces in one list, class first. `extends` ↔ `:` and, after a base class, `implements` ↔ `,`, token for token with free gaps on both sides; that is why the fourth row has a space in front of the comma. A class that implements interfaces and extends nothing names the base class C# would supply anyway: `implements` ↔ the rigid cluster `: object,`. Reading a C# base list back therefore needs no table of which names are interfaces. A list that starts with `: object,` has no `extends`; in any other class list the first name is the base class and the first comma is `implements`; an interface list is `extends` throughout. Leg R stays local *(owner, Q20)*.
- **Implementing members** are spelled like any other member. `override` is for members of a base class only, in TypeScript and in C# alike.
- **Not in an interface:** property signatures (a C# interface declares no field, and a field does not implement an interface property), optional members, call and index signatures, type parameters. Two declarations of one interface name are refused; they do not merge.
- **Dispatch.** A call through an interface reaches the most derived implementation, because every implementing member is `virtual`.

### 14.2 Static members

*(owner, Q18)*

| JavaScript | `BJS` | C#-S |
|---|---|---|
| `static count: number = 0;` | `static count: num = 0;` | `public static double count = 0d;` |
| `static note(label: string): number {` | `static fn note(label: str) -> num {` | `public static double note(string label) {` |
| `Registry.count`, `Registry.note("x")` | unchanged | unchanged |
| `let bump: (label: string) => number = Registry.note;` | `let bump: (label: str) -> num = Registry.note;` | `JsFn_label bump = Registry.note;` |

- `static` is mapped token for token, and it selects the cluster: `public static` where an instance member has `public virtual` or `public`. A static member cannot be overridden.
- **One home per static member.** It is used only as `C.name`, where `C` is the class that declares it. JavaScript gives every class object its own properties and finds an inherited static through the prototype chain, so a write through a derived class creates a second property; C# has one field (H26). The access rule makes the two agree.
- **No `this` and no `super`** in a static method. C# has neither there.
- **Initializers.** A static field has an initializer, and it is a literal. JavaScript evaluates static initializers when it reaches the class declaration and C# at some time before the first use; with literals the difference cannot be observed. `static` blocks are refused for the same reason.
- A static method may be used as a value, as a top-level function may: it has no `this` to lose.

### 14.3 Accessors

*(owner, Q18)* JavaScript declares a getter and a setter as two members. C# declares one property with two accessor blocks. The use sites are the same in all three forms (`t.f`, `t.f = 212`, and `super.f` ↔ `base.f`), so leg R needs no types here either; only the declaration is restructured.

| JavaScript | `BJS` | C#-S |
|---|---|---|
| `get factor(): number {` | `get fn factor() -> num {` | `public virtual double factor { get {` |
| `set factor(value: number) {`, directly after that getter | `set fn factor(value: num) {` | `set {` |
| the `}` that ends the last accessor of a property | unchanged | `} }` |
| `override get label(): string {` | `override get fn label() -> str {` | `public override string label { get {` |
| `static get summary(): string {` | `static get fn summary() -> str {` | `public static string summary { get {` |
| `get label(): string;` in an interface | `get fn label() -> str;` | `string label { get; }` |
| `value` in the body of a setter | unchanged | `@value` (section 10.3) |

The slots, in the notation of section 5:

| Construct | JavaScript | `BJS` | C#-S |
|---|---|---|---|
| First accessor of a property, a getter | `get⟨a⟩f∅(∅)∅:␣T⟨d⟩{` | `get⟨a⟩fn␣f∅(∅)␣->␣T⟨d⟩{` | `public␣virtual␣T'⟨a⟩f␣{␣get⟨d⟩{` |
| First accessor of a property, a setter | `set⟨a⟩f∅(∅value∅:␣T∅)⟨d⟩{` | `set⟨a⟩fn␣f∅(∅value∅:␣T∅)⟨d⟩{` | `public␣virtual␣T'⟨a⟩f␣{␣set⟨d⟩{` |
| Second accessor | `get␣f∅(∅)∅:␣T⟨d⟩{` or `set␣f∅(∅value∅:␣T∅)⟨d⟩{` | the same with `fn␣` and `␣->␣` | `get⟨d⟩{` or `set⟨d⟩{` |
| End of the property | `}` | `}` | `}␣}` |

C# has no parameter list in a property, so the JavaScript slots around the parentheses are rigid; JavaScript has no brace around the pair, so the C# slots around the property's braces are rigid. A modifier in front of the first accessor is followed by a free gap, hosted after the C# modifier as for a method. In front of the second accessor it is followed by one rigid space, because C# writes the modifier once. In an interface each accessor body is replaced by `;`, and the property ends with `;␣}`.

- **The pair.** The getter and the setter of a property stand next to each other, in either order, and agree in type, in `static` and in `override`. The first one carries the property header in C#; the second is a bare `get` or `set` block. A property may also have only one of the two.
- **The setter parameter is named `value`**, which is the name C# gives it *(owner, Q21)*. Any other name is refused, and `normalize` can rename it.
- **Overriding.** An override provides exactly the accessors of the property it overrides. C# cannot add one (CS0546). Where one is dropped, C# keeps the base accessor and JavaScript hides the whole base property (H27).
- **In an interface** an accessor signature is implemented by an accessor, never by a field (CS0535).
- **Where accessors exist.** In classes and interfaces only: not in records and not in object literals.
- **Layout.** As with constructor chaining, the cost is visible: the C# property opens on the line of the first accessor and closes on the line of the last.

  ```text
      get factor(): number {                 public virtual double factor { get {
          return this.scale;                     return this.scale;
      }                                      }
      set factor(value: number) {            set {
          this.scale = value;                    this.scale = @value;
      }                                      } }
  ```

### 14.4 Disposable classes and `using`

*(owner, Q23)* A JavaScript `using` declaration binds a resource and calls its `[Symbol.dispose]()` method when the enclosing block or function body is left. The feature reached Stage 4 in May 2026 and is in the ES2027 draft (section 17). A C# `using` declaration does the same with `IDisposable.Dispose()`. The lens maps one onto the other token for token, and the prelude does not change, because `IDisposable` comes from `System`.

| JavaScript | `BJS` | C#-S |
|---|---|---|
| `class Res implements Disposable {` | unchanged | `public class Res : object, IDisposable {` |
| `interface Handle extends Disposable {` | unchanged | `public interface Handle : IDisposable {` |
| `[Symbol.dispose](): void {` | `fn [Symbol.dispose]() -> void {` | `public virtual void Dispose() {` |
| `override [Symbol.dispose](): void {` | `override fn [Symbol.dispose]() -> void {` | `public override void Dispose() {` |
| `using a: Res = new Res("a");` | unchanged | `using Res a = new Res("a");` |
| `using u = new Res("u");` | unchanged | `using var u = new Res("u");` |
| `using r: Res \| null = find(flag);` *(owner, Q29)* | unchanged | `using JsOptN<Res> r = find(flag);` |
| `using gone: Res \| undefined = undefined;` | unchanged | `using JsOptU<Res> gone = undefined;` |
| `this.inner[Symbol.dispose]();` | unchanged | `this.inner.Dispose();` |
| `super[Symbol.dispose]();` | unchanged | `base.Dispose();` |
| `function closeLater(d: Disposable): number {` | `fn closeLater(d: Disposable) -> num {` | `static double closeLater(IDisposable d) {` |

The slots, in the notation of section 5:

| Construct | JavaScript | `BJS` | C#-S | Rigid slots |
|---|---|---|---|---|
| Annotated `using` binding | `using␣x∅:⟨q⟩T⟨r⟩=` | same | `using␣T'⟨q⟩x⟨r⟩=` | one space after `using`; nothing before the colon |
| Unannotated `using` binding | `using␣x⟨r⟩=` | same | `using␣var␣x⟨r⟩=` | one space after `using` and after `var` |
| Dispose member, declared | `[Symbol.dispose]` | same | `Dispose` | nothing between the five JavaScript tokens |
| Dispose member, accessed | `⟨a⟩[Symbol.dispose]` | same | `⟨a⟩.Dispose` | as above |

The space after `using` is rigid because JavaScript reads the word as a keyword only when a name follows it on the same line. A free slot there could hold a line break, and the text would then mean something else.

- **`Disposable`** is a builtin interface with one member, `[Symbol.dispose](): void`. The name is TypeScript's. A class or an interface reaches it as it reaches any interface: by naming it, through a base class, or through an interface that extends it. A class that declares the member must reach `Disposable`, since C# accepts a `Dispose` method in a `using` declaration only from a type that names `IDisposable` (H41).
- **The member name** is the only computed key of the static tier. It is a fixed cluster, `[Symbol.dispose]` ↔ `Dispose`, and the member is an instance method without parameters that returns `void` (H43): not an accessor, not a field, not static. A user member named `Dispose` is respelled `Dispose_` (section 10.3), so reading the C# back needs no types.
- **The binding** is constant in both languages (H42) and has an initializer. Its static type is a class or interface type that reaches `Disposable`, or a marked type over one.
- **Optional resources** *(owner, Q29)*. Both languages skip a resource that is absent: JavaScript skips `null` and `undefined`, C# skips `null` (H46). A marked type is a prelude wrapper in C#-S, so the three wrappers implement `IDisposable` and pass disposal on to a value that is present. The declaration then maps like any other, and the binding is tested and read as section 15 says (`r !== null`, then `r.name` ↔ `r!.name` ↔ `r.Value.name`). One guard moves: the wrappers implement `IDisposable` for every base type, so the C# compiler no longer refuses a base type that does not reach `Disposable` (H56). The hub type checker refuses it, and it is the only check that does.
- **Where.** In a block, or in the body of a function, method, accessor or constructor. Not in the head of a `for`: JavaScript accepts it there and disposes once after the loop, and C# has no such form (H40).
- **When.** Disposers run in reverse order of declaration at every exit of the scope: at its end, at a `return` after the operand has been evaluated, at a `break` and at a `continue`. Both languages specify this, and the disposal example takes each of these exits.
- **Disposal is a call, not the end of a lifetime.** A disposed object stays alive while it is reachable, and a closure may still use it. The contract of section 18.1 is untouched.
- **Explicit calls.** `x[Symbol.dispose]()` is an ordinary call. A resource that owns another needs it to pass disposal on *(owner, Q29)*.
- **Not in the first version** *(default)*: `await using`; `DisposableStack`; any other use of `Symbol`.

**Where the two languages differ, and why a program cannot see it.**

| | JavaScript | C# | Why it is unobservable here |
|---|---|---|---|
| When the dispose method is found | at the declaration; a missing method throws there | at scope exit, by interface dispatch | the static type reaches `Disposable`, so the method exists; classes are closed and a method cannot be assigned, so both lookups find the same method |
| A disposer fails while another error is pending | both errors are kept in a `SuppressedError` | the later exception replaces the earlier | the language has no `throw`, `try` or `catch`, so nothing raises an error value and nothing could inspect one |
| The engine runs out of stack inside the scope | a `RangeError` unwinds and runs the disposers on its way | the process ends; no `finally` runs | not unobservable by itself: see the guard below |

The research notes name the first two as the differences a compiler has to preserve. The option put to the owner said that `using` would need `SuppressedError` and an obligation about combined errors. Worked out, it needs neither, because the subset has no exceptions. The refusal of `throw`, `try` and `catch` becomes load-bearing in their place: admitting exceptions later reopens this row.

**A trap does not unwind.** A deterministic trap is not an exception. Every engine ends the process where the trap occurs (`process.exit(101)` in the Node.js wrapper, `Environment.Exit(101)` in C#, `std::exit(101)` in C++), and none of these calls runs a pending disposer. A trap inside a `using` scope, or inside a disposer, therefore prints nothing further. For C# this was run (H44, H45); for the other two it is what the documentation of the call says.

**Resource limits need a guard that does not unwind.** Today the Node.js wrapper turns stack exhaustion into exit code 102 by catching the engine's `RangeError` at the top level (`sources/src/frontend/lexer.rs`). With `using` in the language, that error passes through every open scope and runs its disposers before the wrapper sees it. The interpreter stops where its limit is hit and .NET ends the process, so the disposers' output would appear in one engine only, after the point of exhaustion, and `rattle_refines` would report a Node.js run whose output is no longer a prefix. The depth guard that obligation L3 already asks for (section 18.4) must therefore end the process itself, before the engine raises its own error, in every engine.

**Lowering.** `JS-MIR` has no exceptions and no `finally`, and `using` needs neither. Every exit of a scope is visible in the syntax, so the lowering inserts the dispose calls in front of each one: at the end of the block, at each `return` (after storing the operand in a temporary), and at each `break` and `continue` that leaves the scope; innermost scope first, last declared first. No `JS-MIR` node is added. The optimizer, the Z3 gate, the interpreter and the MIR-shaped C++ and C# back ends are unchanged, and a trap between two inserted calls skips the rest, as it must. The source-shaped C# uses the C# `using` declaration instead; `ZSG-8` and the fifth engine compare the two readings.

### 14.5 `readonly` fields, private names, abstract classes

*(owner, Q26)* The three features are independent of one another and share one property: none has a run-time effect of its own in a program the checker accepts. They add tokens to the rule table and no mark.

| JavaScript | `BJS` | C#-S |
|---|---|---|
| `readonly name: string;` | `readonly name: str;` | `public readonly string name;` |
| `static readonly sides: number = 0;` | `static readonly sides: num = 0;` | `public static readonly double sides = 0d;` |
| `#calls: number = 0;` | `#calls: num = 0;` | `private double Z23calls = 0d;` |
| `readonly #r: number;` | `readonly #r: num;` | `private readonly double Z23r;` |
| `static #made: number = 0;` | `static #made: num = 0;` | `private static double Z23made = 0d;` |
| `#scaled(k: number): number {` | `fn #scaled(k: num) -> num {` | `private double Z23scaled(double k) {` |
| `this.#calls`, `other.#r`, `Circle.#made` | unchanged | `this.Z23calls`, `other.Z23r`, `Circle.Z23made` |
| `abstract class Shape {` | unchanged | `public abstract class Shape {` |
| `abstract area(): number;` | `abstract fn area() -> num;` | `public abstract double area();` |
| `abstract get kind(): string;` | `abstract get fn kind() -> str;` | `public abstract string kind { get; }` |
| `override area(): number {` in a class that extends `Shape` | `override fn area() -> num {` | `public override double area() {` |

**The modifier cluster.** With these features the C# text in front of a member is one cluster of up to four words, in this order.

| Position | Word | Written when |
|---|---|---|
| 1 | `private` or `public` | `private` when the member has a private name, `public` otherwise |
| 2 | `static` | the source writes `static` |
| 3 | `abstract`, `override` or `virtual` | the source writes `abstract` or `override`; `virtual` for an instance method or accessor with a public name that has neither |
| 4 | `readonly` | the source writes `readonly` |

Reading the C# back, `static`, `abstract`, `override` and `readonly` map to themselves, and `public`, `private` and `virtual` produce no token: each is implied by the name and by the other words, so a text in which one of them is missing or superfluous is outside the image. The source order is fixed as well: `static` before `readonly`, and at most one of `static`, `override`, `abstract` (section 11).

- **`readonly`** qualifies a field of a class, static or not. Such a field is assigned by its initializer or by `this.f = e` directly in a constructor of its class, and nowhere else: not in a method, not in a closure inside the constructor, not in a derived class (H50). The rule is C#'s and the hub checker enforces it; TypeScript erases the word, so nothing at run time depends on it. Not on record fields and not in interfaces *(default)*.
- **A private name** is one token, `#name`, and maps to one identifier, `Z23name` (section 10.3). The member it names is `private` and never `virtual`: fields, methods, accessors and static members may have one. A member named `#x` and a member named `x` are different members in both languages.
  - *Scope.* A private name belongs to the class body that declares it. A derived class cannot use it (H54) and may declare the same name for a member of its own; in the class-extras example a base class and a derived class each count calls in a field `#calls`, and the two counts stay apart. Inside the class body the member of another instance can be reached, `other.#r`, in both languages.
  - *The check JavaScript makes.* `o.#x` throws when `o` does not have the member, which can only happen to an object under construction. The constructor rules of section 11 already prevent that: `this` does not leave a constructor and no method runs on it there, so every reference a program holds is to a fully constructed object of the class the type says.
  - *Not the keyword.* TypeScript's `private` is a different feature: it is checked and then erased, the property stays visible at run time, and a derived class cannot reuse the name. It stays refused, with `protected` and `public`.
- **`abstract`** qualifies a class, and inside an abstract class an instance method or an instance accessor with a public name. An abstract member ends in `;` in place of a body; an abstract accessor maps like an accessor signature of an interface (section 14.3). A class that is not abstract implements every abstract member it inherits, and writes `override` on each. The hub checker enforces what C# enforces (H51 to H53, H55): no `new` of an abstract class, no abstract member outside an abstract class, none left unimplemented, none with a private name. Not on fields, static members or constructors, and not combined with `override` *(default)*.
- **Erasure for Node.js.** The token-level stripper removes `readonly`, the word `abstract` in front of `class`, and every abstract member whole, since an abstract member has no JavaScript form. Private names are JavaScript and stay.
- **Not in the first version** *(default)*: the test `#name in o`; `abstract override`; `readonly` outside classes; generic classes, which the owner was not asked about.

## 15. Marked optionals

*(owner, Q7, Q13)* This is rule A of the sibling design: an unmarked type is never absent, and a marked type must be tested before it is used. JavaScript has two absent values and both are kept, so there are three marked types (section 6.1).

| JavaScript | `BJS` | C#-S |
|---|---|---|
| `let hit: number \| undefined = find(xs, 30);` | `let hit: num \| undefined = find(xs, 30);` | `JsOptU<double> hit = find(xs, 30d);` |
| `if (hit !== undefined) {` | `if (hit != undefined) {` | `if (hit != undefined) {` |
| `console.log(hit + 1);` | `console.log(hit! + 1);` | `console.log(hit.Value + 1d);` |
| `return i;` and `return undefined;` in a function returning `number \| undefined` | unchanged | unchanged |
| `v === null` | `v == null` | `v == Js.Null` |

- A marked value supports three things: a test against `undefined` or `null`, being passed, assigned or returned as marked, and a narrowed read.
- A plain value flows into a marked position without a mark; the C# wrappers have implicit conversions from `T`, `undefined` and `Js.Null`. Where C# has no target type (an unannotated binding), the binding must be annotated (section 11).
- A read is narrowed only for a local or parameter that no closure both captures and assigns, with no assignment between test and read. A field must first be copied to a local.
- The checker proves the narrowed read cannot fail. The wrapper still traps with exit code 101 if it does, so a checker defect surfaces as a deterministic trap and not as a wrong value.
- Native C# nullability is not used. `double?` and nullable references have one absent value, and using `null` for reference types would erase the difference between a marked and an unmarked type.
- Widening from `T | undefined` or `T | null` to `T | null | undefined` is implicit *(default; designed, not in the prototype)*.

## 16. Dynamic tier

*(owner, Q5, Q6, Q22)* `dyn` is a tagged value: undefined, null, boolean, number, string, or a reference to an object (a `dict`, an array, a class instance, a record, a function). `dict` maps string keys to `dyn` values and enumerates them in ECMAScript own-property order: canonical array-index keys ascending, then the other keys in insertion order.

| JavaScript | `BJS` | C#-S |
|---|---|---|
| `let o: Record<string, unknown> = { b: 1, "2": 20, a: "x", "1": 300 };` | `let o: dict = dict{ b: dyn(1), "2": dyn(20), a: dyn("x"), "1": dyn(300) };` | `JsObj o = new JsObj { ["b"] = Js.Dyn(1d), ["2"] = Js.Dyn(20d), ["a"] = Js.Dyn("x"), ["1"] = Js.Dyn(300d) };` |
| `o["c"] = true;` | `o["c"] = dyn(true);` | `o["c"] = Js.Dyn(true);` |
| `let v: unknown = o[keys[i]];` | `let v: dyn = o[keys[i]];` | `JsVal v = o[keys[i]];` |
| `let d: unknown = a;` | `let d: dyn = dyn(a);` | `JsVal d = Js.Dyn(a);` |
| `typeof v === "number"` | `typeof v == "number"` | `Js.TypeOf(v) == "number"` |
| `sum + v` after that test | `sum + v!num` | `sum + v.Num` |
| `"a" in o` | unchanged | `Js.In("a", o)` |
| `delete o["a"];` | unchanged | `Js.Delete(o, "a");` |
| `Object.keys(o)` | unchanged | `JsObject.keys(o)` |
| `o["zz"] === undefined` | `o["zz"] == undefined` | unchanged |
| `d instanceof Dog` with `d: unknown` | `d @instanceof Dog` | `d.Is<Dog>()` |

- **Only computed access exists on a `dict`.** `o["name"]` is the dynamic operation and `p.name` the static one; dot access on a `dict` is refused *(owner, Q22)*, so a static field access and a dynamic lookup never look alike. C# overload resolution separates `JsObj[string]` from `JsArr<T>[double]`, so indexing needs no mark.
- A missing key reads `undefined`. Equality of two `dyn` values is ECMAScript strict equality.
- A class instance can be projected back out of `dyn` with `@instanceof`. A record cannot, because JavaScript has no test that identifies a record alias; it can still be stored and compared by identity.
- C# `dynamic` is not used *(owner, Q6)*: it would bring the binder semantics of the DLR in place of ECMAScript's, and it cannot give JavaScript key order.

---

# Part V: Lifetime management

## 17. What the investigation found

The owner asked for a deeper investigation of JavaScript lifetime management. Five research threads ran on 2026-12-25/26 and were synthesized into a report. The report and its five source notes are in the research corpus as [`docs/raw/lifetime-management/`](../raw/lifetime-management/javascript-lifetime-management.md), with the wiki page [JavaScript lifetime management for compilers](../wiki/sources/javascript-lifetime-management.md) as the entry point and [Lifetime strategy for a JavaScript compiler](../wiki/analyses/lifetime-strategy-for-a-js-compiler.md) as the target-by-target summary *(owner, Q17)*. The points below are the ones that bear on this design; figures are those reported by the cited sources, and the report carries the citations. Its statements about the web are as of 2026-12-26.

**The standard.**

- ECMA-262 does not require garbage collection. Clause 9.9.1 says the specification "does not make any guarantees that any object or symbol will be garbage collected". It defines liveness only as a lower bound on what must stay alive.
- Collection is observable only through `WeakRef.prototype.deref` and `FinalizationRegistry` callbacks. Collection of `WeakMap` / `WeakSet` entries is unobservable by construction.
- `using` / `await using` reached Stage 4 on 2026-05-19 and is in the ES2027 draft. It is the only deterministic, scope-tied mechanism, and it is not collection. Node.js ships it from version 24. Section 14.4 admits the synchronous half *(owner, Q23)*.
- Closures capture bindings, not values. `for (let …)` copies its bindings before the first test and after each body, before the increment. The `for fresh` cluster of section 9 implements this for closures created in the loop body.

**Engines.**

- V8, JavaScriptCore, SpiderMonkey and Hermes use tracing collectors. QuickJS uses reference counting plus a whole-heap cycle pass that never enumerates roots; destruction there is deterministic only outside cycles.
- V8, JavaScriptCore and SpiderMonkey share one heap environment per scope among all closures created in it, so a closure can retain variables it never uses. QuickJS and XS capture per variable.
- Failure behaviour is not portable. Stack overflow is a `RangeError` in some engines, an `InternalError` in others and a machine abort in XS. Heap exhaustion is fatal in V8, Hermes and XS and catchable in QuickJS.

**Compilers and bridges.**

- Every JavaScript system on .NET that was examined (Jint, Jurassic, YantraJS) leaves script objects to the CLR collector. None ships a second collector.
- Native back ends split into four families with no dominant one: an own tracing collector (AssemblyScript since its 2021 rewrite, Static Hermes, Moddable XS), reference counting (with cycle collection in QuickJS; without in several TypeScript-to-C++ projects, where cyclic garbage is never reclaimed), never freeing, and static ownership inference with a counted fallback.
- Finding roots is the cost of tracing in generated native code: per-function root records, conservative stack scanning, or a shadow stack that hinders optimization of locals.
- Bridges between .NET and a JavaScript engine all use a handle table with proxies, and cycles that cross the two heaps are not collected. This matters only if `babel-js` output is ever embedded next to a JavaScript engine.

**Counting against tracing**, which bears on the native half of Q8.

- *For counting plus cycle collection.* Cycle collection from counts and object contents needs no stack maps, which fits plain C++ output (CPython, QuickJS, PHP, Nim ORC). Static acyclicity is a cheap filter: 43% of allocated bytes were statically acyclic in one study of Java benchmarks. A small checker for ownership has a template in Lean 4's owned / borrowed type system. Non-atomic counts matter: forcing atomic counts slowed Lean's benchmarks about 1.5 times.
- *Against.* Trial deletion from a buffer of candidate roots measured about 70% worse than a no-cycle baseline where backup tracing measured about 20% better. Cyclic garbage is not a corner case: 20% of allocated bytes on average in the same Java study. Static TypeScript measured 64% to 165% run-time overhead with unoptimized counting; AssemblyScript, PrimJS and Kotlin/Native moved from counting to tracing, and no JavaScript-like language was found moving the other way. The large compile-time wins of Perceus and Lean rely on immutable, acyclic data; in Lean's own ablation borrow inference is worth about 2% and reuse about 40%, and one study puts reference counting at 32% of run time in optimized Swift programs. Escape analysis proves a minority of allocations local. No mechanized proof of a counting compiler was found, and none of a cycle collector.
- *What was not measured.* Every figure above comes from a Java virtual machine. No measurement was found for a JavaScript-like language compiled ahead of time, and none that compares the whole-heap pass of CPython and QuickJS with a root-based trace or with candidate-buffer trial deletion. The report reads that pass as a backup trace in structure, one that finds its roots by subtracting internal references and so needs no root maps; that reading is the report's own.
- `std::shared_ptr`, which the C++ back end uses today for records and arrays (closures are `std::function` values), adds a control block, atomic counts and recursive destruction, and leaks cycles. Intrusive counting removes the first two; cascading destruction needs an explicit work list, since nested destructors need stack in proportion to the depth of the structure.

**Verified collectors and compilers.**

- CertiGC proves that a collection leaves the root-reachable graph isomorphic. Its 2019 proof was machine-checked and the collector still had bugs, because the specification was too weak; the 2026 work strengthened it.
- CakeML constrains the collector by a relation and treats it as a black box in the compiler proof, so collectors can be exchanged without touching the top-level theorem.
- CompCert models infinite memory and excludes memory consumption from observable behaviour. CakeML lets the target stop with a resource-limit outcome after a prefix of the source's output, and so do several later verified compilers.
- No published precedent was found for justifying a collector by checking the isomorphism at every collection. The nearest are debug-only heap verifiers (V8, HotSpot, .NET, Go's check-mark mode) and one project that ran its specification as run-time assertions and found specification bugs that way. The documented weaknesses: only executed collections are covered, the checker and the root enumeration become trusted, there is no termination or completeness guarantee, and too weak a relation repeats the 2019 mistake. A checker that is handed the collector's own root list shares its blind spot, because a root that was never enumerated is missed twice.

**What the report concludes about this design.** It finds the first three parts of Q8 supported: lifetime is unobservable once `WeakRef` and `FinalizationRegistry` are excluded, with resource exhaustion as the one residue; the hub needs no lifetime syntax, provided the scope behaviour the standard does fix (per-iteration bindings, capture by reference) stays explicit; and the CLR collector is what every JavaScript system on .NET uses. It calls the native half contested, and restates the question: what decides the design is whether emitted code carries root information. Without it, complete reclamation means counts plus a pass that works from the counts. With it, a plain tracing collector is the smaller implementation and the one with mechanized precedents. Because lifetime is unobservable, the choice can be changed later without changing any program's results. Two pieces of the Q8 plan would be new to the literature if completed: an elision checker with a soundness argument for mutable shared objects, and a collector justified by a check at every collection.

## 18. Lifetime design

### 18.1 The contract

*(owner, Q8)*

- **The hub form has no lifetime syntax.** No ownership annotations, no explicit free, no weak types.
- **Reference semantics.** Allocation never fails and identities are never reused. This is the existing heap of `ir/heap.rs`: a monotonic `BlockId` arena. It is the CompCert position.
- **Lifetime is unobservable, by refusal.** The language has no weak references, no finalizers, no conversion of an identity to a number, no heap introspection and no catchable resource failure. Each of these refusals is load-bearing: admitting any of them would make the collector's choices visible and end the freedom of Q8.
- **`using` is not an exception to this.** A disposer runs when a scope is left, at a point the program fixed, and never because an object became unreachable (section 18.5).
- **Exhaustion.** The contract maps running out of heap or stack, in any engine, to `Overflowed` (exit code 102, used today for fuel and time limits). `rattle_refines` already accepts an `Overflowed` target whose output is a prefix of the reference output, and `non_vacuous_progress` refuses to count such a run as a pass. The refinement statement is therefore "the same behaviour, or a prefix of it followed by a resource limit", which is the CakeML statement.

The standard supports this: without `WeakRef` and `FinalizationRegistry`, never freeing and leaking cycles are both conformant.

### 18.2 What each target does

| Target | Strategy | State |
|---|---|---|
| Reference interpreter | mark-sweep over the arena under `gc_stress_interval`; every collection checked by `verify_gc_isomorphism` | exists |
| C#, source-shaped and MIR-shaped | the CLR collector. The lens adds nothing for lifetime: no finalizer, no handle, and no `IDisposable` except as the image of a `Disposable` the source declares | by construction |
| C++20 and native, today | `std::shared_ptr` counting; cycles leak | exists; sound because a leak is unobservable, but memory is unbounded for cyclic garbage |
| C++20 and native, planned | step N1 of 18.3 as the baseline; how cycles are reclaimed is decided with the C++ leg *(owner, Q16)* | designed; see 18.3 |

Closures need nothing extra in C#: a C# lambda captures the variable, as JavaScript does, and `for fresh` supplies the per-iteration binding. The C# compiler allocates one closure object per scope, so the shared-environment retention described for the browser engines applies to the C# output as well. It costs memory and changes no behaviour.

### 18.3 The native plan and what the evidence says about it

The plan of Q8 can be staged so that each step refines the reference semantics on its own:

| Step | Content | Trust |
|---|---|---|
| N0 | never free | nothing to trust; the differential baseline |
| N1 | intrusive, non-atomic counts with an explicit zero-count work list, replacing `std::shared_ptr`; cycles leak | a handle type whose constructor and destructor do the counting, so the emitter cannot omit an increment or a decrement |
| N2 | cycle reclamation by a whole-heap pass in the manner of CPython and QuickJS (subtract the references held inside the heap, keep what the remaining objects reach), triggered in proportion to the live heap and restricted to types that can reach themselves | the collector, or a checker for it (18.4) |
| N3 | elision: an untrusted analysis proposes borrowed parameters and unique owners; a checker validates each proposal and the function keeps counting when validation fails | the checker; the same advice-and-validator shape as `optimize_with_z3_gate` |

The static tier makes the acyclicity filter of N2 exact and free: record and class types form a closed graph, and a type that cannot reach itself through its fields is never a cycle candidate. `dyn`, `dict` and closures are treated as possibly cyclic.

The evidence qualifies this plan in three ways.

1. **The cost of N2 is unknown and should not be assumed low.** Candidate-buffer trial deletion was the slowest of the measured options, the whole-heap pass has no published comparison, and cyclic garbage is common in object-oriented programs. The merit of N2 here is that it needs no stack maps and so fits strictly conforming C++.
2. **N3 should not be expected to pay for itself in speed.** The measured gain of borrow inference alone is small, and its checker is harder here than in Lean because fields are mutable and aliased: it has to establish that no write interferes while a borrow lasts.
3. **The alternative has better formal precedent.** A precise mark-sweep collector with handle-based roots would mirror the reference interpreter, for which the isomorphism check already exists, and mechanized proofs exist for tracing collectors but not for counting compilers or cycle collectors. Its cost is a shadow stack in the generated C++.

*Decision (owner, Q16).* The Q8 contract stays unchanged, since it is what makes every option above correct. N1 is the native baseline. The choice between N2 and a precise tracing collector is made when the C++ leg is designed *(owner, Q4 puts it later)*, with measurements on the corpus. N3 is not built before N2 or its alternative is validated.

Four consequences of the report apply whichever way that choice goes.

- The zero-count work list of N1 is a correctness requirement and not an optimization: without it a long chain of owners overflows the native stack on one target only.
- The runtime interface stays narrow (allocation, field access, and a collection constrained by a relation), in the manner of CakeML, so that the collector can be exchanged without touching generated code or its decompiler.
- A cycle pass is trusted, unverified code and is listed as such in the trust statement until it has a checker.
- Teardown at exit is skipped. Without finalizers nothing can observe it.

### 18.4 Obligations and how to discharge them

| | Obligation |
|---|---|
| L1 | Safety: no block reachable from the roots is reclaimed. |
| L2 | Transparency: reclamation changes no value, no identity comparison and no output. |
| L3 | Exhaustion mapping: every engine turns heap and stack exhaustion into `Overflowed`, never into `Crashed` or a wrong value. |
| L4 | Advice: an ownership fact is used only in a function where a checker validated it. |

- **Interpreter.** Keep the per-collection check and change what it rests on. Prove once, in Lean, that the *checker* is sound: if `verify_gc_isomorphism` accepts, the root-reachable graphs before and after are related by a label-preserving bijection that maps roots to roots. That is the statement CertiGC proves of its collector, moved to the checker in the style of translation validation, and it takes the interpreter's collector out of the trusted base. The relation must compare field contents and edge labels, which is the lesson of the 2019 CertiGC proof. Because identifiers are never reused and the collector does not move blocks, the relation reduces to "every block is unchanged, or unreachable and deallocated".
- **Independent roots.** Today the interpreter hands one root vector to the collector and to the checker (`verify_gc_isomorphism(&snapshot_before, &self.heap, &roots, &roots)` in `sources/src/ir/interp.rs`), so a root that the interpreter fails to enumerate is missed by both. The checker's roots are to be derived by a second, independently written traversal of the frames.
- **What the per-collection check does not give.** It covers the collections that ran. It is a validated test oracle for the interpreter, not a proof about a native collector.
- **Native.** N1 is safe by construction of the handle type. N2 gets a checked build in which a reclamation batch is validated by an independent mark from exact roots and a freed block is poisoned, so a premature free is a deterministic trap; the shadow stack exists only in that build.
- **L3** needs a guard wherever a target would crash, for example a recursion-depth counter. Whether today's C# and C++ back ends meet L3 for deep recursion was not examined in this session. With `using` in the language the guard has a second duty: it must end the process itself, so that no engine unwinds through open scopes on its way out (section 14.4).
- **A/B duel.** The collector attacks in `verify/ab_duel.rs` gain cyclic cases: a cycle through an array, a closure cell that holds its own closure, a `dict` that contains itself.

### 18.5 Scope-tied disposal

*(owner, Q23)* `using` declarations are in the first version; section 14.4 has the rules. For this part they mean three things.

- **The contract of 18.1 does not change.** Disposal is control flow. A disposed object is an ordinary live object, no collector ever calls a disposer, and no target needs a finalizer for it.
- **Two refusals carry more weight.** Without `throw`, `try` and `catch`, the different ways in which JavaScript and C# combine a disposer's error with a pending one cannot be reached. Without a catchable resource failure, no program can watch a scope being unwound.
- **Obligation L3 gets a second clause** (18.4): a resource limit must end the process without unwinding, in every engine.

On the native side `using` asks for nothing new either. After the lowering of section 14.4 a disposer is a plain call in `JS-MIR`, so the choice between counting and tracing (18.3) does not meet it.

### 18.6 Left out of the first version

- **`await using`, `DisposableStack`.** The asynchronous half needs `async`, which the subset refuses. `DisposableStack` is left for a later version. Optional resources are in *(owner, Q29)*, section 14.4.
- **`WeakMap` / `WeakSet`.** Their collection is unobservable by construction, so they could be admitted without giving up Q8. `WeakRef` and `FinalizationRegistry` could not.
- **Embedding next to a JavaScript engine.** Handle tables and cross-heap cycles are out of scope.

---

# Part VI: Verification plan

## 19. Gates

| Gate | Invariant | Sibling gate |
|---|---|---|
| `ZSG-1` | Strict one-step byte equality for the two directions of each leg and for both composites, including BOM, line terminators, comments, indentation and number spellings. | `BSG-1` |
| `ZSG-2` | Trivia independence. Blanking every comment, or canonicalizing every free gap, before converting leaves the output's live-token stream unchanged. This defeats payloads in comments and in whitespace. | `BSG-2`, extended to whitespace |
| `ZSG-3` | Closed vocabulary. C#-S admits no attribute, preprocessor directive, `unsafe`, `dynamic`, verbatim or raw string outside `Js.Str(@"…")`, no `Js` name outside the exact clusters of the rule table, no `using` other than the alias lines of the scaffold and the declaration of section 14.4, no `namespace` other than the scaffold line, no accessibility word outside the clusters of sections 14 and 14.5, and no `try`, `finally`, `catch` or `throw` outside the `for fresh` cluster. Default deny. | `BSG-3` |
| `ZSG-4` | Ordered comment conservation. The sequence of comments is byte-identical in the three forms. The lens emits no banner, so there is no exemption. | `BSG-4` |
| `ZSG-5` | Non-vacuous accounting. Each conversion reports tokens mapped, free gaps moved, rigid slots checked and clusters written; a zero count fails; over the corpus every rule of the table is witnessed at least once. | `BSG-5` |
| `ZSG-6` | Lossy modes are labelled. `normalize` records `strict_source_byte_identical: false`, and its output is never reported as a round trip of its input. | `BSG-6` |
| `ZSG-7` | Image closure. A hub-origin or C#-origin text is accepted only if converting it away and back reproduces it byte for byte *(owner, Q11)*. | none |
| `ZSG-8` | Semantic agreement. The three forms lower to the same `JsProgram` and `JS-MIR`, and the compiled C#-S text refines the reference interpreter under `rattle_refines` with `non_vacuous_progress`. | Phase 5 `IsCompiledFrom` |

## 20. Isolated verifier

A new module in `sources/roundtrip-verify/` keeps the crate's rules: no dependencies, nothing shared with the main crate, everything it checks re-implemented. It gets its own lexers for the three forms, its own `erase`, its own two respellers and its own identifier map, behind `VerifierDoor::verify_zero_sidecar_bundle(js, bjs, cs, fault)`.

The hub design decides what the door can recompute: everything that needs no types, which is all of leg R and the `erase` half of leg E. It cannot run `elaborate`. That a mark is *correct* is checked in the main crate by the hub type checker (marks as claims) and by `ZSG-8`; that the marks are *exactly* the elaborator's is checked by `ZSG-7`.

Planned faults, one per check. Each must be witnessed by at least one hostile converter that only this fault lets through, as in the Phase 6 matrix.

| Fault | Check it disables |
|---|---|
| `ZF01` | `erase(bjs)` equals the JavaScript bytes |
| `ZF02` | `respell(bjs)` equals the C# bytes |
| `ZF03` | `respell⁻¹(cs)` equals the hub bytes |
| `ZF04` | gap law: tokens aligned by the rule table, every free gap equal to its host |
| `ZF05` | rigid law in all three forms |
| `ZF06` | ordered comment conservation |
| `ZF07` | comment-erasure independence |
| `ZF08` | whitespace-canonicalization independence |
| `ZF09` | closed vocabulary |
| `ZF10` | scaffold: the namespace line; both kinds of alias line, each recomputed with its name, target and order; line terminator, BOM, no banner |
| `ZF11` | identifier map: escapes exactly where required |
| `ZF12` | literals: shared form wherever possible, carried form well-formed |
| `ZF13` | non-vacuous accounting |
| `ZF14` | prelude identity (hash of `BabelJs.Runtime.cs`) |
| `ZF15` | encoding: valid UTF-8, no U+0085 in a line comment, no U+FEFF after the first byte |

Hostile converters to build first: trailing-space steganography; a comment added on one side only; a footer resurrected as `// @rt-data:` lines; rigid-slot drift (`Js.I (x)`); a string carried although it could be shared; alias lines reordered; an unescaped reserved name; a `Js.Eval` wrapped around a call; `Js.I` around the wrong operand extent; a U+0085 that turns comment text into code; a mark that `erase` drops but `respell` keeps.

The class features of Q18 add rows to the rule table and no new check, so they add hostile converters and no fault: a property closed one brace early or late; the accessors of a pair exchanged; a `: object,` cluster dropped, or added in front of a base class; `value` left unescaped in a setter body; a `virtual` written on a static member. The same holds for Q23: a `using` dropped from a declaration, which still compiles and never disposes; a `using (…) { }` statement in place of the declaration; a disposal call written out at the end of a block next to the `using`; a user member left as `Dispose`.

And for Q26 to Q29. Several of these still compile and run unchanged, so only the round-trip law catches them: a `readonly` dropped; a `private` written on a public name, or a `Z23` name left `public`; a `virtual` on a private method; a `public` dropped from a type declaration that no alias happens to name; a scaffold line whose target differs from what its carrier yields; a line for a `type` alias moved behind the namespace line; a carrier without its scaffold line, or a scaffold line without its carrier; a generated alias that lists the parameter names in another order than pre-order; a literal mark that names an alias; a `using` dropped from an optional resource.

## 21. Z3, Lean, differential execution, A/B

- **Z3.** New meta-theorems under the existing four-gate protocol (`Q1` soundness with a complete unsat core, `Q2` per-branch non-vacuity, `Q3` discriminability with a witness, `Q4` coupling to the live Rust validator). Candidates: the identifier escape and the trailing-underscore rule are injective on bounded strings and avoid the reserved sets; the slot assignment of every rule is an order-preserving bijection on free slots; the scaffold rule for line terminator and BOM is invertible; dealing a list of parameter names out to the function types of a target in pre-order, by their parameter counts, is injective; `JsBits` operators equal the ECMAScript operators; the `for fresh` pattern equals the per-iteration environment for bounded iteration counts; comment blanking preserves the token classification.
- **Lean, leg E.** `phase7-ir-lens/lean/JsBjsLens.lean` exists (section 23.5): a concrete model of the lexer, of the type-blind reader of section 8.1 and of the two gated directions of `JS <=> BJS`, with the elaborator as untrusted advice. It is the first of the standalone modules; `make verify` and the CI `lean` job check it.
- **Lean, standalone.** `phase7-ir-lens/HubLens.lean` over an abstract document (`gaps`, `tokens`) and an abstract rule table: if every rule's slot map is an order-preserving bijection on free slots and the cluster grammar is deterministic, the induced maps are mutually inverse and conserve the free gaps in order. Corollaries: comment conservation, trivia independence, no sidecar. A second module states the soundness of the collection checker (18.4). A third states the exit-path lowering of `using` (section 14.4) over the structured statements of `JS-MIR`: on every path that leaves a scope without a trap, each disposer declared so far runs exactly once, in reverse order.
- **Lean package.** `babel-js-lean` gains an executable model of `erase` and of both respellers for the first-version rule table, pinned theorems, poison tests, and vectors for the live Rust-to-Lean bridge.
- **Differential execution.** The compiled C#-S text becomes a fifth engine next to Node.js, the interpreter, Clang++ and the MIR-shaped .NET build. A fuzzer over the strict domain generates layout as well as programs: comments in every free slot, mixed line terminators, a BOM, a missing final newline.
- **A/B duel.** Phase 7 gets its own Team A and Team B Lean modules and duel entry. Team B's first targets are the hostile converters of section 20 and the invisible-character classes the Phase 6 verifier already audits.

## 22. Implementation

### 22.1 Phases

| Phase | Content |
|---|---|
| 7.0 | Frontend prerequisites: a lossless token-and-gap lexer; mandatory commas *(owner, Q15)*; strict-domain diagnostics with positions; a depth guard that ends the process with code 102 without unwinding, in every engine (18.4). Named records are already nominal (section 23.4) |
| 7.1 | Hub form: lexer, parser, type checker with marks as claims, `elaborate`, `erase`; `ZSG-1` on leg E. `type` aliases and function types inside function types are part of this phase, since today's frontend accepts both *(owner, Q27)* |
| 7.2 | C#-S: both respellers, the prelude, the scaffold with its namespace line and both kinds of alias line *(owner, Q28)*; `ZSG-1` on leg R and on the composites; the fifth engine |
| 7.3 | The isolated verifier module, faults, hostile converters, `normalize` |
| 7.4 | Z3 meta-theorems, Lean modules, A/B duel, receipts and exact-count gates |
| 7.5 | Retire the C# half of the footer lens *(owner, Q10)*; reword Core Principle 6 |
| 7.6 | Classes with interfaces, static members and accessors *(owner, Q18)*, then `readonly` fields, private names and abstract classes *(owner, Q26)*; `Disposable` classes and `using`, lowered by exit-path insertion *(owner, Q23)*; then optionals, and with them optional resources *(owner, Q29)*; then the dynamic tier, each with its own corpus samples. The token-level type stripper that prepares the source for Node.js learns to erase `interface` declarations, `implements` clauses, `override`, `readonly`, `abstract` with every abstract member, and field types. Samples with `using` need Node.js 24 or later as the oracle; an older Node.js must fail them, not skip them |
| 7.7 | With the C++ leg: `BJS <=> C++-S`, and the choice of native cycle reclamation *(owner, Q16)* |

### 22.2 Changes that must move together

- **A new rule in the table** → both directions of its leg, the verifier's independent respeller, the Lean rule table, a hostile converter that only the new check catches, a corpus witness for `ZSG-5`, and the strict-domain diagnostics.
- **A new builtin member** → the elaborator's builtin table, both respellers, the prelude, the reserved bare list of section 10.3, and the dialect version.
- **A prelude change** → the hash pinned by `ZF14` and the dialect version.
- **A scaffold change** → both respellers, the verifier's scaffold check (`ZF10`), the prelude (its half of `Program` shares the namespace), and every stored C#-S file.
- **A new standalone `.lean` module** → the explicit lists in `Makefile` and `.github/workflows/ci.yml`, and a `cp` line in `deploy/package-release.sh` for the new directory.
- **A new fault, hostile converter, theorem, pinned theorem or poison** → the exact-count gates in `verify/mod.rs` and `verify/rattle_roundtrip.rs`.
- **Retiring the C# footer lens** changes the Phase 6 counts (hostile converters, faults witnessed) that are gated exactly today.

### 22.3 Proposed wording for Core Principle 6

To be applied when phase 7.5 lands, not before:

> **Mandatory `JS <=> C++20` & `JS <=> C# 13` Source Byte-Identity Gates.** Every conversion direction (`JS -> C++20 -> JS`, `C++20 -> JS -> C++20`, `JS -> C# 13 -> JS`, and `C# 13 -> JS -> C# 13`) MUST preserve exact original source bytes (`[u8] == [u8]`, including BOM, CRLF/LF, comments, indentation, and IEEE-754 `-0.0` spellings). For C# 13 the identity is zero-sidecar: every source byte is carried by a live token or a gap of the C# text through the `BJS` hub form (`JS <=> BJS <=> C# 13`, gates `ZSG-1`–`ZSG-8`), with no footer, payload or comment-borne data; a source outside the strict domain is refused, and the `normalize` command that rewrites it records `strict_source_byte_identical: false`. C++20 keeps the sealed-footer lens until its hub respelling lands. Enforced by converter self-gates, isolated `VerifierDoor`, `make verify`, CI, and `make deploy-check`.

---

# Part VII: Evidence

## 23. What was executed

Everything in this section ran on one Windows 11 host on 2026-12-26 and can be re-run with `bash docs/verification-plan/phase7-ir-lens/check.sh`.

### 23.1 Tools

| Tool | Version | Role |
|---|---|---|
| `babel-js` | debug build of commit `61b66ff` | `babel-js run`: the reference interpreter. Z3 is absent on this host, so every function ran on its unoptimized baseline |
| .NET SDK | 11.0.101; the examples target `net9.0`, `LangVersion` 13.0, `RollForward=LatestMajor`, and ran on runtime 11.0.1 | compiles and runs the C#-S files with the prototype prelude |
| Perl, `cmp`, Bash | 5.44.0, GNU diffutils 3.12, 5.3.20 | the transcription scripts and byte comparison |
| Lean | 4.16.0 (`x86_64-w64-windows-gnu`, commit `128a1e6b0a82`), the release archive of `leanprover/lean4` unpacked under `build/tools/`, which git ignores | checks the model of section 23.5 and runs it on the stored files |

Absent on this host: Node.js, Z3, a C++ compiler, `make`. No Node oracle, no Z3 query and no `make verify` stands behind this document. Lean stands behind section 23.5 only.

### 23.2 The 178 checks

The inputs are the eight samples of `sources/samples/`, three stress variants written for layout (`stress/`: LF with tabs, comments in free slots and no final newline; BOM with CRLF and aligned record fields; LF with irregular spacing around bit operators), one twin probe, and five hand-written examples: the object model, the class features of Q18, disposal (Q23, Q29), the class extras of Q26, and type aliases (Q27, Q28).

| Step | What is compared | Checks | Result |
|---|---|---|---|
| 1 | For each of 11 files: `elaborate(js)` = stored `.bjs`; `erase(bjs)` = the JavaScript source; `respell(bjs)` = stored `.cs`; `respell⁻¹(cs)` = stored `.bjs`. Together these give both composites. Byte comparison with `cmp`. | 44 | all equal |
| 2 | For each of 11 files: blank every comment in the C#, convert back, compare the live text with that of the comment-free JavaScript. | 11 | all equal |
| 3 | For 17 files: the comment sequence, extracted from each form on its own, is byte-identical in the JavaScript, the hub form and the C# (the twin probe has no hub form). A file without a comment would count as a failure. | 17 | all equal |
| 4 | For 17 files: the C# has `K + 1` more lines than the JavaScript, and each line keeps its terminator, indentation, blank lines, `//` comment text and trailing whitespace. `K` is read from the C# file: 2 for a file without aliases, 12 for the type-alias example. | 17 | all hold |
| 5 | 17 C#-S programs compile with 0 errors and print the expected output; for the 13 that today's frontend accepts, the expected output is also re-derived from `babel-js run`. The type-alias example is one of the 13. | 30 | all equal |
| 6 | 59 hazard probes: 35 must fail with a named compiler error, 24 must build and print a predicted value. | 59 | all as predicted |

The scaffold of every stored C# file changed after the owner's answer to Q28 (the namespace line, and `public` on type declarations). The eleven generated files were regenerated by the scripts and converted back to their hub forms byte for byte before they replaced the stored ones; the hand-written files and the hazard probes were edited by a script. The counts above are those of a run after that change.

Deliberate defects, each planted in one stored C# file and then removed, confirmed that the script can fail. The first two tables below are from earlier states of the folder, before the scaffold changed; the third is from the present state. In between, when the script had 158 checks, three defects were planted in `disposal.cs`: a changed number and a deleted `using` each failed one check, the program output, and two exchanged comments failed two.

| Planted defect | Failures | Checks that still passed |
|---|---|---|
| one number changed | 4: two byte comparisons, the live-token comparison, the program output | comment sequence, line conservation |
| the text of one comment changed | 4: two byte comparisons, the comment sequence, line conservation | the live-token comparison, which is the independence `ZSG-2` asks for |
| two comments swapped | 3: two byte comparisons, the comment sequence | the live-token comparison and line conservation, which is why `ZSG-4` is a gate of its own |

The same was done for the hand-written class-feature example, which steps 1 and 2 do not cover.

| Planted defect in `class_features.cs` | Failures | Checks that still passed |
|---|---|---|
| one number changed | 1: the program output | comment sequence, line conservation |
| two `//` comments exchanged | 2: the comment sequence, line conservation | the program output |

Seven defects were planted in the present state, with one full run each. Every file was restored afterwards and compared with a copy of its original.

| Planted defect | File | Failures out of 178 |
|---|---|---|
| a number changed in a call | `probes/type_aliases.cs` | 1: the program output |
| the target of a `type` alias line changed from `double` to `string` | `probes/type_aliases.cs` | 1: the build (CS0019) |
| the initializer of a private field changed | `probes/class_extras.cs` | 1: the program output |
| two `//` comments exchanged | `probes/class_extras.cs` | 2: the comment sequence, line conservation |
| `using` deleted from the declaration of an optional resource | `probes/disposal.cs` | 1: the program output, because the disposer no longer runs |
| `public` deleted from a record declaration | `samples/06_records_geometry.cs` | 3: two byte comparisons and the live-token comparison. The program still builds and prints the same, so only the byte checks see it |
| the namespace line deleted | `samples/03_closures_counter.cs` | 5: two byte comparisons, an error from a script, the live-token comparison, the build (CS0103) |

The sixth row is the case the hand-written examples lack: a defect that changes neither comments nor lines nor output is caught only where a script recomputes the C# from the hub form.

### 23.3 Hazard probes

| Probe | Result |
|---|---|
| Direct invocation of a parenthesized lambda | error CS0149 |
| Inner block shadows an outer local; outer redeclaration after an inner one | error CS0136, twice |
| `both(a < b, c > (d))` | error CS0307 / CS0118 |
| `a + b;` as a statement | error CS0201 |
| `1e999d` | error CS0594 |
| Trailing comma in an argument list | error CS1525 |
| `;;` between class members | error CS1519 |
| Record type and function with one name | error CS0102 |
| Function named like the scaffold class | error CS0542 |
| A `using` alias whose target names another `using` alias | error CS0246 |
| `var x = c ? 1d : undefined;` | error CS0173 |
| `1e-999d`, `5e-324d`, `2.5e-324d` | builds; prints `0`, `5e-324`, `5e-324` |
| Lambda parameter, and local in a lambda body, shadowing an outer local | both build; print 43 |
| U+0085 inside a `//` comment | builds; the text after it is compiled (prints 5) |
| `s.Length / t.Length` against the same with `(double)` casts | builds; prints 2 and 2.6 |
| `both(a < b, (c > (d)))`, `both(a < b, c > d)` | build |
| `///` and `/** */` comments | build; no documentation warnings |
| Plain C# `for` with a capturing closure | builds; prints 333 where JavaScript gives 210 |
| `"\x41B".length()` | builds; prints 1 where the JavaScript literal has length 2 |
| A local named like its type; `_` and `__` as identifiers | build; print 7 and 10 |
| `JsOptU<double> x = c ? 1d : undefined;` | builds; the conditional is target-typed |
| An interface that inherits one member name from two interfaces, called through | error CS0121 |
| A class member named like its class | error CS0542 |
| A static and an instance member with one name; a getter and a setter as two declarations | error CS0102, twice |
| A field offered for an interface property; a field declared in an interface | error CS0535; error CS0525 |
| `this` in a static method | error CS0026 |
| `JsArr<Dog>` assigned to `JsArr<Animal>` | error CS0029 |
| An override that adds a setter | error CS0546 |
| A class with the right members and no `implements`, passed where the interface is expected | error CS1503 |
| A static field written through a derived class | builds; prints 5, where JavaScript leaves the base class's field at 0 |
| An override with only `get` over a property with `get` and `set`, followed by an assignment | builds; the base setter runs (prints 7), where JavaScript throws |
| A field redeclared in a derived class | builds with warning CS0108; prints 1 and 2, where JavaScript prints 2 and 2 |
| A base constructor that calls an overridden method | builds; prints 7, where JavaScript reads `undefined` |
| An interface that repeats a member it inherits | builds with warning CS0108; prints `item` through both interfaces |
| `using` in the initializer of a `for` (H40) | error CS1525 |
| A class with a `Dispose` method that does not name `IDisposable`, in a `using` declaration (H41) | error CS1674 |
| Assignment to a `using` variable (H42) | error CS1656 |
| A `Dispose` method with another signature, offered for `IDisposable` (H43) | error CS0738 |
| A trap inside a `using` scope (H44) | builds; the process ends with code 101 and no disposer runs |
| A trap inside a disposer (H45) | builds; the process ends with code 101 and the disposers still pending do not run |
| A `using` variable that holds `null` (H46) | builds; the body runs and nothing is disposed |
| A `using` alias that names a nested type declared without an accessibility word (H47) | error CS0122 |
| A `using` alias inside the class body (H48) | error CS1529, with CS1513 and CS1022 |
| A `using` alias and a method with one name (H49) | builds; prints 42 |
| A `readonly` field assigned in a method, in a lambda inside the constructor, and in a derived constructor (H50) | error CS0191, three times |
| `new` of an abstract class (H51) | error CS0144 |
| A class that leaves an inherited abstract member unimplemented (H52) | error CS0534 |
| An abstract member in a class that is not abstract (H53) | error CS0513 |
| A private member used from a derived class (H54) | error CS0122 |
| A private member declared abstract (H55) | error CS0621 |
| `using JsOptN<double> x = 1d;` (H56) | builds and runs: for an optional type the compiler does not ask whether the base type is disposable |
| `JsOptN<Maybe>`, where `Maybe` is an alias of `JsOptU<double>`, initialized with `undefined` (H57) | error CS0029 |
| An alias and a record named in lower-case letters only (H58) | builds with warning CS8981, twice; prints 7 |
| An alias of an optional type: test, narrowed read, conversions from a value and from `undefined` (H59) | builds; prints 3 and `true` |

Where a row names JavaScript behaviour, it is that of ECMA-262. It was not executed: the frontend has no classes and no `using`, and Node.js is absent on this host. The probes are the files `H01` to `H59` in `probes/hazards/`, and `expected.tsv` holds what the script expects of each. For H44 and H45 the script compares the output only; the exit code 101 was read in a separate run.

### 23.4 Frontend observations

Run in this session with the same `babel-js` build.

- A loop `for (let i …)` whose body pushes `(): number => i` returns 210, so the interpreter already implements per-iteration bindings.
- `function add(a: number b: number)`, `[1 2 3]` and `add(xs[0] xs[2])` are accepted and the program returns 4: the parser does not require commas *(owner, Q15)*.
- The frontend accepts `;` and line breaks as record separators; a trailing comma in a record type, in a literal, in a parameter list and in an argument list; an unannotated `let`; single-quoted strings; `\xHH` and `\u{…}`. It reads a function without a return type as returning `void`, and it infers the return type of an arrow that has none. Section 11 refuses each of these or says how it is carried.
- A record of alias `Point` is refused where an alias `Vec` with the same fields is expected, as an argument and as an initializer, and a literal takes the alias its context expects. Named records are therefore already nominal.
- A bare block statement is accepted and scopes its bindings. `"r" + i` with a number `i` is refused: `+` takes two numbers or two strings.
- `type Meters = number;`, an alias of a record (`type Origin = Point;`) and a function type inside a function type are all accepted today: three small programs print 42, 12 and 42. Today's footer lens converts each of them to C# and back byte for byte (`compile --roundtrip`, then `reverse`, at `tier=baseline`), and the alias names appear nowhere in the C# text it writes: they travel in the payload. A zero-sidecar lens has to host them in the C# text, which is what Q27 decided. The JavaScript of the type-alias example runs on this frontend as it stands. A union type is not accepted (`Expected Semi, found '|'`), so optionals are new to the frontend.
- The parser has no `throw`, `try`, `catch` or `finally`; the words are reserved and nothing else. The Node.js wrapper ends a trap with `process.exit(101)` and turns an engine `RangeError` into exit code 102 by catching it at the top level. Section 14.4 depends on both facts.

### 23.5 The Lean model of leg E

`phase7-ir-lens/lean/JsBjsLens.lean` is one standalone module of Core Lean 4 (`Init` only, no declared axiom, no proof hole). `lean` checks it in about ten seconds, and step 7 of `check.sh` repeats what this section reports.

**What the module defines.** A text is a list of code units. `lex` cuts it into the lexemes of section 8.1. `scan` is the type-blind reader of section 8.1: it answers with an edit script (keep, insert, delete) or refuses. `erase` accepts the script only behind the three checks of section 8.1. `toBjs` and `toJs` are the two directions of the leg for an arbitrary function `adv` from JavaScript text to hub text, which stands for `elaborate`: `toBjs` accepts `adv j` only if `erase` gives `j` back, and `toJs` accepts `erase b` only if `adv` gives `b` back.

**What it proves.** 42 theorems. `#print axioms` reports no axiom for 26 of them, `propext` for 13, and `propext` with `Quot.sound` for 3.

| Theorems | Statement |
|---|---|
| T01 | lexing loses nothing: the lexemes of a text, concatenated, are the text |
| T02 to T04 | an edit script that passes the edit check conserves comments and line terminators in order, string and number literals in order, and the number of line terminators |
| T05 to T07 | the same for every result of erasure, **for every reader**: the three checks give it, not `scan` |
| T08 to T12 | **for every elaborator**: `JS -> BJS -> JS` and `BJS -> JS -> BJS` are the identity on bytes, the two directions are inverse partial functions, and each is injective |
| T13 | an accepted conversion conserves line terminators, comments and literals, whatever the elaborator proposed |
| T14 to T16 | inverse partial functions compose, so leg E followed by any second leg with the same property gives both composites of Core Principle 6 |
| W01 to W12 | witnesses, by kernel evaluation: one hub text and its erasure for every respelling of section 6.2 and every mark of section 6.3, a text with a byte order mark, comments, tabs and CR LF, and an elaborator for which the premises of T08 and T09 hold |
| F01 to F06 | faults: for each of the three checks a hostile reader that the full checks refuse and that is accepted once exactly that check is off; for each gate an elaborator that is accepted once the gate is off; and `erase` alone cannot tell two hub texts apart that differ in a mark |
| H01 to H08 | hazards: the `dyn(` collision, the three token fusions of section 8.2, the rigid slots, unmarked literals, JavaScript spellings in hub text, second spellings of a type atom |

**What it was run on.** The module ends in a small program: `lean --run JsBjsLens.lean a.js a.bjs …` erases each hub file and compares the result with the JavaScript file. All 16 stored pairs agree byte for byte: the eight samples, the three stress files, and the five hand-written examples of `probes/`. This is the first time a tool read the hand-written hub forms.

The same binary checked the 21 standalone proof modules of Phases 0 to 6 on this host (`lean <file>`, exit code 0 for each, 142 seconds in all). Until then no Lean proof of this repository had been run on the authoring host.

**What the model does not show.**

- *Completeness.* Nothing proves that `scan` reads the hub text of every program of the strict domain. The evidence is the witnesses and the 16 files.
- *Agreement with the frontend.* Nothing relates the brackets and positions `scan` assumes to the parse of the JavaScript frontend. The theorems are about bytes and lexemes.
- *`elaborate`.* It is not modelled: it is the arbitrary function `adv`. What the theorems say holds for every such function, and says nothing about which programs a real `elaborate` accepts.
- *The token law for a hostile reader.* The edit check lets a reader insert or delete any word, punctuator or single space. T05 to T07 therefore protect comments, line terminators, literals and all other white space from a wrong reader, and nothing else. That every edit of `scan` is an instance of a rule of section 6 is true by reading its definition, not by a theorem.
- *Lexemes are not ECMAScript tokens.* `1e-5` is three lexemes, `>>=` is three, a regular-expression literal and a template literal are not lexemes at all (the frontend refuses both).

## 24. What was not shown

- **No lens exists.** The four scripts in `phase7-ir-lens/tools/` are regular-expression transcriptions of the rules that the eleven files exercise. They are type-blind and depend on two facts about their inputs: every literal initializes an annotated binding, and no user member is named `length` or `push`. They implement neither the identifier map nor the alias-name escapes nor carried literals. Of the scaffold they write and check the namespace line and the lines for function types; they know nothing of `type` aliases, of function types inside function types, or of classes.
- **The whitespace half of `ZSG-2`** was not checked, because the scripts anchor on line starts.
- **The five hand-written examples** (`probes/object_model.*`, `probes/class_features.*`, `probes/disposal.*`, `probes/class_extras.*`, `probes/type_aliases.*`). The three forms of each were written by hand, and a tool checked only the order of the comments and line conservation between the JavaScript and the C#. The C# forms compiled without warnings, and their 25, 18, 52, 13 and 6 output lines equal predictions written before the C# was built. Nothing yet tests that the mapping of these examples is invertible: a `readonly` deleted from the C# of the class-extras example, for instance, would pass every check of the script.
  - For the first four, the JavaScript was never parsed or run: the frontend has no classes, optionals, dynamic tier or `using`, and Node.js is absent. The predictions are from ECMAScript semantics.
  - For the type-alias example, the JavaScript is accepted by today's frontend, and `babel-js run` prints the same six lines as the C#.
  - The hub form of all five is read by the Lean model of leg E, which reproduces the JavaScript from it (section 23.5). No tool reads their hub form for leg R.
- **Leg E beyond bytes.** The Lean model proves byte identity and conservation for every elaborator. It does not prove that the reader accepts every program of the strict domain, nor that it brackets a text the way the frontend parses it (section 23.5).
- **`using` outside C#.** Three statements of section 14.4 rest on documentation and were not run: that `process.exit` in Node.js and `std::exit` in C++ run no pending disposer, that a stack overflow in .NET ends the process without running `finally`, and that an engine `RangeError` in Node.js runs the disposers of the scopes it passes. The exit-path lowering does not exist, and no Node.js of version 24 or later was available to run the JavaScript form.
- **Rules marked C or D** in section 9 have no automated round-trip evidence. For the rules marked C, the C# form compiles and behaves as intended; that the mapping is invertible is argued in this document, not tested, and their slot assignments are not yet written out.
- **Diagnostics** were observed with the compiler of SDK 11.0.101 at `LangVersion` 13.0. CI uses .NET 9, which the examples target but which was not available to run them here.
- **TypeScript.** Where this document says what TypeScript accepts or refuses (`override`, `abstract`, `readonly`, private names, `implements` by shape), that is from its documentation. No TypeScript compiler ran in this session; the frontend's own checker is what will decide.
- **Warnings.** The lens output is not free of compiler warnings and is not meant to be: a warning that describes the user's program stays (an unused local in sample 02, a variable compared with itself in the twin probe). A type name or alias name in lower-case ASCII letters draws CS8981 at its declaration (H58); the build file of the dialect is to disable that warning, as the prelude does for `console` *(default; open, OI-19)*. This was noticed late and the example project does not do it yet.
- **Everything in Parts V and VI** is plan. In particular, no property of any collector was checked in this session.

---

# Part VIII: Open issues for the owner

## 25. Open issues

Each has a default that this document already follows.

| | Issue | Default and recommendation |
|---|---|---|
| OI-11 | Dialect version | carried by a live scaffold token when the first incompatible dialect appears: the namespace name, `BabelJsProgram` until then |
| OI-12 | Optimized C# | stays the output of `compile`, MIR-shaped and not reversible; the lens output is never optimized by `babel-js` |
| OI-13 | Phase 6 exact counts once the C# footer lens is retired | recount at phase 7.5; the gates in code stay authoritative |
| OI-18 | The accessibility word on record, class and interface declarations (section 14) | `public`. `internal` compiles as well; one of the two is required (H47) |
| OI-19 | Warning CS8981 for a type name or alias name in lower-case letters (H58) | disable it in the build file of the dialect, which pins the language version. The alternative is to refuse such names |
| OI-20 | Generic classes, interfaces and aliases | not in the first version. The owner was asked about three other class features (Q26) and not about this one |

Closed: OI-7, OI-9 and OI-10 by Q16, Q17 and Q19; OI-15, OI-16, OI-4 and OI-8 by Q20 to Q23; OI-1, OI-2, OI-3, OI-5 and OI-6 by Q24 to Q27; OI-17 by Q29. OI-14 (records nominal or structural) needed no decision: today's frontend already treats named records as nominal (section 23.4), and the design keeps that.

Two of the options put to the owner described a cost that the design, once worked out, does not have. The option for `type` aliases said that the declaration's own line would have no C# counterpart; the carrier of section 10.5 gives it one, so line-for-line conservation holds without an exception. The option for `using` said that it needs `SuppressedError`; section 14.4 explains why it does not. One cost was not stated when Q27 was asked and was put to the owner afterwards: hosting both kinds of alias needs the namespace line of Q28, one more scaffold line in every file.
