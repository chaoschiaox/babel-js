# Typed JavaScript Subset Specification (`babel-js`)

**Date:** 2026-12-20  
**Based on:** 18 formal-verification research documents (`docs/raw/formal-verification/`) and ECMA-262 17th Edition (June 2026)

---

## 1. Design Principles

Verified compilers require a source language with deterministic, statically analyzable semantics. Historical full-language JavaScript mechanizations cover only **ES5** (`JSCert`, POPL 2014, Coq) and **ES5.1** (`KJS`, PLDI 2015, K framework — note that ES5.1 predated ES2015 `let`/`const` block scoping, classes, promises, and proxies), while `SafeJIT` (2026, Lean 4) restricts JavaScript to a small non-eval subset to prove machine-code memory safety.

`babel-js` defines a **strictly typed ES2015+ core subset** that is simultaneously:
1. **Valid executable JavaScript** (runs unmodified on **Node.js `v22.23.0`** after stripping optional TypeScript type annotations, providing a ground-truth ECMAScript reference oracle);
2. **Statically typed without implicit coercions** (every variable, parameter, and return type is statically known);
3. **Free of dynamic code loading and reflection** (`eval`, `new Function`, `with`, `Proxy`, `Reflect`, and loose `==`/`!=` are rejected at compile time).

---

## 2. Supported Language Constructs (Phases 0–5)

### 2.1 Types
- `number` — IEEE-754 binary64 (`f64`), preserving `-0.0`, `NaN`, `±Infinity`, and `std::fmod` remainder semantics.
- `i32` (via TypeScript annotation or `(e | 0)` `ToInt32` operations) — signed 32-bit two's-complement integer with ECMAScript bitwise semantics.
- `boolean` — `true` and `false` (strictly boolean conditions required in `if`, `while`, `for`, `?:`, `&&`, `||`, `!`).
- `string` — immutable UTF-8/ASCII-clean strings with `+` concatenation, `===`/`!==`, and `.length`.
- `void` — unit return type for side-effecting functions (`console.log(...)`).
- `Array<T>` / `T[]` — homogeneous dynamically sized heap arrays with bounds-checked `arr[i]`, `arr[i] = v`, `arr.length`, and `arr.push(v)`.
- `{ f1: T1, f2: T2, ... }` — structural heap records with fixed statically known fields (`obj.f`, `obj.f = v`).
- `(T1, T2, ...) => R` — first-class function and lexical closure types (including mutable captured bindings).

### 2.2 Bindings & Scoping
- `let x: T = expr;` and `const y: T = expr;` (lexical block scoping, lowered to unique alpha-renamed `VarId`s in `JS-MIR`; `var` hoisting is **refused**).

### 2.3 Operators (Deterministic Left-to-Right Evaluation)
- **Numeric (`number`):** `+`, `-`, `*`, `/`, `%`, unary `-`
- **Strict equality & relational:** `===`, `!==`, `<`, `<=`, `>`, `>=`
- **Logical (short-circuit boolean):** `!a`, `a && b`, `a || b`, ternary `cond ? thenExpr : elseExpr`
- **ECMAScript `ToInt32` / `ToUint32` bitwise (§13.9, §13.12):**
  - `a & b`, `a | b`, `a ^ b`, `~a` (32-bit signed two's-complement result)
  - `a << b` (shifts left by `b & 31`, signed `int32_t` result)
  - `a >> b` (arithmetic shift right by `b & 31`, signed `int32_t` result)
  - `a >>> b` (logical shift right by `b & 31`, unsigned `uint32_t` widened to `f64`, e.g., `-1 >>> 0 === 4294967295`)

### 2.4 Control Flow, Functions & Host Output
- `if (cond) { ... } else { ... }`
- `while (cond) { ... }` and `for (let i = init; cond; step) { ... }` with `break;` and `continue;` (note: `continue` inside `for` executes `step` before re-testing `cond`, matching ECMA-262 §14.7.4.2!)
- Named top-level functions (`function f(x: number): number { ... }`), recursion, nested functions, and arrow/function closures (`(y: number): number => x + y`)
- Observable host trace intrinsic: `console.log(expr)` (recorded in `.verdict.axioms` and compared line-for-line across Node.js, `JS-MIR`, C++20, and C# 13).

---

## 3. Explicitly Refused Constructs (Compile-Time Errors)

| Category | Refused Syntax / API | Reason |
|---|---|---|
| Dynamic code | `eval(...)`, `new Function(...)`, dynamic `import(...)`, `with (...)` | Undecidable static control/type graph; breaks AOT & formal verification |
| Coercing equality & legacy `var` | `==`, `!=`, `var`, `delete`, `in`, `typeof` on untyped `any` | Eliminates implicit ToPrimitive/ToNumber coercion bugs and function-scope hoisting |
| Metaprogramming & weak GC | `Proxy`, `Reflect`, `WeakRef`, `FinalizationRegistry`, `__proto__`, `Object.setPrototypeOf` | No mechanized semantics exists; arbitrary getter/trap side effects on property access |
| Concurrency & async | `async`, `await`, `Promise`, `function*`, `yield`, `SharedArrayBuffer`, `Atomics` | Out of scope for sequential deterministic multi-target compilation |

---

## Related Documents

- [`02-core-ir-design.md`](02-core-ir-design.md) — Lowering this subset to Structured `JS-MIR`
- [`03-verification-strategy.md`](03-verification-strategy.md) — Proving `JS-MIR` passes and C++20/C# 13 emission
- [`phase5-verification/JsMirRefinement.lean`](phase5-verification/JsMirRefinement.lean) — Core Lean 4 proofs for closures, arrays, and `ToInt32` bitwise operators
