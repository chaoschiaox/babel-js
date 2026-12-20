# Typed JavaScript Subset Definition

**Date:** 2026-12-20  
**Based on:** 14 formal-verification research documents

## Overview

This document defines the **Core JavaScript** subset accepted by the verified compiler. The design follows the principle from verified compilers: restrict the source to a language with a tractable formal semantics.

**Research finding:** "Verified compilers restrict the source to a language with a formal semantics. A typed-subset contract with a small formally defined core is the only tractable option."

## Design Principles

1. **Static typing required** — Every variable/parameter/return must have a declared type
2. **No dynamic code evaluation** — `eval`, `new Function`, dynamic `import()` refused at compile time
3. **No reflection** — `Proxy`, `Reflect` not supported
4. **Explicit async boundary** — Phase 1 refuses async/await; Phase 2 requires explicit state machine
5. **Garbage collection only** — No manual memory management
6. **Deterministic evaluation order** — Match ECMAScript specification order

## Supported Language Features (Phase 1)

### Core Types

```typescript
// Primitive types
let x: number;        // IEEE-754 double (including -0, NaN, ±Infinity)
let s: string;        // UTF-16 strings (including lone surrogates)
let b: boolean;       // true, false
let n: null;          // null only
let u: undefined;     // undefined only

// Compound types
let arr: Array<T>;    // Homogeneous arrays
let obj: {x: number, y: string};  // Record types with known fields
let fn: (x: number) => string;    // Function types

// Explicitly excluded Phase 1:
// - symbol (no Symbol support)
// - bigint (no BigInt support)
// - Any, unknown (must be concrete types)
```

**Research basis:** CompCert IEEE-754 reasoning, CakeML word64 semantics. No precedent for BigInt or Symbol mechanisation found.

### Variable Declarations

```typescript
// Supported
let x: number = 42;
const y: string = "hello";

// Block scoping only - no hoisting
{
  let z: number = 1;
  // z visible here
}
// z not visible here

// Explicitly excluded:
// - var (use let/const only)
// - Temporal dead zone across function boundaries
// - Destructuring (Phase 2)
```

**Research basis:** ES5.1 semantics (KJS, JSCert) have mechanised `let`/`const` scoping.

### Functions

```typescript
// Named functions
function add(x: number, y: number): number {
  return x + y;
}

// Arrow functions
const multiply = (x: number, y: number): number => x * y;

// Closures supported
function makeCounter(): () => number {
  let count: number = 0;
  return (): number => {
    count = count + 1;
    return count;
  };
}

// Recursion and mutual recursion supported
function fib(n: number): number {
  if (n <= 1) return n;
  return fib(n - 1) + fib(n - 2);
}

// Explicitly excluded Phase 1:
// - Rest parameters (...args)
// - Default parameters
// - Generators (function*)
// - Async functions
// - Methods with 'this' binding (use closures)
```

**Research basis:** CakeML closure conversion (verified), verified Dafny-subset compiler supports recursion.

### Control Flow

```typescript
// Conditionals
if (condition) {
  // ...
} else {
  // ...
}

// Ternary
let x: number = condition ? 1 : 0;

// While loops
while (condition) {
  // ...
  if (earlyExit) break;
  if (skip) continue;
}

// For loops (desugared to while)
for (let i: number = 0; i < 10; i = i + 1) {
  // ...
}

// Explicitly excluded:
// - for...in, for...of (no iteration protocol)
// - switch/case (use if/else)
// - Labeled statements
// - try/catch/finally (Phase 2)
```

**Research basis:** Verified Dafny subset includes while loops with break/continue.

### Arrays

```typescript
// Literal creation
let arr: Array<number> = [1, 2, 3];

// Indexing (bounds-checked at runtime)
let x: number = arr[0];
arr[1] = 42;

// Length
let len: number = arr.length;

// Push (only method in Phase 1)
arr.push(4);

// Explicitly excluded Phase 1:
// - Array.prototype methods (map, filter, reduce - add in Phase 2)
// - Sparse arrays (all indices 0..length-1 must be initialized)
// - Negative indices
// - Non-integer indices
```

**Research basis:** CakeML arrays, SafeJIT array semantics (verified).

### Objects

```typescript
// Record types with known fields
type Point = {x: number, y: number};

let p: Point = {x: 10, y: 20};
let xCoord: number = p.x;
p.y = 30;

// Nested objects supported
type Rectangle = {
  topLeft: Point,
  bottomRight: Point
};

// Explicitly excluded Phase 1:
// - Dynamic property names
// - Property deletion
// - Getters/setters
// - Prototype chains (no Object.create, no __proto__)
// - Object.assign, Object.keys, etc.
// - Optional properties (all fields required)
```

**Research basis:** CoreC++ object model (Isabelle/HOL), CakeML records.

### Operators

```typescript
// Arithmetic (IEEE-754 semantics)
x + y, x - y, x * y, x / y, x % y
-x, +x

// Comparison (no coercion)
x === y, x !== y    // Strict equality only
x < y, x <= y, x > y, x >= y

// Logical
!x, x && y, x || y

// Bitwise (ToInt32 conversion)
x & y, x | y, x ^ y, ~x
x << y, x >> y, x >>> y

// Explicitly excluded:
// - == and != (use === and !==)
// - Comma operator
// - in, instanceof, typeof, delete
// - Automatic type coercion (strict types only)
```

**Research basis:** CompCert's IEEE-754 and bitwise semantics.

### Strings

```typescript
// Literals (UTF-16)
let s: string = "hello";
let t: string = 'world';

// Concatenation
let combined: string = s + " " + t;

// Length
let len: number = s.length;

// Character access (bounds-checked)
let ch: string = s[0];  // Returns 1-char string

// Explicitly excluded Phase 1:
// - String.prototype methods (substring, indexOf, etc. - Phase 2)
// - Template literals
// - Unicode escapes beyond \uXXXX
// - Lone surrogates (accepted but no special handling)
```

**Research basis:** CakeML string semantics, SafeJIT string representation.

## Explicitly Refused Features

These features are **compile-time errors** in Phase 1:

### Dynamic Code

```typescript
// ERROR: eval not supported
eval("1 + 1");

// ERROR: new Function not supported  
let fn = new Function("x", "return x + 1");

// ERROR: dynamic import not supported
import("./module.js");
```

**Research basis:** "Refusal is the only step with a precedent in practice; a verified interpreter would be CakeML-scale."

### Async and Concurrency

```typescript
// ERROR: async/await not supported (Phase 1)
async function fetchData() { }
await promise;

// ERROR: Promises not supported (Phase 1)
new Promise((resolve, reject) => { });

// ERROR: Generators not supported
function* generator() { yield 1; }

// ERROR: SharedArrayBuffer/Atomics not supported
let sab = new SharedArrayBuffer(1024);
```

**Research basis:** "No proof-assistant mechanisation of ECMAScript promises, the job queue or an event loop was found."

### Reflection and Metaprogramming

```typescript
// ERROR: Proxy not supported
new Proxy(obj, handler);

// ERROR: Reflect not supported
Reflect.get(obj, "prop");

// ERROR: WeakRef/FinalizationRegistry not supported
new WeakRef(obj);
```

**Research basis:** "No precedent for a collector with JavaScript semantics (WeakRef, FinalizationRegistry)."

### Classes and Prototypes

```typescript
// ERROR: class syntax not supported (Phase 1 - use closures)
class Rectangle {
  constructor(width, height) { }
}

// ERROR: Prototype manipulation not supported
Object.setPrototypeOf(obj, proto);
obj.__proto__ = proto;

// ERROR: this binding (Phase 1)
obj.method();  // No implicit 'this'
```

**Research basis:** CoreC++ mechanises fragments only. Phase 2 may add classes with explicit translation to closures.

### Advanced Types

```typescript
// ERROR: Symbol not supported
let sym: symbol = Symbol("key");

// ERROR: BigInt not supported (Phase 1)
let big: bigint = 123n;

// ERROR: Typed arrays not supported (Phase 1)
let buf: Uint8Array = new Uint8Array(10);

// ERROR: RegExp not supported (Phase 1)
let re: RegExp = /pattern/;
```

**Research basis:** No mechanised BigInt semantics found. RegExp mechanisation exists (POPL 2026) but Phase 1 excludes.

## Type System

### Nominal vs. Structural

**Structural typing** for objects (like TypeScript):

```typescript
type Point2D = {x: number, y: number};
type Vector2D = {x: number, y: number};

// Compatible - same structure
let p: Point2D = {x: 1, y: 2};
let v: Vector2D = p;  // OK
```

### Null and Undefined

**Strict null checks** (always enabled):

```typescript
let x: number = null;        // ERROR
let y: number | null = null; // OK

function getLength(s: string | null): number {
  if (s === null) return 0;
  return s.length;  // s: string here (flow-sensitive typing)
}
```

### Type Inference

**Local inference only** - explicit annotations required at:
- Function parameters
- Function return types  
- Exported module bindings

**Inference allowed for:**
- Local `let`/`const` with initializer
- Closures where parameter types are evident from context

## Formal Semantics Strategy

### Small-Step Operational Semantics

Following CompCert and CakeML precedent:

```
Inductive step : state → trace → state → Prop :=
  | step_assign : ∀ env x e v,
      eval_expr env e = Some v →
      step (State env (Assign x e :: rest))
           E0
           (State (update env x v) rest)
  | step_call : ∀ env f args vf vargs body,
      eval_expr env f = Some (Closure params body env') →
      eval_exprs env args = Some vargs →
      step (State env (Call f args :: rest))
           E0
           (State env' (body :: (Return rest env) :: nil))
  | ...
```

**Research basis:** CompCert small-step semantics (300-600 LOC per IR), CakeML big-step semantics.

### Type Safety Theorem

**Progress + Preservation:**

```
Theorem type_safety : ∀ Γ e τ,
  Γ ⊢ e : τ →
  (is_value e ∨ 
   ∃ e', e ⟶ e') ∧
  (∀ e', e ⟶ e' → Γ ⊢ e' : τ).
```

**Research basis:** CoreC++ type safety (Isabelle/HOL), CakeML type soundness.

### Memory Model

**Garbage-collected heap** - no explicit allocation/deallocation:

- Object identity via heap addresses
- Strong updates (mutable fields)
- No dangling pointers (GC prevents)
- No memory leaks (GC reclaims unreachable objects)

**Research basis:** CertiGC garbage_collect_isomorphism theorem, CakeML GC.

## Test262 Coverage

**Target:** Pass 100% of test262 core tests for supported subset.

**Strategy:**
1. Enumerate supported features using test262 feature tags
2. Run test262 with `--features` filter
3. Expected passing: ~2,000-3,000 tests (numbers, strings, arrays, functions, closures)
4. Expected excluded: ~40,000+ tests (async, classes, destructuring, etc.)

## Relationship to TypeScript

**Input format:** TypeScript strict mode with restrictions

```typescript
// Valid input file
// tsconfig.json: {"strict": true, "noImplicitAny": true}

function factorial(n: number): number {
  if (n <= 1) return 1;
  return n * factorial(n - 1);
}

export function main(): number {
  return factorial(5);
}
```

**Compiler checks:**
1. TypeScript type checks (strict mode)
2. Subset restrictions (no async, no eval, etc.)
3. Explicit type annotations on function boundaries

## Phase 2 Additions (Future)

Planned expansions requiring additional verification effort:

- **Exceptions:** try/catch/finally with verified unwinding
- **Classes:** Desugar to closures with verified translation
- **Destructuring:** Pattern matching with verified compilation  
- **String methods:** substring, indexOf, etc. with verified semantics
- **Array methods:** map, filter, reduce with verified higher-order functions
- **BigInt:** Mechanised arbitrary-precision arithmetic
- **Async/await:** Verified state-machine transformation (high effort)

## Related Documents

- `02-core-ir-design.md` — How this subset maps to Core IR
- `03-verification-strategy.md` — Mechanisation approach
- `demo/semantics.lean` — Small-scale Lean 4 formalization

## Sources

Based on findings from:
- `docs/wiki/analyses/formal-verification-for-js-converters.md` (nine hard items)
- `docs/wiki/concepts/mechanised-semantics.md` (what exists for JavaScript)
- `docs/wiki/sources/javascript-formal-semantics.md` (KJS, JSCert, ESMeta)
- `docs/wiki/sources/latest-verified-compilers-2026.md` (SafeJIT, CertiRocq)
