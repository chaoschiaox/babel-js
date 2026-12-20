# Typed JavaScript Verification Corpus (`sources/samples/`)

Eight real Typed JavaScript programs compiled end-to-end by `babel-js` into Structured `JS-MIR`, freestanding **C++20** (`clang++` native binary), and **C# 13** (`.NET 9` binary), and differentially verified against **Node.js**:

1. [`01_arithmetic_fold.js`](01_arithmetic_fold.js) — Nested constant folding, ternary branching, and IEEE-754 `-0.0` sign preservation (`1 / (-0.0 + (-0.0)) === -Infinity` vs `1 / (-0.0 + 0.0) === Infinity`).
2. [`02_pure_dce.js`](02_pure_dce.js) — Backward-liveness dead code elimination across sequential blocks and shadowed bindings.
3. [`03_closures_counter.js`](03_closures_counter.js) — First-class lexical closures capturing both immutable values and mutable counter cells (`makeCounter`).
4. [`04_recursion_fib_gcd.js`](04_recursion_fib_gcd.js) — Recursive `fib(10)`, recursive `gcd(1071, 462)`, and small-function inlining (`square`, `addScaled`).
5. [`05_arrays_binary_search.js`](05_arrays_binary_search.js) — Heap `Array<number>`, `push`, in-place sorting, and bounds-checked binary search.
6. [`06_records_geometry.js`](06_records_geometry.js) — Structural heap records (`Point`, `Rect`), field mutation, area and perimeter calculation.
7. [`07_loops_collatz_sum.js`](07_loops_collatz_sum.js) — `while` Collatz stopping time and `for` loop with `continue` and `break` verifying ECMA-262 step-on-`continue` behavior.
8. [`08_bitwise_murmur3.js`](08_bitwise_murmur3.js) — ECMAScript `ToInt32` / `ToUint32` bitwise operations (`|`, `&`, `^`, `~`, `<<`, `>>`, `-1 >>> 0`) and 32-bit Murmur3 avalanche mixing.
