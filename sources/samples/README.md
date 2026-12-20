# Sample Programs

Example JavaScript programs for testing the verified compiler.

## Phase 0 Examples

### example1.js - Constant Folding
Demonstrates constant folding optimization that evaluates constant expressions at compile time.

**Input:**
```javascript
let x = 2 + 3;
let y = 4 + 5;
let z = x + y;
```

**After Optimization:**
```javascript
let x = 5;
let y = 9;
let z = x + y;
```

### example2.js - Dead Code Elimination
Shows removal of unused variable assignments while preserving program semantics.

**Input:**
```javascript
let a = 10 + 20;
let unused = 999;  // This line will be removed
let b = 5;
let result = a + b;
```

**After Optimization:**
```javascript
let a = 30;        // Also constant-folded
let b = 5;
let result = a + b;
```

## Running Examples

```bash
# From project root
cargo run --bin phase0

# Or using make
make run-phase0
```

## Adding New Examples

1. Create a `.js` file in this directory
2. Follow Phase 0 language subset (see docs/verification-plan/01-language-subset.md)
3. Add test case in `src/phase0/main.rs`
4. Document expected behavior

## Language Subset (Phase 0)

Supported features:
- Number literals: `42`, `3.14`
- Boolean literals: `true`, `false`
- Variables: `let x = ...`
- Arithmetic: `+`, `-`, `*`, `/`
- Conditionals: `if (cond) { ... } else { ... }`
- Return statements

Not yet supported (future phases):
- Functions and closures (Phase 1)
- Arrays and objects (Phase 2)
- Loops (Phase 3)
- Async/await (Phase 4+)
