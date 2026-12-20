# Contributing to Verified JavaScript Compiler

Thank you for your interest in contributing to this formally verified JavaScript compiler project!

## Development Setup

### Prerequisites

1. **Rust** (1.70+)
   ```bash
   curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh
   ```

2. **Lean 4** (4.3+)
   ```bash
   curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
   ```

3. **Git**
   ```bash
   git clone https://github.com/matthew/babel-js.git
   cd babel-js
   ```

### Building

```bash
cd sources
cargo build
cargo test
```

### Running the Demo

```bash
cargo run --bin phase0
```

## Project Structure

- `sources/src/phase0/` - Phase 0 implementation (minimal compiler)
- `sources/src/phase1/` - Phase 1 (functions, closures) - planned
- `docs/verification-plan/` - Formal verification documentation
- `docs/verification-plan/demo/` - Lean 4 proof demonstrations
- `docs/wiki/` - Research notes and analysis

## Contribution Guidelines

### Code Style

**Rust:**
- Follow standard Rust formatting: `cargo fmt`
- Run clippy: `cargo clippy`
- Add documentation for public APIs
- Write tests for new functionality

**Lean 4:**
- Use 2-space indentation
- Document theorems with one-line comments
- Prove helper lemmas before main theorems
- Use `sorry` as placeholder, mark with `-- TODO`

### Commit Messages

Follow conventional commits format:

```
<type>(<scope>): <subject>

<body>

<footer>
```

**Types:**
- `feat`: New feature
- `fix`: Bug fix
- `docs`: Documentation changes
- `test`: Test additions/changes
- `refactor`: Code refactoring
- `perf`: Performance improvements
- `verify`: Formal verification proofs

**Examples:**
```
feat(phase0): Add constant folding optimization

Implements constant folding pass that evaluates constant
expressions at compile time. Includes formal proof of
semantic preservation in Lean 4.

Closes #42

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>
```

```
verify(dce): Complete dead code elimination proof

Proves that DCE preserves program semantics using
environment equivalence relation. Closes 2 sorry's
from initial implementation.

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>
```

### Testing Requirements

All contributions must include:

1. **Unit tests** - Test individual functions
2. **Integration tests** - Test complete compilation pipeline
3. **Property-based tests** - Use `proptest` for randomized testing
4. **Semantic preservation tests** - Verify optimizations preserve meaning

Example test structure:

```rust
#[test]
fn test_optimization_preserves_semantics() {
    let original = /* ... */;
    let optimized = optimize(&original);
    
    let env = HashMap::new();
    let original_result = eval(&env, &original);
    let optimized_result = eval(&env, &optimized);
    
    assert_eq!(original_result, optimized_result);
}
```

### Verification Requirements

For verified components:

1. **Specification** - Write clear specification of what the code should do
2. **Implementation** - Implement in Rust
3. **Formal model** - Model in Lean 4
4. **Proof** - Prove correctness theorem
5. **Testing** - Validate with comprehensive tests

**Proof quality checklist:**
- [ ] No `sorry` placeholders
- [ ] All lemmas have docstrings
- [ ] Proof compiles with `lean <file>.lean`
- [ ] Proof-to-code ratio < 2:1
- [ ] All cases covered (structural induction)

### Pull Request Process

1. **Create a branch**
   ```bash
   git checkout -b feature/my-feature
   ```

2. **Make changes**
   - Write code
   - Write tests
   - Write proofs (if applicable)
   - Update documentation

3. **Test locally**
   ```bash
   cargo test
   cargo clippy
   cargo fmt --check
   ```

4. **Commit with attribution**
   ```bash
   git commit -m "feat: Add feature

   Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>"
   ```

5. **Push and open PR**
   ```bash
   git push origin feature/my-feature
   ```

6. **PR template** - Include:
   - Description of changes
   - Motivation and context
   - Testing performed
   - Verification status (if applicable)
   - Breaking changes (if any)

### Code Review Standards

Reviewers will check:

1. **Correctness** - Does the code work as intended?
2. **Tests** - Are there sufficient tests?
3. **Documentation** - Is the code well-documented?
4. **Style** - Does it follow project conventions?
5. **Verification** - Are proofs complete and correct?
6. **Performance** - Are there obvious performance issues?

### Areas for Contribution

#### High Priority

- **Phase 1 implementation** - Functions and closures
- **DCE proof completion** - Finish 2 remaining lemmas
- **Type system** - Implement type checking for Core IR
- **Parser** - Implement validated JavaScript parser

#### Medium Priority

- **Property-based testing** - Expand test coverage with proptest
- **Benchmarking** - Add criterion benchmarks
- **Documentation** - Improve API documentation
- **Error messages** - Better error reporting

#### Research

- **Translation validation** - Integrate SMT solver
- **LLVM IR backend** - Connect to LLVM via Vellvm
- **GC verification** - Formal memory management proofs
- **Parser verification** - Verified lexer/parser generation

### Questions and Discussions

- **GitHub Issues** - Bug reports and feature requests
- **GitHub Discussions** - Design discussions and questions
- **Pull Requests** - Code review and feedback

### License

By contributing, you agree that your contributions will be licensed under the MIT License.

## Learning Resources

### Formal Verification

- [Lean 4 Documentation](https://leanprover.github.io/lean4/doc/)
- [Theorem Proving in Lean 4](https://leanprover.github.io/theorem_proving_in_lean4/)
- [CompCert Papers](https://compcert.org/publications.html)
- [CakeML Papers](https://cakeml.org/publications.html)

### Compiler Design

- *Engineering a Compiler* by Cooper & Torczon
- *Modern Compiler Implementation in ML* by Appel
- *Types and Programming Languages* by Pierce

### Project Documentation

- [Verification Plan](docs/verification-plan/README.md)
- [Executive Summary](docs/verification-plan/00-executive-summary.md)
- [Language Subset](docs/verification-plan/01-language-subset.md)
- [Core IR Design](docs/verification-plan/02-core-ir-design.md)

---

Thank you for contributing to formally verified software! 🚀
