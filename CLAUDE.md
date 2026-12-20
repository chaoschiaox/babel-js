# Claude Code Project Rules

## Project Overview

This is a formally verified JavaScript-to-C++/C# compiler with machine-checked correctness proofs in Lean 4. The project prioritizes correctness over all other concerns.

## Core Principles

1. **Verification First** - Every optimization must have a correctness proof
2. **Semantic Preservation** - Transformations must preserve program meaning
3. **Machine-Checked** - All proofs must be validated by Lean 4 kernel
4. **Executable Demos** - Every verified component has a working Rust implementation

## Languages and Tools

- **Rust** - Implementation language (use `cargo` for all builds)
- **Lean 4** - Proof assistant (version 4.3+)
- **English Only** - All documentation, comments, and commit messages in English

## Code Standards

### Rust Code

- Use `cargo fmt` before committing
- Run `cargo clippy` and fix all warnings
- Write doc comments for public APIs
- Include semantic preservation tests for all optimizations
- Proof-to-code ratio target: < 2:1

### Lean 4 Proofs

- No `sorry` placeholders in committed code
- Document theorems with one-line comments
- Use structural induction for recursive types
- Prove helper lemmas before main theorems
- Keep proofs readable and maintainable

### File Organization

```
sources/
├── src/
│   ├── phase0/        # Minimal verified compiler
│   │   ├── core_ir.rs # IR types and semantics
│   │   └── main.rs    # Executable demo
│   ├── phase1/        # Functions and closures (planned)
│   └── lib.rs         # Library root (future)
└── Cargo.toml
```

## Testing Requirements

Every new feature must include:

1. **Unit tests** - Test individual functions
2. **Integration tests** - Test full compilation pipeline
3. **Semantic preservation tests** - Prove optimizations preserve meaning
4. **Property-based tests** - Use `proptest` for randomized testing

Example semantic preservation test:

```rust
#[test]
fn test_optimization_preserves_semantics() {
    let program = /* original program */;
    let optimized = optimize(&program);
    
    let env = HashMap::new();
    assert_eq!(
        exec(&env, &program),
        exec(&env, &optimized)
    );
}
```

## Verification Workflow

For every verified component:

1. **Write specification** - What should the code do?
2. **Implement in Rust** - Working code with tests
3. **Model in Lean** - Formal semantics
4. **Prove correctness** - Machine-checked proof
5. **Validate** - Run tests to confirm

## Commit Guidelines

- Use conventional commits: `<type>(<scope>): <subject>`
- Types: `feat`, `fix`, `docs`, `test`, `verify`, `refactor`, `perf`
- Always include attribution line:
  ```
  Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>
  ```

Examples:
```
feat(phase0): Add constant folding with verified proof

verify(dce): Complete dead code elimination proof

test(core-ir): Add property-based tests for evaluation
```

## Git Workflow

- Work on `main` branch only
- Commit frequently with clear messages
- Push after completing each phase
- Keep commits atomic and focused

## Documentation Standards

### Code Comments

- **Rust**: Document public APIs with `///`
- **Lean**: One-line theorem descriptions
- **Inline comments**: Only for non-obvious logic
- **No TODO comments**: Create issues instead

### Project Documentation

- Keep README.md up-to-date with current status
- Update verification plan as work progresses
- Document all design decisions
- Include examples for complex concepts

## Performance Considerations

- Profile before optimizing
- Benchmark with `criterion`
- Keep proof-to-code ratio low
- Avoid premature abstraction

## Security and Safety

- No unsafe Rust without detailed justification
- Validate all external inputs
- Keep trusted computing base minimal
- Document all assumptions

## Review Standards

Before requesting review:

1. ✅ All tests pass: `cargo test`
2. ✅ No clippy warnings: `cargo clippy`
3. ✅ Formatted: `cargo fmt --check`
4. ✅ Proofs compile: `lean <file>.lean`
5. ✅ Documentation updated
6. ✅ Semantic preservation validated

## Common Patterns

### Adding a New Optimization

1. Write Rust implementation in `core_ir.rs`
2. Add semantic preservation test
3. Create Lean model in `docs/verification-plan/phase0-implementation/`
4. Prove correctness theorem
5. Document in verification report

### Adding a Test

```rust
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_feature_name() {
        // Arrange
        let input = /* ... */;
        
        // Act
        let result = function_under_test(&input);
        
        // Assert
        assert_eq!(result, expected);
    }
}
```

## Resources

- [Verification Plan](docs/verification-plan/README.md)
- [Core IR Design](docs/verification-plan/02-core-ir-design.md)
- [Execution Plan](docs/verification-plan/05-execution-plan.md)
- [Lean 4 Documentation](https://leanprover.github.io/lean4/doc/)

## Questions?

Open an issue on GitHub or see CONTRIBUTING.md for more details.

---

**Remember:** Correctness first, then performance. When in doubt, prove it.
