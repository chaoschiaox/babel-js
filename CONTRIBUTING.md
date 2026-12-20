# Contributing to `babel-js`

Thank you for contributing to the formally verified JavaScript-to-C++/C# compiler!

## Development Setup

### Prerequisites

1. **Rust** (1.75+ with `rustfmt` and `clippy`)
2. **Z3** (`brew install z3` on macOS or `apt-get install z3` on Ubuntu)
3. **C++20 Compiler** (`clang++` or `g++`)
4. **.NET SDK 9.0+** (`dotnet` for C# 13 target verification)
5. **Node.js 20+** (`node` for reference ECMAScript differential verification)
6. **Lean 4** (optional locally via `elan`; verified on every push in `.github/workflows/ci.yml`)

### Clone & Build

```bash
git clone https://github.com/chaoschiaox/babel-js.git
cd babel-js
make build
make test
make verify
```

---

## Engineering & Verification Rules

1. **Ground Truth & Honesty:** Never claim a proof or test passed without running it. State clearly which checks ran locally (`cargo test`, `z3`, `clang++`, `dotnet`, `node`) vs. in CI (`lean`).
2. **Zero `unsafe` & Zero Warnings:** All Rust code in `sources/` must compile under `#![forbid(unsafe_code)]` and `cargo clippy --all-targets -- -D warnings`.
3. **Zero `sorry` & Zero `TODO`s:** Committed `.lean` files must never contain `sorry` (for negative bug demonstrations, prove the existential refutation `∃ e, ... ≠ ...` instead). Create GitHub issues rather than leaving `TODO` comments.
4. **Non-Vacuity:** Any new Z3 SMT check should be accompanied by an adversarial mutant test confirming that breaking the transformation flips `UNSAT` to `SAT`.

---

## Git Workflow

- Work directly on `main` (do not create feature branches unless maintaining an external fork).
- Keep commits atomic and use Conventional Commits (`feat`, `fix`, `docs`, `test`, `verify`, `refactor`, `perf`).
- Run `make ci && make deploy-check` before pushing.
- Include the attribution trailer when co-authored with Claude Code:
  ```text
  Co-Authored-By: Claude Code <noreply@anthropic.com>
  ```

---

## License

Contributions are licensed under the [MIT License](LICENSE).
