# Project Structure

Organized directory layout for the verified JavaScript compiler project.

## Root Directory

```
babel-js/
├── README.md              # Project overview and quick start
├── CONTRIBUTING.md        # Contribution guidelines
├── CLAUDE.md              # Development rules for Claude Code
├── LICENSE                # MIT License
├── Makefile              # Build automation
├── build.rs              # Build script (future use)
├── PROJECT-STRUCTURE.md  # This file
├── .gitignore            # Git ignore patterns
├── .github/              # GitHub Actions CI/CD
│   └── workflows/
│       ├── ci.yml               # Main CI pipeline
│       └── markdown-link-check.json
```

## Source Code (`sources/`)

Main implementation directory for Rust code.

```
sources/
├── Cargo.toml            # Rust project configuration
├── Cargo.lock            # Dependency lock file
├── src/
│   ├── main.rs           # Library root (future)
│   ├── phase0/           # Phase 0: Minimal verified compiler
│   │   ├── core_ir.rs    # Core IR types and semantics
│   │   └── main.rs       # Executable demonstration
│   ├── phase1/           # Phase 1: Functions (planned)
│   ├── phase2/           # Phase 2: Arrays and objects (planned)
│   └── lib.rs            # Library exports (future)
├── samples/              # Example JavaScript programs
│   ├── README.md
│   ├── example1.js       # Constant folding demo
│   └── example2.js       # DCE demo
├── tests/                # Integration tests (future)
└── benches/              # Benchmarks (future)
```

## Documentation (`docs/`)

All project documentation, research, and verification plans.

```
docs/
├── verification-plan/           # Formal verification strategy
│   ├── README.md
│   ├── 00-executive-summary.md
│   ├── 01-language-subset.md
│   ├── 02-core-ir-design.md
│   ├── 03-verification-strategy.md
│   ├── 04-syntax-semantic-conversion.md
│   ├── 05-execution-plan.md
│   ├── demo/                    # Lean 4 proof demonstrations
│   │   ├── ConstFold.lean      # 100% verified constant folding
│   │   ├── BugDemo.lean        # Shows proofs catch bugs
│   │   └── TestSuite.lean
│   └── phase0-implementation/   # Phase 0 Lean proofs
│       ├── Complete.lean
│       ├── DCE-Complete.lean
│       └── VERIFICATION-REPORT.md
├── wiki/                        # Research notes
│   ├── index.md
│   ├── log.md
│   ├── concepts/               # Key concepts
│   ├── analyses/               # Technical analyses
│   └── sources/                # Research sources
└── raw/                        # Raw research data
    └── formal-verification/
```

## Build Outputs (`build/`)

Generated during compilation. Not committed to git.

```
build/
├── artifacts/            # Compiled binaries
│   └── phase0           # Phase 0 executable
├── reports/             # Test and analysis reports
│   └── test-results.json
└── dist/                # Distribution packages
    └── verified-js-compiler-YYYYMMDD.tar.gz
```

## Temporary Files (`tmp/`)

Scratch space for temporary files. Not committed to git.

```
tmp/
└── (temporary build artifacts, test outputs, etc.)
```

## Directory Purposes

### Source Organization

- **`sources/src/phase{N}/`** - Each verification phase has its own module
- **`sources/samples/`** - Example programs for testing and demonstration
- **`sources/tests/`** - Integration tests (future)
- **`sources/benches/`** - Performance benchmarks (future)

### Documentation Organization

- **`docs/verification-plan/`** - Formal verification documentation
- **`docs/wiki/`** - Research notes and analysis
- **`docs/raw/`** - Raw research data before processing

### Build Organization

- **`build/artifacts/`** - Compiled binaries ready to run
- **`build/reports/`** - Test results, coverage reports
- **`build/dist/`** - Packaged distributions for release

## File Naming Conventions

### Rust Files
- `snake_case.rs` for module files
- `main.rs` for binary entry points
- `lib.rs` for library roots
- `mod.rs` for module declarations

### Documentation Files
- `kebab-case.md` for documentation
- `UPPERCASE.md` for top-level important files
- `README.md` in each directory for navigation

### Lean Files
- `PascalCase.lean` for Lean 4 modules and theorems

## Adding New Phases

When implementing a new phase:

1. Create `sources/src/phase{N}/` directory
2. Add binary target in `sources/Cargo.toml`
3. Create `docs/verification-plan/phase{N}-implementation/`
4. Add Lean proofs in the phase implementation directory
5. Update this structure document

## Build Process Flow

```
make build
  ↓
  make setup (create directories)
  ↓
  cargo build --release
  ↓
  copy binaries to build/artifacts/
  ↓
  ready to run or package
```

## CI/CD Pipeline

GitHub Actions workflow (`.github/workflows/ci.yml`):

1. **Test Job**
   - Format checking
   - Clippy linting
   - Unit tests
   - Build release binaries
   - Run Phase 0 demo

2. **Lean Job**
   - Install Lean 4
   - Verify all proofs

3. **Docs Job**
   - Check markdown links
   - Verify documentation completeness

## Quick Navigation

- Source code: `sources/src/`
- Documentation: `docs/`
- Build outputs: `build/artifacts/`
- Examples: `sources/samples/`
- Proofs: `docs/verification-plan/demo/`

---

**Last Updated:** 2026-12-20
