.PHONY: all build test clean run-phase0 run-phase1 verify fmt clippy help

# Default target
all: build test

# Build all binaries
build:
	cd sources && cargo build --release

# Run all tests
test:
	cd sources && cargo test

# Clean build artifacts
clean:
	cd sources && cargo clean
	rm -rf build/*

# Run Phase 0 demo
run-phase0:
	cd sources && cargo run --release --bin phase0

# Run Phase 1 demo (when implemented)
run-phase1:
	cd sources && cargo run --release --bin phase1

# Verify Lean proofs
verify:
	@echo "Verifying Lean proofs..."
	cd docs/verification-plan/demo && lean ConstFold.lean
	cd docs/verification-plan/demo && lean TestSuite.lean
	@echo "✓ All proofs verified"

# Format code
fmt:
	cd sources && cargo fmt

# Run clippy
clippy:
	cd sources && cargo clippy -- -D warnings

# Check formatting
check-fmt:
	cd sources && cargo fmt --check

# Run benchmarks
bench:
	cd sources && cargo bench

# Generate documentation
docs:
	cd sources && cargo doc --no-deps --open

# Full CI check
ci: check-fmt clippy test verify
	@echo "✓ All CI checks passed"

# Help target
help:
	@echo "Available targets:"
	@echo "  make build        - Build all binaries (release mode)"
	@echo "  make test         - Run all tests"
	@echo "  make clean        - Remove build artifacts"
	@echo "  make run-phase0   - Run Phase 0 demo"
	@echo "  make run-phase1   - Run Phase 1 demo"
	@echo "  make verify       - Verify Lean proofs"
	@echo "  make fmt          - Format Rust code"
	@echo "  make clippy       - Run clippy linter"
	@echo "  make check-fmt    - Check code formatting"
	@echo "  make bench        - Run benchmarks"
	@echo "  make docs         - Generate documentation"
	@echo "  make ci           - Run all CI checks"
	@echo "  make help         - Show this help"
