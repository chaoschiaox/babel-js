.PHONY: all build test clean run-phase0 run-phase1 verify fmt clippy help setup

# Default target
all: build test

# Setup project directories
setup:
	mkdir -p build/artifacts build/reports build/dist
	mkdir -p tmp
	@echo "✓ Project directories created"

# Build all binaries
build: setup
	cd sources && cargo build --release
	cp sources/target/release/phase0 build/artifacts/ 2>/dev/null || true
	@echo "✓ Binaries copied to build/artifacts/"

# Run all tests
test:
	cd sources && cargo test

# Clean build artifacts
clean:
	cd sources && cargo clean
	rm -rf build/artifacts/* build/reports/* build/dist/*
	rm -rf tmp/*
	@echo "✓ Build artifacts cleaned"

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

# Package for distribution
dist: build
	mkdir -p build/dist
	cp build/artifacts/phase0 build/dist/
	cp README.md LICENSE build/dist/
	cp -r sources/samples build/dist/
	tar -czf build/dist/verified-js-compiler-$(shell date +%Y%m%d).tar.gz -C build/dist .
	@echo "✓ Distribution package created in build/dist/"

# Generate test report
report: test
	mkdir -p build/reports
	cd sources && cargo test -- --format json > ../build/reports/test-results.json 2>&1 || true
	@echo "✓ Test report generated in build/reports/"

# Install to system
install: build
	@echo "Installing to /usr/local/bin (requires sudo)"
	sudo cp build/artifacts/phase0 /usr/local/bin/verified-js-phase0
	@echo "✓ Installed as: verified-js-phase0"

# Uninstall from system
uninstall:
	sudo rm -f /usr/local/bin/verified-js-phase0
	@echo "✓ Uninstalled"

# Help target
help:
	@echo "Available targets:"
	@echo "  make setup        - Create project directories"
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
	@echo "  make dist         - Create distribution package"
	@echo "  make report       - Generate test reports"
	@echo "  make install      - Install to system (requires sudo)"
	@echo "  make uninstall    - Uninstall from system"
	@echo "  make help         - Show this help"
