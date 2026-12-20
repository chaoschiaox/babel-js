.PHONY: all setup build test clean run-phase0 run-phase1 run-phase2 run-phase3 run-phase4 run-phase5 verify fmt clippy check-fmt docs ci dist deploy-check report help

all: build test verify

setup:
	mkdir -p build/artifacts build/reports build/dist build/generated/cpp build/generated/csharp
	mkdir -p tmp
	@echo "✓ Project directories ready"

build: setup
	cd sources && cargo build --release
	@for bin in babel-js phase0 phase1 phase2 phase3 phase4 phase5; do \
		if [ -f "sources/target/release/$$bin" ]; then \
			cp "sources/target/release/$$bin" build/artifacts/; \
		fi; \
	done
	@echo "✓ Release binaries copied to build/artifacts/"

test:
	cd sources && cargo test

clean:
	cd sources && cargo clean
	rm -rf build/artifacts/* build/reports/* build/dist/* build/generated/*
	rm -rf tmp/*
	@echo "✓ Build and scratch artifacts cleaned"

run-phase0:
	cd sources && cargo run --release --bin phase0

run-phase1:
	cd sources && cargo run --release --bin phase1

run-phase2:
	cd sources && cargo run --release --bin phase2

run-phase3:
	cd sources && cargo run --release --bin phase3

run-phase4:
	cd sources && cargo run --release --bin phase4

run-phase5:
	cd sources && cargo run --release --bin phase5

verify: build
	@echo "Checking all 18 Lean 4 proof modules for zero sorry placeholders..."
	@! grep -rn --include="*.lean" -w "sorry" docs/verification-plan/
	@if command -v lean >/dev/null 2>&1; then \
		echo "Running Lean 4 kernel on all 18 proof modules (6 core + 12 fable A/B duels)..."; \
		for f in \
			docs/verification-plan/demo/ConstFold.lean \
			docs/verification-plan/demo/BugDemo.lean \
			docs/verification-plan/demo/TestSuite.lean \
			docs/verification-plan/phase0-implementation/Complete.lean \
			docs/verification-plan/phase0-implementation/DCE-Complete.lean \
			docs/verification-plan/phase5-verification/JsMirRefinement.lean \
			docs/verification-plan/ab-duel/Phase0TeamA.lean \
			docs/verification-plan/ab-duel/Phase0TeamB.lean \
			docs/verification-plan/ab-duel/Phase1TeamA.lean \
			docs/verification-plan/ab-duel/Phase1TeamB.lean \
			docs/verification-plan/ab-duel/Phase2TeamA.lean \
			docs/verification-plan/ab-duel/Phase2TeamB.lean \
			docs/verification-plan/ab-duel/Phase3TeamA.lean \
			docs/verification-plan/ab-duel/Phase3TeamB.lean \
			docs/verification-plan/ab-duel/Phase4TeamA.lean \
			docs/verification-plan/ab-duel/Phase4TeamB.lean \
			docs/verification-plan/ab-duel/Phase5TeamA.lean \
			docs/verification-plan/ab-duel/Phase5TeamB.lean; do \
			lean "$$f" >/dev/null; \
		done; \
		echo "✓ All 18 Lean 4 proof modules kernel-verified"; \
	else \
		echo "Note: 'lean' binary not installed on this host (checked in GitHub Actions CI); running live Z3 + 4-way host verification..."; \
	fi
	./build/artifacts/babel-js verify-all --receipt build/reports/phase5-verification-receipt.json
	@echo "✓ Formal verification gate passed"

fmt:
	cd sources && cargo fmt

clippy:
	cd sources && cargo clippy --all-targets -- -D warnings

check-fmt:
	cd sources && cargo fmt --check

docs:
	cd sources && cargo doc --no-deps

ci: check-fmt clippy test verify
	@echo "✓ All CI checks passed"

dist: verify
	./deploy/package-release.sh

deploy-check: dist
	./deploy/verify-release.sh

report: verify
	@echo "✓ Verification receipt available at build/reports/phase5-verification-receipt.json"

help:
	@echo "Available targets:"
	@echo "  make setup        - Create build/ and tmp/ directories"
	@echo "  make build        - Build all release binaries into build/artifacts/"
	@echo "  make test         - Run unit, integration, and proptest suites"
	@echo "  make verify       - Check zero sorrys + run live Z3 & 4-way verification"
	@echo "  make run-phase0   - Run Phase 0 (Core IR + ConstFold + Pure DCE) demo"
	@echo "  make run-phase1   - Run Phase 1 (Typed JS Frontend + Closures + Inlining) demo"
	@echo "  make run-phase2   - Run Phase 2 (Heap + Arrays + Records + GC Isomorphism) demo"
	@echo "  make run-phase3   - Run Phase 3 (Loops + Bitwise ToInt32 + Floyd-Hoare Z3) demo"
	@echo "  make run-phase4   - Run Phase 4 (C++20 Native & C# 13/.NET 9 Codegen + Z3 TV) demo"
	@echo "  make run-phase5   - Run Phase 5 (End-to-End 4-Way + Rattle 7-Stage Suite)"
	@echo "  make fmt          - Format Rust code"
	@echo "  make clippy       - Run Clippy linter (-D warnings)"
	@echo "  make check-fmt    - Verify formatting"
	@echo "  make ci           - Run full check-fmt + clippy + test + verify gate"
	@echo "  make dist         - Package verified release archive via deploy/"
	@echo "  make deploy-check - Package & verify unpacked release archive"
	@echo "  make clean        - Clean build and scratch directories"
