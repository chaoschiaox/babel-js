.PHONY: all setup build test clean run-phase0 run-phase1 run-phase2 run-phase3 run-phase4 run-phase5 run-phase6 verify fmt clippy check-fmt docs ci dist deploy-check report help

all: build test verify

setup:
	mkdir -p build/artifacts build/reports build/dist build/generated/cpp build/generated/csharp build/generated/phase6
	mkdir -p tmp
	@echo "✓ Project directories ready"

build: setup
	cd sources && cargo build --release
	@for bin in babel-js phase0 phase1 phase2 phase3 phase4 phase5 phase6; do \
		if [ -f "sources/target/release/$$bin" ]; then \
			cp "sources/target/release/$$bin" build/artifacts/; \
		fi; \
	done
	@echo "✓ Release binaries copied to build/artifacts/"

test:
	cd sources/roundtrip-verify && cargo test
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

run-phase6:
	cd sources && cargo run --release --bin phase6

verify: build
	@echo "Checking all Lean 4 proof & meta-verification modules for zero sorry placeholders..."
	@! grep -rn --include="*.lean" -w "sorry" docs/verification-plan/
	@if command -v lean >/dev/null 2>&1; then \
		set -e; \
		echo "Running Lean 4 kernel on all 22 standalone proof modules (8 core + 14 fable A/B duels)..."; \
		for f in \
			docs/verification-plan/demo/ConstFold.lean \
			docs/verification-plan/demo/BugDemo.lean \
			docs/verification-plan/demo/TestSuite.lean \
			docs/verification-plan/phase0-implementation/Complete.lean \
			docs/verification-plan/phase0-implementation/DCE-Complete.lean \
			docs/verification-plan/phase5-verification/JsMirRefinement.lean \
			docs/verification-plan/phase6-roundtrip/RoundtripBijection.lean \
			docs/verification-plan/phase7-ir-lens/lean/JsBjsLens.lean \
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
			docs/verification-plan/ab-duel/Phase5TeamB.lean \
			docs/verification-plan/ab-duel/Phase6TeamA.lean \
			docs/verification-plan/ab-duel/Phase6TeamB.lean; do \
			ELAN_TOOLCHAIN=leanprover/lean4:v4.16.0 lean "$$f" >/dev/null; \
		done; \
		echo "✓ All 22 standalone Lean 4 proof modules kernel-verified"; \
		if command -v lake >/dev/null 2>&1; then \
			echo "Building Rattle-methodology babel-js-lean package (Proved.lean + 307-poison Recheck binary)..."; \
			if [ "$$(uname -s)" = "Darwin" ] && [ -x /usr/bin/clang ]; then \
				(cd docs/verification-plan/babel-js-lean && LIBRARY_PATH=/opt/homebrew/lib LEAN_CC=/usr/bin/clang lake build >/dev/null); \
			else \
				(cd docs/verification-plan/babel-js-lean && lake build >/dev/null); \
			fi; \
			echo "✓ babel-js-lean Proved.lean verified (trustLevel=0 307/307 poison Recheck runs in verify-all)"; \
		fi; \
	else \
		echo "Note: 'lean' binary not installed on this host (checked in GitHub Actions CI); running live Z3 + 4-way + round-trip verification..."; \
	fi
	./build/artifacts/babel-js verify-all --receipt build/reports/phase5-verification-receipt.json
	@echo "Enforcing CLI byte-identical source round-trip gate (JS <=> C++20 and JS <=> C# 13) across all corpus files..."
	@set -e; \
	RT_GATE_DIR="tmp/rt-byte-gate"; \
	rm -rf "$$RT_GATE_DIR"; \
	mkdir -p "$$RT_GATE_DIR/rt" "$$RT_GATE_DIR/bare"; \
	for js in sources/samples/*.js; do \
		stem=$$(basename "$$js" .js); \
		./build/artifacts/babel-js compile "$$js" --out-dir "$$RT_GATE_DIR/rt" --roundtrip >/dev/null; \
		./build/artifacts/babel-js reverse "$$RT_GATE_DIR/rt/$$stem.cpp" --out "$$RT_GATE_DIR/rt/$$stem.from_cpp.js" >/dev/null; \
		./build/artifacts/babel-js reverse "$$RT_GATE_DIR/rt/$$stem.cs" --out "$$RT_GATE_DIR/rt/$$stem.from_cs.js" >/dev/null; \
		cmp -s "$$js" "$$RT_GATE_DIR/rt/$$stem.from_cpp.js"; \
		cmp -s "$$js" "$$RT_GATE_DIR/rt/$$stem.from_cs.js"; \
		./build/artifacts/babel-js compile "$$js" --out-dir "$$RT_GATE_DIR/bare" >/dev/null; \
		./build/artifacts/babel-js cpp-to-js "$$RT_GATE_DIR/bare/$$stem.cpp" --out "$$RT_GATE_DIR/bare/$$stem.cpp.js" >/dev/null; \
		./build/artifacts/babel-js reverse "$$RT_GATE_DIR/bare/$$stem.cpp.js" --out "$$RT_GATE_DIR/bare/$$stem.recovered.cpp" >/dev/null; \
		cmp -s "$$RT_GATE_DIR/bare/$$stem.cpp" "$$RT_GATE_DIR/bare/$$stem.recovered.cpp"; \
		./build/artifacts/babel-js cs-to-js "$$RT_GATE_DIR/bare/$$stem.cs" --out "$$RT_GATE_DIR/bare/$$stem.cs.js" >/dev/null; \
		./build/artifacts/babel-js reverse "$$RT_GATE_DIR/bare/$$stem.cs.js" --out "$$RT_GATE_DIR/bare/$$stem.recovered.cs" >/dev/null; \
		cmp -s "$$RT_GATE_DIR/bare/$$stem.cs" "$$RT_GATE_DIR/bare/$$stem.recovered.cs"; \
	done; \
	rm -rf "$$RT_GATE_DIR"
	@echo "✓ Byte-identical JS <=> C++20 and JS <=> C# 13 source gates passed across all corpus files"
	@echo "✓ Formal verification gate passed"

fmt:
	cd sources/roundtrip-verify && cargo fmt
	cd sources && cargo fmt

clippy:
	cd sources/roundtrip-verify && cargo clippy --all-targets -- -D warnings
	cd sources && cargo clippy --all-targets -- -D warnings

check-fmt:
	cd sources/roundtrip-verify && cargo fmt --check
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
	@echo "  make run-phase6   - Run Phase 6 (Byte-Identical JS <-> C++20/C#13 Round-Trip + Rattle 8-Stage Gate)"
	@echo "  make fmt          - Format Rust code"
	@echo "  make clippy       - Run Clippy linter (-D warnings)"
	@echo "  make check-fmt    - Verify formatting"
	@echo "  make ci           - Run full check-fmt + clippy + test + verify gate"
	@echo "  make dist         - Package verified release archive via deploy/"
	@echo "  make deploy-check - Package & verify unpacked release archive"
	@echo "  make clean        - Clean build and scratch directories"
