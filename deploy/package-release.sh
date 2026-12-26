#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
STAGE_DIR="$REPO_ROOT/build/dist/verified-js-compiler"
TARBALL="$REPO_ROOT/build/dist/verified-js-compiler-release.tar.gz"

mkdir -p "$REPO_ROOT/build/artifacts" "$REPO_ROOT/build/reports" "$REPO_ROOT/build/dist"
rm -rf "$STAGE_DIR" "$TARBALL"
mkdir -p "$STAGE_DIR/bin" "$STAGE_DIR/samples" "$STAGE_DIR/proofs" "$STAGE_DIR/reports"

for bin_name in babel-js phase0 phase1 phase2 phase3 phase4 phase5 phase6; do
    if [[ ! -x "$REPO_ROOT/build/artifacts/$bin_name" ]]; then
        echo "Missing binary $bin_name in build/artifacts/ — run 'make build' first." >&2
        exit 1
    fi
    cp "$REPO_ROOT/build/artifacts/$bin_name" "$STAGE_DIR/bin/"
done

cp "$REPO_ROOT/README.md" "$REPO_ROOT/LICENSE" "$REPO_ROOT/PROJECT-STRUCTURE.md" "$STAGE_DIR/"
cp -R "$REPO_ROOT/sources/samples/." "$STAGE_DIR/samples/"
cp "$REPO_ROOT/docs/verification-plan/demo/"*.lean "$STAGE_DIR/proofs/"
cp "$REPO_ROOT/docs/verification-plan/phase0-implementation/"*.lean "$STAGE_DIR/proofs/"
cp "$REPO_ROOT/docs/verification-plan/phase5-verification/"*.lean "$STAGE_DIR/proofs/"
cp "$REPO_ROOT/docs/verification-plan/phase6-roundtrip/"*.lean "$STAGE_DIR/proofs/"
cp "$REPO_ROOT/docs/verification-plan/phase7-ir-lens/lean/"*.lean "$STAGE_DIR/proofs/"
cp "$REPO_ROOT/docs/verification-plan/ab-duel/"*.lean "$STAGE_DIR/proofs/"
mkdir -p "$STAGE_DIR/proofs/babel-js-lean/BabelJs/Proofs"
cp "$REPO_ROOT/docs/verification-plan/babel-js-lean/lean-toolchain" \
   "$REPO_ROOT/docs/verification-plan/babel-js-lean/lakefile.toml" \
   "$REPO_ROOT/docs/verification-plan/babel-js-lean/TRUST.md" \
   "$REPO_ROOT/docs/verification-plan/babel-js-lean/BabelJs.lean" \
   "$REPO_ROOT/docs/verification-plan/babel-js-lean/Main.lean" \
   "$REPO_ROOT/docs/verification-plan/babel-js-lean/Recheck.lean" \
   "$STAGE_DIR/proofs/babel-js-lean/"
cp "$REPO_ROOT/docs/verification-plan/babel-js-lean/BabelJs/"*.lean "$STAGE_DIR/proofs/babel-js-lean/BabelJs/"
cp "$REPO_ROOT/docs/verification-plan/babel-js-lean/BabelJs/Proofs/"*.lean "$STAGE_DIR/proofs/babel-js-lean/BabelJs/Proofs/"

if [[ -f "$REPO_ROOT/build/reports/phase5-verification-receipt.json" ]]; then
    cp "$REPO_ROOT/build/reports/phase5-verification-receipt.json" "$STAGE_DIR/reports/"
fi
if [[ -f "$REPO_ROOT/build/reports/phase6-roundtrip-receipt.json" ]]; then
    cp "$REPO_ROOT/build/reports/phase6-roundtrip-receipt.json" "$STAGE_DIR/reports/"
fi

(
    cd "$STAGE_DIR"
    find bin samples proofs README.md LICENSE PROJECT-STRUCTURE.md -type f | sort | xargs shasum -a 256 > SHA256SUMS
)

tar -czf "$TARBALL" -C "$REPO_ROOT/build/dist" verified-js-compiler
echo "✓ Release archive created at: $TARBALL"
