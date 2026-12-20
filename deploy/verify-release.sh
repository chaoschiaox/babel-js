#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TARBALL="$REPO_ROOT/build/dist/verified-js-compiler-release.tar.gz"
VERIFY_DIR="$REPO_ROOT/tmp/deploy-verify"

if [[ ! -f "$TARBALL" ]]; then
    echo "Release archive not found at $TARBALL — running package-release.sh first..."
    "$REPO_ROOT/deploy/package-release.sh"
fi

rm -rf "$VERIFY_DIR"
mkdir -p "$VERIFY_DIR"
tar -xzf "$TARBALL" -C "$VERIFY_DIR"

UNPACKED="$VERIFY_DIR/verified-js-compiler"
(
    cd "$UNPACKED"
    shasum -a 256 -c SHA256SUMS >/dev/null
    ./bin/babel-js --help >/dev/null
    ./bin/babel-js compile samples/01_arithmetic_fold.js --out-dir "$VERIFY_DIR/out" >/dev/null
)

test -f "$VERIFY_DIR/out/01_arithmetic_fold.cpp"
test -f "$VERIFY_DIR/out/01_arithmetic_fold.cs"
rm -rf "$VERIFY_DIR"

echo "✓ Release package SHA-256 checksums and isolated CLI smoke-check verified!"
