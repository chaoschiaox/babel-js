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
    for s in samples/*.js; do
        stem="$(basename "$s" .js)"
        ./bin/babel-js compile "$s" --out-dir "$VERIFY_DIR/out" --roundtrip >/dev/null
        ./bin/babel-js reverse "$VERIFY_DIR/out/${stem}.cpp" --out "$VERIFY_DIR/out/${stem}_from_cpp.js" >/dev/null
        ./bin/babel-js reverse "$VERIFY_DIR/out/${stem}.cs" --out "$VERIFY_DIR/out/${stem}_from_cs.js" >/dev/null
        cmp -s "$s" "$VERIFY_DIR/out/${stem}_from_cpp.js"
        cmp -s "$s" "$VERIFY_DIR/out/${stem}_from_cs.js"
        ./bin/babel-js compile "$s" --out-dir "$VERIFY_DIR/out_bare" >/dev/null
        ./bin/babel-js cpp-to-js "$VERIFY_DIR/out_bare/${stem}.cpp" --out "$VERIFY_DIR/out_bare/${stem}.cpp.js" >/dev/null
        ./bin/babel-js reverse "$VERIFY_DIR/out_bare/${stem}.cpp.js" --out "$VERIFY_DIR/out_bare/${stem}_rec.cpp" >/dev/null
        cmp -s "$VERIFY_DIR/out_bare/${stem}.cpp" "$VERIFY_DIR/out_bare/${stem}_rec.cpp"
        ./bin/babel-js cs-to-js "$VERIFY_DIR/out_bare/${stem}.cs" --out "$VERIFY_DIR/out_bare/${stem}.cs.js" >/dev/null
        ./bin/babel-js reverse "$VERIFY_DIR/out_bare/${stem}.cs.js" --out "$VERIFY_DIR/out_bare/${stem}_rec.cs" >/dev/null
        cmp -s "$VERIFY_DIR/out_bare/${stem}.cs" "$VERIFY_DIR/out_bare/${stem}_rec.cs"
    done
    ./bin/babel-js paste-back "$VERIFY_DIR/out_bare/03_closures_counter.cpp" --out "$VERIFY_DIR/out_pb_cpp.js" >/dev/null
    ./bin/babel-js paste-back "$VERIFY_DIR/out_bare/03_closures_counter.cs" --out "$VERIFY_DIR/out_pb_cs.js" >/dev/null
    cmp -s "$VERIFY_DIR/out_pb_cpp.js" "$VERIFY_DIR/out_pb_cs.js"
)

test -f "$VERIFY_DIR/out/01_arithmetic_fold.cpp"
test -f "$VERIFY_DIR/out/01_arithmetic_fold.cs"
rm -rf "$VERIFY_DIR"

echo "✓ Release package SHA-256 checksums and isolated CLI smoke-check verified!"
