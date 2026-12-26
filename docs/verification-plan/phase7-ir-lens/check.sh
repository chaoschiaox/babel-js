#!/usr/bin/env bash
# Re-runs the design-stage checks behind docs/verification-plan/07-hub-ir-zero-sidecar-lens.md.
#
#   usage: bash check.sh [path-to-babel-js-binary]
#
# Needs perl and cmp. Uses `dotnet`, a `babel-js` binary and Lean 4.16.0 when they are present and says what it
# skipped. Lean is taken from $LEAN, from PATH, or from build/tools/lean-4.16.0-*/bin/.
# Everything is written under build/phase7-ir-lens/ (untracked); nothing under docs/ is modified.
set -u

HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="$(cd "$HERE/../../.." && pwd)"
WORK="$REPO/build/phase7-ir-lens"
T="$HERE/tools"
pass=0
fail=0
skipped=""

step_start=0
ok() { pass=$((pass + 1)); }
step_done() { echo "  $((pass - step_start)) checks passed in this step"; step_start=$pass; }
bad() { fail=$((fail + 1)); echo "  FAIL: $*"; }
expect_same() { if cmp -s "$1" "$2"; then ok; else bad "$3"; fi; }

command -v perl >/dev/null 2>&1 || { echo "perl is required"; exit 2; }
command -v cmp >/dev/null 2>&1 || { echo "cmp is required"; exit 2; }

BJ="${1:-${BABEL_JS:-}}"
if [ -z "$BJ" ]; then
    for cand in "$REPO/build/artifacts/babel-js" "$REPO/sources/target/release/babel-js" "$REPO/sources/target/debug/babel-js"; do
        if [ -x "$cand" ]; then BJ="$cand"; break; fi
        if [ -x "$cand.exe" ]; then BJ="$cand.exe"; break; fi
    done
fi
HAVE_DOTNET=no
command -v dotnet >/dev/null 2>&1 && HAVE_DOTNET=yes
LEAN_BIN="${LEAN:-}"
if [ -z "$LEAN_BIN" ]; then
    if command -v lean >/dev/null 2>&1; then
        LEAN_BIN="$(command -v lean)"
    else
        for cand in "$REPO"/build/tools/lean-4.16.0-*/bin/lean "$REPO"/build/tools/lean-4.16.0-*/bin/lean.exe; do
            if [ -x "$cand" ]; then LEAN_BIN="$cand"; break; fi
        done
    fi
fi

rm -rf "$WORK"
mkdir -p "$WORK/text" "$WORK/work/runtime" "$WORK/work/src" "$WORK/out"

# Every (JS source, stored hub form, stored C#-S form) triple that the transcription scripts cover.
triples() {
    for js in "$REPO"/sources/samples/[0-9]*.js; do echo "$js|$HERE/samples"; done
    for js in "$HERE"/stress/*.js; do echo "$js|$HERE/stress"; done
}

echo "== 1. Byte identity through the hub form (JS <=> BJS <=> C#-S) =="
n=0
while IFS='|' read -r js dir; do
    base="$(basename "$js" .js)"
    n=$((n + 1))
    perl "$T/js2ir.pl" "$js" > "$WORK/text/$base.elab.bjs" 2> "$WORK/text/$base.err"
    perl "$T/ir2js.pl" "$dir/$base.bjs" > "$WORK/text/$base.erase.js" 2>> "$WORK/text/$base.err"
    perl "$T/ir2cs.pl" "$dir/$base.bjs" > "$WORK/text/$base.respell.cs" 2>> "$WORK/text/$base.err"
    perl "$T/cs2ir.pl" "$dir/$base.cs" > "$WORK/text/$base.back.bjs" 2>> "$WORK/text/$base.err"
    expect_same "$WORK/text/$base.elab.bjs" "$dir/$base.bjs" "$base: elaborate(JS) differs from the stored hub form"
    expect_same "$WORK/text/$base.erase.js" "$js" "$base: erase(BJS) differs from the JS source bytes"
    expect_same "$WORK/text/$base.respell.cs" "$dir/$base.cs" "$base: respell(BJS) differs from the stored C#-S form"
    expect_same "$WORK/text/$base.back.bjs" "$dir/$base.bjs" "$base: respell(C#-S) differs from the stored hub form"
    [ -s "$WORK/text/$base.err" ] && bad "$base: a transcription script reported an error: $(head -1 "$WORK/text/$base.err")"
done <<EOF
$(triples)
EOF
echo "  $n files, 4 equalities each (together: JS -> BJS -> C#-S -> BJS -> JS and C#-S -> BJS -> JS -> BJS -> C#-S)"
step_done

echo "== 2. Comment erasure leaves the live tokens unchanged =="
# Blank every comment (strings are skipped, line structure is kept), convert, and compare the
# whitespace-free live text with that of the comment-free JS source.
blank='s{("(?:[^"\\]|\\.)*"|\x27(?:[^\x27\\]|\\.)*\x27)|(//[^\r\n]*)|(/\*.*?\*/)}{ defined $1 ? $1 : (defined $2 ? "" : ($3 =~ s/[^\r\n]//gr)) }gse'
while IFS='|' read -r js dir; do
    base="$(basename "$js" .js)"
    perl -0pe "$blank" "$dir/$base.cs" > "$WORK/text/$base.nocomment.cs"
    perl "$T/cs2ir.pl" "$WORK/text/$base.nocomment.cs" > "$WORK/text/$base.nocomment.bjs" 2> /dev/null
    perl "$T/ir2js.pl" "$WORK/text/$base.nocomment.bjs" | tr -d ' \t\r\n' > "$WORK/text/$base.live.fromcs"
    perl -0pe "$blank" "$js" | tr -d ' \t\r\n' > "$WORK/text/$base.live.fromjs"
    expect_same "$WORK/text/$base.live.fromcs" "$WORK/text/$base.live.fromjs" "$base: live tokens changed when the comments were erased"
done <<EOF
$(triples)
EOF
step_done

echo "== 3. Comments are conserved in order in all three forms =="
# The comment sequence is extracted from each text on its own (string literals are skipped) and compared
# byte for byte. A file without any comment would make the check vacuous, so it counts as a failure.
comments_same() { # <label> <reference file> <file>...
    label="$1"; ref="$2"; shift 2
    perl "$T/comments.pl" "$ref" > "$WORK/text/$label.comments.ref"
    if [ ! -s "$WORK/text/$label.comments.ref" ]; then bad "$label: no comment to conserve"; return; fi
    for f in "$@"; do
        perl "$T/comments.pl" "$f" > "$WORK/text/$label.comments.other"
        if ! cmp -s "$WORK/text/$label.comments.ref" "$WORK/text/$label.comments.other"; then
            bad "$label: the comment sequence of $(basename "$f") differs from that of $(basename "$ref")"; return
        fi
    done
    ok
}
while IFS='|' read -r js dir; do
    base="$(basename "$js" .js)"
    comments_same "$base" "$js" "$dir/$base.bjs" "$dir/$base.cs"
done <<EOF
$(triples)
EOF
comments_same object_model "$HERE/probes/object_model.js" "$HERE/probes/object_model.bjs" "$HERE/probes/object_model.cs"
comments_same class_features "$HERE/probes/class_features.js" "$HERE/probes/class_features.bjs" "$HERE/probes/class_features.cs"
comments_same disposal "$HERE/probes/disposal.js" "$HERE/probes/disposal.bjs" "$HERE/probes/disposal.cs"
comments_same type_aliases "$HERE/probes/type_aliases.js" "$HERE/probes/type_aliases.bjs" "$HERE/probes/type_aliases.cs"
comments_same class_extras "$HERE/probes/class_extras.js" "$HERE/probes/class_extras.bjs" "$HERE/probes/class_extras.cs"
comments_same twin "$HERE/probes/twin.js" "$HERE/probes/twin.cs"
step_done

echo "== 4. Line-for-line conservation between JS and C#-S =="
# The scaffold lines in front of the mapped text end with the class line, so its line number is their count.
scaffold_k() { grep -n -m1 '^static partial class Program {' "$1" | cut -d: -f1; }
while IFS='|' read -r js dir; do
    base="$(basename "$js" .js)"
    k="$(scaffold_k "$dir/$base.cs")"
    if perl "$T/linecheck.pl" "$js" "$dir/$base.cs" "$k" > "$WORK/text/$base.lines" 2>&1; then ok; else bad "$base: $(tail -n +2 "$WORK/text/$base.lines" | head -1)"; fi
done <<EOF
$(triples)
EOF
if perl "$T/linecheck.pl" "$HERE/probes/object_model.js" "$HERE/probes/object_model.cs" "$(scaffold_k "$HERE/probes/object_model.cs")" > "$WORK/text/object_model.lines" 2>&1; then ok; else bad "object_model: line conservation"; fi
if perl "$T/linecheck.pl" "$HERE/probes/class_features.js" "$HERE/probes/class_features.cs" "$(scaffold_k "$HERE/probes/class_features.cs")" > "$WORK/text/class_features.lines" 2>&1; then ok; else bad "class_features: line conservation"; fi
if perl "$T/linecheck.pl" "$HERE/probes/disposal.js" "$HERE/probes/disposal.cs" "$(scaffold_k "$HERE/probes/disposal.cs")" > "$WORK/text/disposal.lines" 2>&1; then ok; else bad "disposal: line conservation"; fi
if perl "$T/linecheck.pl" "$HERE/probes/type_aliases.js" "$HERE/probes/type_aliases.cs" "$(scaffold_k "$HERE/probes/type_aliases.cs")" > "$WORK/text/type_aliases.lines" 2>&1; then ok; else bad "type_aliases: line conservation"; fi
if perl "$T/linecheck.pl" "$HERE/probes/class_extras.js" "$HERE/probes/class_extras.cs" "$(scaffold_k "$HERE/probes/class_extras.cs")" > "$WORK/text/class_extras.lines" 2>&1; then ok; else bad "class_extras: line conservation"; fi
if perl "$T/linecheck.pl" "$HERE/probes/twin.js" "$HERE/probes/twin.cs" "$(scaffold_k "$HERE/probes/twin.cs")" > "$WORK/text/twin.lines" 2>&1; then ok; else bad "twin: line conservation"; fi
step_done

# Builds one C#-S file with the prototype runtime; prints nothing, leaves the log in $WORK/out/<name>.build.log.
build_cs() { # <path to .cs> <name>
    cp "$1" "$WORK/work/src/$2.cs"
    (cd "$WORK/work" && dotnet build examples.csproj -c Release --nologo -v q -p:Example="src/$2.cs" -p:ExampleName="$2" -o "../out/$2" > "../out/$2.build.log" 2>&1)
}
run_cs() { # <name>  -> stdout of the program, CR-free
    dotnet "$WORK/out/$1/example_$1.dll" 2> "$WORK/out/$1.stderr" | tr -d '\r'
}

if [ "$HAVE_DOTNET" = yes ]; then
    cp "$HERE/examples.csproj" "$WORK/work/"
    cp "$HERE/runtime/BabelJs.Runtime.cs" "$WORK/work/runtime/"

    echo "== 5. The C#-S forms compile and print what the reference semantics print =="
    while IFS='|' read -r js dir; do
        base="$(basename "$js" .js)"
        echo "$js|$dir/$base.cs|$HERE/expected/$base.out"
    done > "$WORK/run.list" <<EOF
$(triples)
EOF
    echo "$HERE/probes/twin.js|$HERE/probes/twin.cs|$HERE/expected/twin.out" >> "$WORK/run.list"
    echo "-|$HERE/probes/object_model.cs|$HERE/probes/object_model.expected.out" >> "$WORK/run.list"
    echo "-|$HERE/probes/class_features.cs|$HERE/probes/class_features.expected.out" >> "$WORK/run.list"
    echo "-|$HERE/probes/disposal.cs|$HERE/probes/disposal.expected.out" >> "$WORK/run.list"
    echo "$HERE/probes/type_aliases.js|$HERE/probes/type_aliases.cs|$HERE/probes/type_aliases.expected.out" >> "$WORK/run.list"
    echo "-|$HERE/probes/class_extras.cs|$HERE/probes/class_extras.expected.out" >> "$WORK/run.list"
    while IFS='|' read -r js cs expected; do
        name="$(basename "$cs" .cs)"
        if ! build_cs "$cs" "$name"; then bad "$name: C# build failed: $(grep -m1 'error' "$WORK/out/$name.build.log")"; continue; fi
        run_cs "$name" > "$WORK/out/$name.stdout"
        tr -d '\r' < "$expected" > "$WORK/out/$name.expected"
        expect_same "$WORK/out/$name.stdout" "$WORK/out/$name.expected" "$name: C# output differs from $(basename "$expected")"
        if [ -n "$BJ" ] && [ "$js" != "-" ]; then
            "$BJ" run "$js" 2> /dev/null | tr -d '\r' > "$WORK/out/$name.reference"
            expect_same "$WORK/out/$name.reference" "$WORK/out/$name.expected" "$name: stored expected output differs from \`babel-js run\`"
        fi
    done < "$WORK/run.list"
    step_done

    echo "== 6. Hazard probes: what the C# compiler refuses or silently changes =="
    while IFS="$(printf '\t')" read -r name kind value; do
        value="$(printf '%s' "$value" | tr -d '\r')"
        if build_cs "$HERE/probes/hazards/$name.cs" "$name"; then built=yes; else built=no; fi
        if [ "$kind" = error ]; then
            if [ "$built" = no ] && grep -q -E "error ($value)" "$WORK/out/$name.build.log"; then ok; else bad "$name: expected compiler error $value"; fi
        else
            if [ "$built" = yes ] && [ "$(run_cs "$name" | tr '\n' '|' | sed 's/|$//')" = "$value" ]; then ok; else bad "$name: expected output $value"; fi
        fi
    done < "$HERE/probes/hazards/expected.tsv"
    step_done
else
    skipped="$skipped dotnet(steps 5-6: compile, run, hazard probes)"
fi
[ -n "$BJ" ] || skipped="$skipped babel-js(reference interpreter cross-check in step 5)"

if [ -n "$LEAN_BIN" ]; then
    echo "== 7. Lean model of leg E (JS <=> BJS): proofs, axioms, and the model run on the stored files =="
    mkdir -p "$WORK/lean"
    CANON="$HERE/lean/JsBjsLens.lean"
    model_block() { tr -d '\r' < "$1" | sed -n '/^-- BEGIN MODEL$/,/^-- END MODEL$/p'; }
    for module in "$CANON"; do
        name="$(basename "$module" .lean)"
        if [ ! -f "$module" ]; then bad "$name: module is missing"; continue; fi
        # (a) the kernel accepts every declaration
        if "$LEAN_BIN" "$module" > "$WORK/lean/$name.log" 2>&1 && ! grep -q -E '(^|: )error' "$WORK/lean/$name.log"; then ok; else bad "$name: Lean reports an error (see build/phase7-ir-lens/lean/$name.log)"; fi
        # (b) at least one axiom report, and none names an axiom other than propext and Quot.sound
        if grep -q -E "depends on axioms|does not depend on any axioms" "$WORK/lean/$name.log" \
           && ! grep -E "depends on axioms" "$WORK/lean/$name.log" | grep -v -q -E "depends on axioms: \[(propext|Quot\.sound)(, (propext|Quot\.sound))*\]$"; then ok; else bad "$name: an axiom other than propext and Quot.sound, or no axiom report"; fi
        # (c) no proof hole and none of the constructs that would put code or assumptions outside the kernel's view
        #     (the hole word anywhere, as the repository gate greps it; the other words only where they are Lean syntax)
        if ! grep -n -E '(^|[^A-Za-z0-9_])sorry([^A-Za-z0-9_]|$)|native_decide|^[[:space:]]*((private|protected|noncomputable)[[:space:]]+)*(unsafe|partial|opaque|axiom)[[:space:]]|@\[[^]]*(implemented_by|extern|csimp)' "$module" > "$WORK/lean/$name.forbidden" \
           && ! grep -q "sorry" "$WORK/lean/$name.log"; then ok; else bad "$name: a proof hole or a forbidden construct (see build/phase7-ir-lens/lean/$name.forbidden and $name.log)"; fi
        # (d) the duel modules speak about the canonical model: their copy of the model block is byte-identical
        if [ "$module" != "$CANON" ]; then
            model_block "$CANON" > "$WORK/lean/model.canon"; model_block "$module" > "$WORK/lean/model.$name"
            if [ -s "$WORK/lean/model.canon" ] && cmp -s "$WORK/lean/model.canon" "$WORK/lean/model.$name"; then ok; else bad "$name: its copy of the model block differs from lean/JsBjsLens.lean"; fi
        fi
    done
    # (e) the model's type-blind `erase` turns every stored hub text into its stored JavaScript text
    pairs=""; npairs=0
    while IFS='|' read -r js dir; do
        pairs="$pairs $js $dir/$(basename "$js" .js).bjs"; npairs=$((npairs + 1))
    done <<EOF
$(triples)
EOF
    for probe in object_model class_features disposal type_aliases class_extras; do
        pairs="$pairs $HERE/probes/$probe.js $HERE/probes/$probe.bjs"; npairs=$((npairs + 1))
    done
    # shellcheck disable=SC2086
    "$LEAN_BIN" --run "$CANON" $pairs > "$WORK/lean/pairs.log" 2>&1
    okpairs="$(grep -c '^ok ' "$WORK/lean/pairs.log")"
    i=0; while [ "$i" -lt "$okpairs" ]; do ok; i=$((i + 1)); done
    [ "$okpairs" -eq "$npairs" ] || { grep -v '^ok ' "$WORK/lean/pairs.log" | sed 's/^/  /'; bad "the Lean model reproduces $okpairs of $npairs stored pairs"; }
    step_done
else
    skipped="$skipped lean(step 7: proofs of the leg E model and its run on the stored files)"
fi

echo
echo "tools: perl=yes dotnet=$HAVE_DOTNET babel-js=${BJ:-absent} lean=${LEAN_BIN:-absent}"
[ -n "$skipped" ] && echo "skipped:$skipped"
echo "checks passed: $pass, failed: $fail"
[ "$fail" -eq 0 ]
