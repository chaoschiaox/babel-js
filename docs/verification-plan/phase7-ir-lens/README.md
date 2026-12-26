# Phase 7 checked examples: `JS <=> BJS <=> C#-S`

Design-stage evidence for [`../07-hub-ir-zero-sidecar-lens.md`](../07-hub-ir-zero-sidecar-lens.md). Nothing here is the lens: there is no tokenizer, no hub parser and no verifier in this folder, and nothing under `sources/` reads it. The folder holds texts in the three forms, a prototype of the C# runtime prelude, and a script that re-checks what the design document says was executed.

## Run it

```bash
bash docs/verification-plan/phase7-ir-lens/check.sh            # looks for a babel-js binary under build/artifacts and sources/target
bash docs/verification-plan/phase7-ir-lens/check.sh path/to/babel-js
```

- **Required:** `bash`, `perl`, `cmp`.
- **Used when present:** `dotnet` (steps 5 and 6), a `babel-js` binary (the cross-check in step 5) and Lean 4.16.0 (step 7; taken from `$LEAN`, from `PATH`, or from `build/tools/lean-4.16.0-*/bin/`). The script prints which tools it found and names every step it skipped.
- **Writes** only under `build/phase7-ir-lens/`, which it deletes and recreates on each run.
- **Exit status** is non-zero when a check fails. The last line reports `checks passed: N, failed: M`; a complete run on a host with `dotnet`, `babel-js` and Lean reports 197 passed, and 178 without Lean.

`examples.csproj` targets `net9.0` with `LangVersion` 13.0 and `<RollForward>LatestMajor</RollForward>`, so a host that has a newer .NET runtime than 9 can still run the programs.

## What is checked

| Step | Check | Count |
|---|---|---|
| 1 | Byte identity through the hub form for 11 files: `js2ir(js)` = stored `.bjs`, `ir2js(bjs)` = the JavaScript source, `ir2cs(bjs)` = stored `.cs`, `cs2ir(cs)` = stored `.bjs` | 44 |
| 2 | Blanking every comment in the C# leaves the live tokens of the reconstructed JavaScript unchanged | 11 |
| 3 | The comment sequence, extracted from each form on its own, is byte-identical in the JavaScript, the hub form and the C# (17 files; a file without a comment fails) | 17 |
| 4 | Line-for-line conservation between the JavaScript and the C# (line count, terminators, indentation, blank lines, `//` comment text, trailing whitespace, scaffold close) for 17 files | 17 |
| 5 | 17 C# programs compile and print the expected output; 13 expected outputs are re-derived from `babel-js run` | 30 |
| 6 | 59 hazard probes: the C# compiler refuses 35 with a named error and builds 24 whose output is predicted | 59 |
| 7 | the Lean model of leg E (`lean/JsBjsLens.lean`): the kernel accepts every declaration; no axiom but `propext` and `Quot.sound`; no proof hole and no construct outside the kernel's view; its `erase` turns each of the 16 stored `.bjs` files into its `.js` file byte for byte | 19 |

## Layout

| Path | Content |
|---|---|
| `check.sh` | the runner |
| `examples.csproj` | builds one C# file together with the runtime prelude |
| `runtime/BabelJs.Runtime.cs` | prototype prelude: `JsArr<T>`, `JsRec`, `JsAlias<T>`, `JsBits`, `JsOptU<T>` / `JsOptN<T>` / `JsOpt<T>`, `JsVal`, `JsObj`, `Js`, `JsGlobals`, and the `Main` half of `partial class Program` in the namespace `BabelJsProgram` |
| `tools/js2ir.pl`, `ir2js.pl`, `ir2cs.pl`, `cs2ir.pl` | transcriptions of the rule tables as regular expressions, one per direction of each leg |
| `tools/comments.pl` | prints the comment sequence of a text, for step 3 |
| `tools/linecheck.pl` | the line-conservation check of step 4 |
| `lean/JsBjsLens.lean` | Lean 4 model of leg E (`JS <=> BJS`): lexer, type-blind reader, `erase`, the two gated directions, and their theorems. `lean --run lean/JsBjsLens.lean a.js a.bjs …` erases each hub file and compares it with the JavaScript file |
| `samples/NN_*.bjs`, `samples/NN_*.cs` | hub and C# forms of `sources/samples/NN_*.js` |
| `stress/*.js`, `.bjs`, `.cs` | three layout stress files: LF with tabs, block comments in free slots and no final newline; BOM with CRLF and aligned record fields; LF with irregular spacing around bit operators |
| `expected/*.out` | reference output recorded from `babel-js run` |
| `probes/twin.js`, `twin.cs` | forms outside the samples that today's frontend accepts (carried literals, the per-iteration loop pattern, `Js.Fn`, `Js.Const`, `Js.Eval`, `var`, `~`, `!`, `\|\|`, `>=`, `!==`), written by hand in both forms |
| `probes/object_model.js`, `.bjs`, `.cs`, `.expected.out` | the object model of the design document (records, classes with inheritance, three kinds of optional, the dynamic tier, identifier escapes), written by hand in all three forms |
| `probes/class_features.js`, `.bjs`, `.cs`, `.expected.out` | the class features added by owner decision Q18 (interfaces, static members, accessors, a static method used as a value), written by hand in all three forms |
| `probes/disposal.js`, `.bjs`, `.cs`, `.expected.out` | `Disposable` classes and `using` declarations (owner decisions Q23 and Q29): every kind of scope exit, a derived disposer, a resource of optional type, written by hand in all three forms |
| `probes/class_extras.js`, `.bjs`, `.cs`, `.expected.out` | `readonly` fields, private `#` names and abstract classes (owner decision Q26), written by hand in all three forms |
| `probes/type_aliases.js`, `.bjs`, `.cs`, `.expected.out` | `type` aliases and function types inside function types (owner decisions Q27 and Q28), written by hand in all three forms; today's frontend accepts the JavaScript, so its output is also re-derived from `babel-js run` |
| `probes/hazards/H*.cs`, `expected.tsv` | one C# program per hazard, with the compiler error or the output it must produce |

## The scaffold of a C# file

Every stored `.cs` file starts with the same lines in the same order, and step 4 reads the number of scaffold lines from the file itself:

```text
using Meters = double;                               one line per `type` alias (only `probes/type_aliases.cs` has any)
namespace BabelJsProgram;                            always
using JsFn_x = System.Func<double, double>;          one line per function type with a parameter
static partial class Program {                       always; the mapped text follows, and a closing brace ends the file
```

Record, class and interface declarations start with `public`, because an alias line cannot name a private nested type (`H47`).

## Limits

- The four conversion scripts cover the forms that the eleven files of step 1 use and nothing else. They do not know types. They rely on two properties of those files: every literal initializes an annotated binding, and no user member is named `length` or `push`. They do not implement the identifier map, carried literals, or the alias-name escapes.
- `probes/object_model.js`, `probes/class_features.js`, `probes/disposal.js`, `probes/class_extras.js` and their `.bjs` forms cannot be run by anything in this repository: the frontend has no classes, optionals, dynamic objects or `using`. Only the C# forms are executed, each against an output that was predicted by hand from ECMAScript semantics before the C# was built.
- `probes/type_aliases.js` is the exception: today's frontend accepts it, and step 5 compares `babel-js run` with the same expected output as the C#.
- The `.bjs` forms of the five hand-written examples are read by one tool, the Lean model of step 7, and only for leg E: it reproduces each `.js` file from its `.bjs` file. Nothing reads them for the C# leg.
- `probes/twin.*` and the five hand-written examples are not converted by the scripts; steps 1 and 2 do not cover them. For these files nothing checks that the C# is the image of the JavaScript beyond comments, lines and output: a `readonly` deleted from `class_extras.cs` would pass.
- The runtime prelude is a prototype written to make the examples run. It has not been reviewed against `ir::fmt_js_num` or the emitters' runtime beyond the outputs compared here.

## Line endings

The files in `samples/` were generated from `sources/samples/*.js` as checked out, so they carry the same line terminators as those files and follow the same Git conversion settings. The files in `stress/` are byte-exact fixtures: `stress/.gitattributes` turns conversion off for them, because a BOM, CRLF and a missing final newline are what they test.

## Adding an example

1. Put the JavaScript in `sources/samples/` (it must pass the whole existing pipeline) or in `stress/`.
2. Generate the other forms: `perl tools/js2ir.pl X.js > X.bjs`, then `perl tools/ir2cs.pl X.bjs > X.cs`.
3. Record the reference output: `babel-js run X.js > expected/X.out`.
4. Run `check.sh`. If a script fails on a form the rule table of the design document covers, the script lacks that rule; extend the script and the document's status column together.
