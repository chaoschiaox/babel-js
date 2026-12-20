# Rattle Compiler: Technical Deep Dive

*Investigation Date: 2026-12-20. Audited line-by-line against `/Users/matthew/Documents/GitHub/rattle` source files (`.rt`, `.antt`, `.rs`, `.lean`, `.sh`) and `/Users/matthew/Documents/GitHub/babel/docs/research/concepts/rattle-verification-methodology-and-babel.md`.*

---

## Part 1: Compilation Pipeline & Frontend vs. Backend Trust

### 1.1 Exact Compiler Crate Pipeline (`rattle/compiler/`)

`rattle/compiler/` contains `4,743` unique first-party `.rt` files (`1,016,602` LOC; `4,850` logical files / `1,047,938` LOC including 106 `third_party` symlinks) plus `3,362` `specs/**/*.antt` (`289,889` LOC), `6,314` `proofs/**/*.antt` (`591,995` LOC), and `4,344` `lemmas/**/*.antt` (`1,110,987` LOC):

1. **`syntax/` & `syntax/expand/`:** Lexer, non-backtracking parser (**proved** against `specs/Grammar.antt` in AnTT), packed syntax buffer with typed views, `macro_rules!`, and built-in derives.
2. **`resolve/`, `types/`, `traits/`, `typeck/`:** Module/name resolution, unification (`specs/Unify.antt`), named trait impls (`impl Trait for T as Name`), GAT lowering, linear-by-default types vs. `Drop`/`Copy`, `&pin mut`, and expression/pattern type checking.
3. **`elaborate/` -> `body/`:** Compiles pattern decision trees, explicit drops and drop flags, closure capture structs, and `async`/coroutine state machines into a structured **Typed Body** (`compiler/body`).
4. **`borrowck/` (UNTRUSTED):** Polonius-inspired path-sensitive move, loan, mutability, and lifetime solver. Uses a flow-insensitive fast path and falls back to path-sensitive graph search only for failing loans.
5. **`proving/` (UNTRUSTED except `prover` driver & `KnownLogic` hashes):** `derivation` deterministically maps `borrowck` loan/move trees (with zero search) into typing derivations; `proof-terms` emits compact `RattleChecker` ownership certificates plus residual mathematical obligations (`NAME-needs`, `NAME-given`); `quote` quotes MIR into AnTT; `prover` drives AnTT (`antt-facade`, `63` `.rs` files / `14,160` LOC) through **Contracts -> Theorem -> Typing -> Verdict**.
6. **`known/` & `lower/`:** Lowers Typed Bodies to **MIR** (`compiler/mir`, `20` `.rt` files packing MIR into flat byte buffers proved against `compiler/body/specs/Lowering.antt`).
7. **`backend/` (VERIFIED):** 6 MIR-to-MIR pass suites (`passes/`) -> 3 ABI-compatible x86-64 code generators (`codegen/{baseline,quick,optimizing}`) + dynamic witness-table runtime (`abi/tables`) + XED-matched encoder (`x86/`) + ELF64 static/PIE linker & Linux 6.18 runtime (`object/`, `link/`, `runtime/`).

**Trust boundary nuance:** Although `compiler/syntax`'s parser has a grammar proof (`specs/Grammar.antt`) and frontend crates prove memory-safety/no-panic contracts (modulo `AnttMayPanic` across the Rust `antt-facade` FFI), surface Rattle has **no formal semantics**. Lowering `.rt` source and reading surface contracts into MIR (`syntax`..`lower`) is therefore **trusted** for functional meaning; all functional and memory-safety proofs begin at **MIR**.

---

## Part 2: MIR Design & Choice-Tree Semantics (`rattle/logic/semantics/`)

### 2.1 Exact Size of MIR Semantics

Contrary to simplified summaries, `rattle/logic/semantics/` is **not** a 400-line file: it spans **7 AnTT libraries totaling `145` `.antt` files (`19,889` LOC)**, comprising **`5,778` LOC of trusted definitions** (`src/`), **`7,860` LOC of internal proofs** (`src/Proofs/`), and **`6,251` LOC of semantic tests** (`tests/`):

| Library (`rattle/logic/semantics/...`) | Trusted `src/` (Files / LOC) | `src/Proofs/` (Files / LOC) | `tests/` (Files / LOC) | Total (Files / LOC) |
|---|---:|---:|---:|---:|
| `integers` | 3 / 116 | 2 / 172 | 0 / 0 | 5 / 288 |
| `ieee` | 7 / 403 | 0 / 0 | 3 / 129 | 10 / 532 |
| `language` | 17 / 2,201 | 28 / 6,118 | 8 / 883 | 53 / 9,202 |
| `trees` | 5 / 145 | 1 / 214 | 2 / 28 | 8 / 387 |
| `denotation` | 14 / 1,687 | 0 / 0 | 7 / 478 | 21 / 2,165 |
| `memory` | 5 / 305 | 1 / 320 | 2 / 96 | 8 / 721 |
| `machine` | 8 / 921 | 4 / 1,036 | 28 / 4,637 | 40 / 6,594 |
| **Total** | **59 / 5,778** | **36 / 7,860** | **50 / 6,251** | **145 / 19,889** |

### 2.2 Structured MIR (No Basic Blocks, No Terminators)

In `rattle/logic/semantics/language/src/Syntax.antt`, Rattle MIR is **structured** (WebAssembly-style, with **no basic blocks and no terminators**):

- **14 `Ty` constructors (`Syntax.antt:45–54`):** `unit`, `bool`, `usize`, `isize`, `raw_pointer`, `non_null`, `int IntTy` (`u8..u128`, `i8..i128`), `float Format` (`Binary32`/`Binary64`), `maybe_nan Format` (canonical bitless NaN during register math; concrete NaN payload bits are chosen nondeterministically only when encoding to memory bytes), `array Ty length`, `simd lane count`, `named TypeId`, `maybe_uninit Ty`, and `generic TermIndex` (generics are **not** monomorphized in MIR semantics; layout/trait witnesses are passed via `GenericArg`).
- **17 `Statement` constructors (`Syntax.antt:267–294`, composed via `Body = skip | first ⨾ rest`):**
  `assign`, `store`, `vector`, `bulk` (`copy_bytes`, `copy_nonoverlapping`, `fill_bytes`, `compare_bytes`), `call`, `read_constant`, `with_storage` (allocates an addressable stack block with monotonic, never-reused `BlockId` — pure `Local`s have **no address**), `with_witness`, `cond`, `switch`, `block`, `loop`, `exit (depth : ℕ)`, `return`, `label`, `abort AbortKind` (`user_abort`, `stack_overflow`, `heap_overflow`, `type_overflow`, `table_overflow`), and `unreachable`.

### 2.3 Choice-Tree Denotation (`trees/src/{Node,Tree}.antt`)

Each MIR function denotes a coinductive **Choice Tree** `Tree (Op ⊕ Call) Value` built as an M-type (`std.M.M`, since AnTT lacks primitive coinductive types) over `Node E A Child`:
- `ret : A → Node E A Child` (normal value),
- `fault : Node E A Child` (undefined behavior — absorbs all subsequent continuations),
- `choose : (arity : Arity) → (Choice arity → Child) → Node E A Child` (`fin n` or countable `ω` nondeterminism for allocator addresses, thread schedules, and NaN payloads),
- `op : (o : E.Operation) → (E.Answer o → Child) → Node E A Child` (uninterpreted `Op` memory/atomic/syscall events and modular `Call` invocations).

`Machine.antt` interleaves a `List Thread` over a release/acquire + global `SeqCst` weak-memory `World` (no `Relaxed` atomics; conflicting unordered plain accesses fault immediately; system calls execute as two-step `requested`/`replied` transitions).

---

## Part 3: Step-Index-Free Separation Logic & Ghost Names (`rattle/logic/`)

`rattle/logic/` (`1,984` first-party `.antt` files / `386,012` LOC; `2,021` logical files / `394,248` LOC) combines `antt/port/seplogic` (`iris-lean` port), **RustBelt Meets Relaxed Memory** (Dang et al., POPL 2020), **RefinedRust** (Gäher et al., PLDI 2024 / OOPSLA 2026), and **Nola** (Matsushita & Tsukada, PLDI 2025):

1. **No Later Modality (`▷`) / No Step Indexing (`logic/ownership/src/Formula.antt`):** Invariants and borrows store a first-order `Formula` data type (containing no `Triple`) indexed into an append-only `Registry`, where loans only depend on strictly older `(age, index)` entries. Shared references `&'κ T` use **delayed sharing** so creating shared borrows needs no per-type law proofs.
2. **No Prophecies — Two-Half Acyclic Ghost Names (`logic/ownership/src/Observations/Tracking.antt`):** As stated verbatim in `rattle/logic/README.md:37` (*"There are no prophecies"*), Rattle avoids RustHornBelt prophecy variables (which risk vacuity if a prophecy contradicts control flow). Instead, `&'κ mut T` allocates a fresh ghost name `γ : ℕ` split into two `half` shares (`mut γ now` inside the reference, `tracks γ x` in the borrow). Reborrows form a strictly triangular acyclic equation system (`δᵢ > γ`) whose solution `π` always exists (`observed_possible`), exposing `x.old` and `x.new` as pure mathematical values in AnTT contracts.
3. **Computational Ownership Checker (`logic/checker/`):** `check_body` verifies the ownership certificate emitted by `compiler/proving/proof-terms` **by kernel computation** (`checker_is_sound`), leaving only pure mathematical `NAME-needs` goals (overflow, bounds, preconditions, `ensures`, loop invariants/measures) for `default_tactic` (`grind_qf` then `grind` over user `ruleset`s; note that no percentage of automatic discharge is claimed anywhere in Rattle's repo) or user lemmas in `proofs/*.antt`. Raw-pointer `unsafe` code drops down to monadic separation-logic scripts (`docs/BY_HAND.md`).
4. **Deadlock & Termination Discipline (`logic/triples/src/{Measure,Obligations,Milestones}.antt`):** Acquiring futexes requires strictly decreasing `(level, place)` lock order (`PrecedesAll`), and holding any lock obligation statically forbids unmeasured loops or hanging syscalls even in `#[partial]` functions.

---

## Part 4: Backend Passes, 3 Code Generators, and Refinement (`rattle/compiler/backend/`)

### 4.1 Six Verified MIR-to-MIR Pass Suites (`backend/passes/`)

1. **`prune` (`prune`, `hollow`, `vacate`):** Whole-program reachability pruning from `main`, emptying unused trait methods, and coalescing unreferenced statics via address-permutation proofs.
2. **`statics` (`AreFolded`):** Constant-folds scalar, short-array, and enum-tag reads from immutable statics before and after O3 optimization.
3. **`atomics` (`ArePlainCrates`):** Rewrites `swap`/`fetch`/`compare_exchange` to plain loads/stores in single-threaded whole programs (`is_alone`).
4. **`quick-specialize` (`AreBuiltFast`):** Single-walk fuel-bounded generic specialization, small-callee inlining, constant/match-return folding, and dead-assignment sweep for `dev` builds.
5. **`optimize` (`AreDerived` -> `optimizing_composes` + `optimizing_needs_no_more`):** Wave-parallel interprocedural O3 MIR optimizer running **9 sub-passes**: `specialize`, `resolve`, `separate`, `inline`, `propagate`, `sweep` (DCE), `pick`, `promote` (stack-to-local SROA keeping empty `with_storage` so stack-overflow behavior matches), `split`, and `control` (plus `devirtualize`). `NeedsNoMore` proves optimization never introduces platform syscalls absent from source (preserving `seccomp` filters).
6. **`recursion` (`AreRecurred`):** Tail-call-to-loop conversion including associative wrapping `+`, `*`, and `^` accumulators.

### 4.2 Three ABI-Compatible x86-64 Code Generators (`backend/codegen/`)

All three codegens share one calling convention (`Way 0` direct + `Way 1` descriptor, `r10` witness, `r11` return area, `r14` TLS, `r15` stack limit) and `IsCompiled`, enabling seamless per-function fallback (`O3 -> O3 no-vector -> O3 plain -> Baseline` in `backend/fallback/`):

1. **`codegen/baseline`:** 1-pass MIR-to-x86-64 compiler keeping all locals in the stack frame and compiling one shared polymorphic implementation per generic function via runtime witness-table `Recipe`s (`abi/tables/`, cached in a lock-free 256 MiB BSS table). Also emits thunks/statics for all tiers.
2. **`codegen/quick` (default `dev` tier):** Compiles closed functions through **7 proved stages**: `Read` -> `Promote` -> `Recall` & `Decide` -> `Thread` -> `Sweep` -> `Allocate` (forward linear scan) -> `Emit`.
3. **`codegen/optimizing` (`-O3` tier):** Lowers MIR through two SSA/CFG IRs (`ir/mid` and `ir/low`) across **12 pass crates**: `homes` (validated stack-slot sharing), 7-stage `simplify` (jump threading, loop peeling/rotation/versioning/unswitching/fusion, LICM, GVN + range analysis, PDE sinking, SLP superword packing, each gated by verified `check_rename`/`check_reshape` checkers with rollback on refusal), `loops` (idle-loop deletion), `vector` (alias- & overflow-guarded SIMD loop vectorizer), `columns` (switch lookup tables), `expand`, Cranelift-style reverse instruction selection (`select_base`, `x86/select`, `x86/double`), **untrusted** 12-round graph/region-splitting register allocator (`alloc`), tail merging (`tails`, `share`), **Rideau–Leroy (CC 2010) verified dataflow equation register-allocation validator (`check_alloc`)**, and Pettis–Hansen block layout + verified x86-64 emission (`order`, `emit`).

### 4.3 Behavioral Refinement (`backend/refinement/`)

- **`Behavior.antt` 6-state process lattice:** `Running | Deadlocked | Panicked | Overflowed | Exited(u8) | Crashed`.
- **Cho et al. (PLDI 2022) sequential-to-weak-memory decomposition:** Each codegen proves single-thread `Implements` (`refinement/function`, reordering local accesses freely in `touched` between sync points); `refinement/threads` (`ThreadsAreCorrect`) lifts single-thread simulation **once** for all three backends to x86-TSO FIFO store buffers via `Foresight` flush-order tags.

---

## Part 5: 6-Stage Bootstrap (`Stage 0`–`Stage 5`) & Standalone `recheck`

`rattle/bootstrap.sh` (`4–6 hours` cold on 12 cores / 32 GiB RAM; ~45 minutes incremental from an existing binary) runs **Stage 0 plus 5 Rattle compiler stages**:

1. **Stage 0 (`Cargo`):** Builds `antt` (`x86_64-unknown-linux-musl`), generates computed hash crates, and verifies `x86-model` SHA-256 mounts (`logic/linux/table/model.lock`).
2. **Stage 1 (`AnTT` via `reference/stage0/stage0.sh`, ~2 hours):** Checks `bootstrap/proof/src/Theorem.antt`, runs the unverified pure-AnTT reference frontend (`rattle/reference/`, `155` `.antt` files / `17,865` LOC) across `antt nf` processes, and compiles `build/stage1/bootstrap` using the **verified AnTT bootstrap mini-backend** (`rattle/bootstrap/backend/` + `proof/`, `211` `.antt` files / `45,779` LOC lowering MIR through `Words.Command`).
3. **Stage 2 (`Stage 1`):** Compiles `compiler/cli/rattle` with `--baseline` and links the static musl Rust `antt` + `antt-facade` foreign image into `build/stage2/rattle`.
4. **Stage 3 (`Stage 2`):** Builds a `dev`-optimized `build/stage3/rattle`.
5. **Stage 4 (`Stage 3`):** Builds an `-O3 --profile` PGO `build/stage4/rattle`.
6. **Stage 5 (`Stage 4`):** Rebuilds `-O3 --profile` into `build/stage5/rattle`, checks byte-for-byte equality (`diff --recursive --brief build/stage4 build/stage5`), and copies to `build/rattle` (`"no theorem covers it"`).
- **Eliminating trust in `build/rattle` (`bootstrap/recheck/recheck.sh`):** Slices fresh MIR into `cut.mir`, re-verifies `compiler/cli/verified` using standalone `antt-core --kernel both` (`axioms: none`), and assembles the verified compiler ELF binary via the proved AnTT bootstrap backend.

---

## Part 6: Verified Compiler Infrastructure Gems

1. **Prefix-Noninterference Binary Codec (`compiler/encoding/`):** Proves `Encoder` and `Decoder` (`#![total]`) against a single functional parser `Format A` (`Writes-bind` composes sequential writes associatively with zero framing overhead).
2. **Verified Salsa Red-Green Query Engine (`compiler/engine/`):** Lock-free wave-parallel incremental build engine suspending via linear `Err(Pending<Key>)` and proving `MatchesCleanBuild` (`green_is_computed`).
3. **Weak-Hash Collision Origin Table (`compiler/cli/rattle/src/ids.rt`):** Logs every `(ItemId, (parent, name))` pair in a `BTreeMap`, reserves the root ID, bounds parent-cycle walks, and refuses symbol hash collisions (tested under 6-bit truncated hashes in `driver/tests/collisions/`).

---

## Sources

- `/Users/matthew/Documents/GitHub/rattle/rattle/logic/semantics/**` (`Syntax.antt`, `Node.antt`, `Tree.antt`, `Denotation.antt`, `Machine.antt`)
- `/Users/matthew/Documents/GitHub/rattle/rattle/logic/ownership/src/{Formula.antt,Observations/Tracking.antt}`, `logic/checker/**`
- `/Users/matthew/Documents/GitHub/rattle/rattle/compiler/{borrowck,proving,backend,encoding,engine,cli}/**`
- `/Users/matthew/Documents/GitHub/rattle/rattle/{bootstrap.sh,bootstrap/**,reference/**}`
- `/Users/matthew/Documents/GitHub/babel/docs/research/concepts/rattle-verification-methodology-and-babel.md`
