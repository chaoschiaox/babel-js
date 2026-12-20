# Rattle Compiler: Deep Investigation of Formal Verification

*Research snapshot: 2026-12-20. Verified directly against `/Users/matthew/Documents/GitHub/rattle` (commit `3237c1496`) and cross-referenced with the sibling `/Users/matthew/Documents/GitHub/babel` verification study (`docs/research/concepts/rattle-verification-methodology-and-babel.md`). Statements proved by machine-checked theorems in AnTT or Lean 4 are labelled **verified**; statements validated by testing/fuzzing or per-run checkers are labelled **validated** or **tested**.*

---

## Executive Summary

**Rattle** is Anthropic PBC's research-preview, dependently typed, Rust-like systems programming language (Apache-2.0, Copyright 2026; explicitly marked not maintained, not accepting contributions, and not security-audited). Together with **AnTT** (a custom Cartesian cubical type theory proof assistant written in Rust) and **`x86-model`** (a dual Lean 4 `v4.33.1` and AnTT formal model of x86-64 hardware and Linux 6.18 user-space processes), Rattle achieves end-to-end machine-checked verification from its structured Mid-level Intermediate Representation (**MIR**) down to **x86-64 Linux ELF executable bytes**.

### Ground-Truth Repository Scale (`~/Documents/GitHub/rattle`)

| Top-Level Directory | Disk Usage (`du -sh`) | First-Party Source Files & LOC (Excl. `third_party/`) | `third_party/` Physical Files & LOC | Total Unique Physical Files & LOC |
|---|---:|---|---:|---|
| **`antt/`** | **500M** | `1,590` `.rs` (`1,219,587` raw LOC; `501,743` code lines per `counts.py`) + `7,641` `.antt` (`267,325` LOC) + `20` `.lean` (`5,168` LOC) | `11,747` `.antt` (`5,995,148` LOC, incl. `11,156` Mathlib files / `5,900,581` LOC) + `14` `.rs` (`10,831` LOC) + `27` `.lean` (`4,713` LOC) | `19,388` `.antt` (`6,262,473` LOC), `1,604` `.rs` (`1,230,418` LOC) |
| **`rattle/`** | **282M** | `7,234` `.rt` (`1,213,100` LOC) + `20,365` `.antt` (`3,123,140` LOC) + `427` `.rs` (`34,191` LOC) | `409` `.rt` (`93,471` LOC) + `201` `.antt` (`39,897` LOC) + `6` `.rs` (`1,044` LOC) | `7,643` `.rt` (`1,306,571` LOC), `20,566` `.antt` (`3,163,037` LOC) |
| **`x86-model/`** | **13M** | `551` `.lean` (`82,712` LOC) + `525` `.antt` (`127,511` LOC) + `6` `.c` (`1,980` LOC) + `3` `.h` (`87` LOC) | `44` `.lean` (`7,482` LOC) + `54` `.antt` (`9,761` LOC) | `595` `.lean` (`90,194` LOC), `579` `.antt` (`137,272` LOC), `6` `.c` (`1,980` LOC) |
| **`skills/`** | **64K** | Agent skills for `rattle` and `antt` (`SKILL.md` + references) | — | — |
| **Total (excl. `158M` `.git`)** | **795.71 MiB** | **`7,234` `.rt`, `28,531` `.antt`, `2,017` `.rs`, `572` `.lean`, `35` `.c`** | **`409` `.rt`, `12,002` `.antt`, `20` `.rs`, `71` `.lean`** | **`40,533` `.antt` (`9.56M` LOC), `7,643` `.rt` (`1.31M` LOC), `2,037` `.rs` (`1.27M` LOC), `643` `.lean` (`100.1K` LOC)** |

---

## 1. End-to-End Architecture & The 7-Link Proof Spine

Every verified Rattle binary (`rattle_binary` without foreign FFI axioms, or rechecked via `bootstrap/recheck/recheck.sh`) is covered by seven compositional links connecting user contracts to x86-64 Linux 6.18 execution:

```text
[.rt Source + specs/*.antt + proofs/*.antt]
    │  Frontend (syntax..lower): surface -> MIR (parser proved against Grammar.antt;
    │  overall surface-to-MIR lowering & contract reader TRUSTED — surface Rattle has no formal semantics)
    │  Borrowck (Polonius) + Proving (derivation, proof-terms): UNTRUSTED -> emits RattleChecker certificate
    ▼
Link 1: IsVerified / IsVerifiedWith               (rattle/logic/guarantees/src/Verified.antt)
    │  ProgramIsTyped (by refl) ∧ checker_is_sound ∧ no faulted UB ∧ keeps main Claim
    ▼
Link 2: MIR-to-MIR Pass Backward Transport        (rattle/compiler/backend/passes/**)
    │  prune/hollow/vacate -> atomics -> statics -> optimize (9 sub-passes) / quick-specialize -> recursion
    ▼
Link 3: 3-Tier Per-Function Codegen (IsCompiled)  (rattle/compiler/backend/codegen/{baseline,quick,optimizing})
    │  Shared ABI across Baseline, Quick (7 stages), and Optimizing O3 (Mid/Low SSA + Rideau-Leroy check_alloc)
    │  with deterministic per-function fallback (backend/fallback/)
    ▼
Link 4: Single-Thread Sequential Simulation       (rattle/compiler/backend/refinement/function/)
    │  Implements: reorders non-atomic local memory freely between sync points; BothMoved strict progress
    ▼
Link 5: Multi-Thread x86-TSO Store-Buffer Lifting (rattle/compiler/backend/refinement/threads/)
    │  ThreadsAreCorrect: Foresight flush-order tags reconcile MIR release writes with FIFO store buffers
    ▼
Link 6: X86 Decoder, Witness Runtime & ELF Linker (rattle/compiler/backend/{x86,abi/tables,runtime,link}/)
    │  Spells -> Decodes (against X86.Decode.Decoder) + Performs + IsRuntime + CanLink -> compiled_is_executable
    ▼
Link 7: IsBuiltFrom -> IsCompiledFrom & MeetsClaim (codegen/specs/Program.antt, linux/specs/{Executable,Claim}.antt)
       For every valid IsHost (x86-64-v3 / AVX-512) and Allocator, fair unkilled runs refine fair MIR runs
```

---

## 2. AnTT Proof Assistant (`antt/`)

**AnTT** (20 crates in `antt/crates/` plus `antt/kernels/{judge,proved}`) implements **predicative Cartesian cubical type theory** following Sterling (2021), Angiuli et al. (MSCS 2021), `cooltt`, and Cavallo & Harper (POPL 2019) indexed higher inductive types (HITs):

- **Core features:** Interval `𝕀`, cofibration logic `𝔽` with proposition symbols `Υ_p`, extension types `Ext`, `coe`/`hcom` without tube-validity side conditions, `V` types + `fcom` giving computational univalence, n-ary records with $\eta$, $\eta$ at empty data types, prenex universe polymorphism (`Type ℓ`, no cumulativity, no impredicative `Prop` or UIP), and strictly positive `data` lowered to kernel eliminators.
- **Controlled unfolding (`TT_P`, Gratzer et al.):** Definitions are **opaque ("shut") by default**, even inside their own file. Unfolding requires explicit `unfolding f` or `unfold f in e`. Because per-declaration read logs distinguish `interface(f)` from `body(f)`, changing a proof or implementation body invalidates **zero** downstream declarations that do not unfold `f`.
- **Dual kernels behind a zero-metavariable binary wire (`Door::exchange`):**
  1. **`antt-judge` (`antt/kernels/judge/`, `20,606` raw LOC / `17,238` code lines):** Fast production kernel with word-level hash-consed `mmap` arenas (`unsafe` isolated to 4 calls in `src/raw.rs`) and per-task register-window bytecode compilation (`code.rs`, `run.rs`).
  2. **`antt-proved` (`antt/kernels/proved/`, `20,056` raw LOC / `16,574` code lines):** Restricted `while`-loop Rust kernel whose core judgment rules are translated via **Charon + Aeneas** into Lean 4, where an unpublished Lean theorem proves model existence (no proof of `⊥` for dependency-closed, trust-free, axiom-free sets). Untrusted `advice/` (`4,179` LOC safe Rust) supplies step/stack budgets and caches that cannot turn a refusal into acceptance; `admit::packs` verifies compressed proof-term round-tripping (`same(unpack(pack(t)), t)`) in-kernel.
  3. **`antt-core` (`antt/crates/antt-core/`, `2,985` code lines + printing):** Standalone rechecker linking no elaborator or cache logic (`--kernel proved` or `--kernel both`).
- **Term-level isolated tactics (`antt-tactics`):** AnTT has **no mutable tactic goal state** and its tactics perform **no induction**; `rw`, `simp`, `grw`, `cc`, `omega`, `grind`, `grind_qf`, `hlevel`, `search`, and `reify` run in isolated `Tc` machines and emit raw kernel terms.
- **Scale demonstrations (`antt/mathlib/`):**
  - **Mathlib port:** Translates **230,852 of Mathlib's 230,940 theorems (>99.96%, all but 88)** and **39,242 of 39,425 definitions/types** across `11,156` `.antt` files (`5,900,581` LOC in `antt/mathlib/third_party/mathlib/src`). Checks `401,565` declarations across `11,162` modules in **~6 minutes** cold on 16 cores / 32 threads (13 GiB RAM) under both kernels, using classical axioms `lem` and `eps`.
  - **Generalized Riemann Hypothesis (`antt/mathlib/grh/`):** Translates Levent Alpöge's Lean proof for Dirichlet L-functions (`lsernau/grh-lean` commit `72fead10`; not peer-reviewed). The ~1.4 GB AnTT proof terms are generated locally (not checked into git) and check `194,674` declarations in **~10 minutes** on 16 cores under `antt-core --kernel both` against a 71-line human-audited `Statement.antt` written over AnTT's Dedekind reals (`antt/lib/reals`).
- **Candid Soundness Ledger (`antt/docs/soundness-ledger.md`):** Documents invariants I1–I18 and records **591 "wrong yeses" on trunk since August 31, 2026**, including **31 false statements checked** (4 in `antt-judge`, 1 in old kernel, 5 in elaborator, 21 via stale caches/interfaces), with **8 issues still open** at snapshot time.

---

## 3. Formal x86-64 and Linux 6.18 Model (`x86-model/`)

`x86-model/` (`595` `.lean` files / `90,194` LOC + `579` `.antt` files / `137,272` LOC + `6` `.c` files / `1,980` LOC, Lean toolchain `v4.33.1`) is developed in **both Lean 4 and axiom-free AnTT**:

- **Dual Lean + AnTT design:** `x86` and `x86-user` are mirrored file-for-file in `lean/` and `antt/`. Lean is the executable source of truth tested against real Intel (Haswell+, Gracemont+) and AMD (Zen+) CPUs via `x86-run` (~250,000 instructions/sec on Sapphire Rapids) and silicon fuzzing (recording **42 empirical hardware departures** from textbook x86-TSO across 11 Xeon/EPYC families). AnTT is a constructive transcription checked with zero axioms; **no mechanized equivalence check** connects the Lean and AnTT twins (`x86/antt/README.md`, `THREAT_MODEL.md`).
- **Proved model theorems:** `x86` proves 12 hardware theorems (`RunsAreEx86`, `Ex86IsTso`, `EncodePortablyDecodes`, `EncodePortablyComplete`, etc.); `x86-user` specifies Linux 6.18 user-space processes (`AddressSpace`, ELF `execve`, syscalls, futexes, signals, cBPF `seccomp`), without a refinement proof from ring-0 Linux booting on `x86`.
- **Validated workloads (`x86-model/x86-examples/`, Ubuntu 26.04 userland + Linux 7.0 kernel):**

| Example | Mode | Workload Verified on `x86-run` | Instruction Steps | Sapphire Rapids Time |
|---|---|---|---:|---:|
| `linux` | Full-system `x86 --boot` | Linux 7.0 boots from reset on 4 CPUs to shell (`run.sh shell` 5 min; full test 9 min) | 52M | 9 min (5 min shell) |
| `kvm` | Full-system `x86 --boot` | Linux 7.0 boots a nested Linux guest inside KVM (`kvm/vmm.c`, 119 LOC) | 48M | 15 min |
| `nginx` | User-process `x86-user` | nginx answers HTTPS requests over TLS 1.3 | 43M | 3 min |
| `java` | User-process `x86-user` | OpenJDK runs with JIT compilers and GC | 150M | 11 min |
| `gcc` | User-process `x86-user` | GCC compiles a 57-LOC C ray tracer (`gcc/rays.c`) and runs the output binary | 230M | 14 min |
| `doom` | User-process `x86-user` | Renders 70 frames of Doom at 320×200 | 250M | 15 min |
| `python` | User-process `x86-user` | CPython runs threads, SQLite, and NumPy | 340M | 17 min |
| `lean` | User-process `x86-user` | Lean 4 runs inside `x86-model` to check a proof about `x86-model` itself | 720M | 50 min |

- **`x86-demo/` (`30` `.lean` files, `4,425` LOC):** Lean-verified postfix 64-bit integer expression compiler proving `CompilerCorrect` against `x86-user`.

---

## 4. Verified Showcase Programs (`rattle/examples/`)

 across `130` logical `.rt` files (`15,054` LOC) and `546` `.antt` spec/proof/lemma files (`60,899` LOC):

1. **`exprc`:** Compiles an expression language directly to an x86-64 Linux ELF binary (`Vec<u8>`) with contract `ensures { Prints result (twin.interpret expr) }`, proving end-to-end against `X86User.Correct` that Linux loads the emitted bytes, writes `twin.interpret expr` to stdout, and exits with code `0`.
2. **`zlib`:** RFC 1950/1951 DEFLATE/zlib compressor and decompressor verified against a ~500-line specification (`twin.decode`), including **three implementations** (a `lean-zip` port, a faster pure-Rattle implementation, and one with **six verified inline AVX-512 `asm fn` routines** proved via `RattleAssembly.Body.Implements`) achieving ~1.5× `libdeflate` whole-file decompression speed in preliminary benchmarks. Notably, complex LZ77 match-finding and backward-DP optimal parsing (`links.rt`, `prices.rt`, `planned.rt`) require **zero functional-correctness proofs** because token emission is gated by `Blocks::repeat`'s `requires { specs.IsMatch ... }`.
3. **`ray_tracer`:** Multi-threaded SIMD BVH path tracer proved from real-number rendering physics (`antt/lib/reals`) down to IEEE-754 floats, SIMD lanes, threads, and x86-64, competitive with Intel Embree on multi-million-primitive scenes.
4. **`rounding` & `chunks`:** Verified floating-point rounding and slice-chunking libraries.

---

## 5. Trust Base, Threat Model & Candid Limitations (`rattle/docs/THREAT_MODEL*.md`)

### Trusted vs. Untrusted/Verified Boundaries

- **Verified (outside the TCB):** `compiler/borrowck`, `compiler/proving` (`derivation`, `proof-terms`), all 6 MIR-to-MIR pass suites, all 3 x86-64 codegens (`baseline`, `quick`, `optimizing`) + Rideau–Leroy `check_alloc` register-allocation validator, `abi/tables`, `x86` encoder, `link`, `runtime`, `bootstrap/backend`, and standard library implementations (`core`, `os`, `access`, `heap`, `global`, `alloc`, `std`).
- **Trusted (inside the TCB):**
  1. Surface-to-MIR frontend (`resolve`, `types`, `traits`, `typeck`, `elaborate`, `lower`) and contract reader — surface Rattle has no mechanized semantics (`compiler/syntax` parser is proved against `specs/Grammar.antt`, while overall frontend lowering is trusted).
  2. AnTT kernel/elaborator/cache/native extensions and `antt-facade`.
  3. Formal specifications: `rattle/logic/semantics` (`5,778` LOC trusted `src/`), `IsVerified`, `IsCompiledFrom`, stdlib `specs/`, and `x86-model` AnTT files (assumed equivalent to the hardware-tested Lean files).
  4. Foreign FFI axioms recorded in `NAME.verdict.axioms` (any false axiom voids guarantees).
  5. **Self-hosted `build/rattle` binary nuance:** `bootstrap.sh` builds Stages 2–5 with `--unproved` and statically links Rust `antt` + `musl`, printing `"The compiler is build/rattle, and no theorem covers it."` Full machine-checked compiler assurance instead goes through `compiler/cli/verified` rechecked and assembled via `bootstrap/recheck/recheck.sh` (`cut.mir` + `antt-core --kernel both`).
  6. **Resource-exhaustion vacuity caveat:** `IsCompiledFrom` permits `stack_overflow`, `table_overflow`, and `type_overflow` (`SIGTRAP`), so an executable that immediately traps on entry trivially satisfies `IsCompiledFrom` unless paired with an execution witness (`status != Overflowed`, formalized in the `babel` lane as `NonVacuousProgress`).

---

## 6. Cross-Pollination from the `babel` Lane (`~/Documents/GitHub/babel`) to `babel-js`

In the sibling `/Users/matthew/Documents/GitHub/babel` repository (`docs/research/concepts/rattle-verification-methodology-and-babel.md`, `sources/babel-subset/src/formal_rattle.rs`, `harness/subset/formal/BabelRustSim.lean`), Rattle's architecture was distilled into a **live 7-stage formal verification engine (`babel rattle-formal-verify`)** directly transferable to `babel-js`:

1. **Structured Typed IR (`JS-MIR`) Instead of Unstructured CFG or LLVM-to-C++/C# Myths:** Like Rattle's MIR (which uses structured `block`/`loop`/`exit`/`cond` statements rather than basic blocks) and `Babel`'s canonical structured AST, `babel-js` lowers Typed JavaScript to a structured **`JS-MIR`** that emits **both** clean C++20 (`clang++`) and C# 13 (`dotnet`) directly — avoiding the false assumption that LLVM possesses C++ or C# backends.
2. **6-State `Status` Refinement + `NonVacuousProgress` Across Multiple Oracles:** Pair `JS-MIR`'s seeded reference interpreter (`SplitMix64`, `maybe_nan`, monotonic `BlockId`s) with live execution across **Node.js**, **Clang++ C++20**, and **.NET 9 C#**, requiring both behavioral refinement (`IsCompiledFrom`) and `status != Overflowed` (`NonVacuousProgress`).
3. **Untrusted Optimizer "Advice" + Z3 Translation Validation + Baseline Fallback:** Gate every `JS-MIR` optimization (`const_fold`, backward-liveness `dce`, `algebraic_simplify`, `inline`) behind Z3 `QF_BV`/`QF_FPBV` equivalence checking, automatically falling back to unoptimized baseline `JS-MIR` if validation declines.
4. **Threat-Model Infrastructure Guards:** Enforce `.verdict.axioms` FFI allowlists, `ids.rt`-style `PathIdOriginTable` symbol-hash collision detection, `bootstrap/recheck` independent dual-oracle verdict rechecking with sealed cache keys, and adversarial compiler mutants (`SAT` witnesses) to falsify vacuity.

---

## Sources

- `/Users/matthew/Documents/GitHub/rattle/README.md`, `AGENTS.md`, `rattle/README.md`, `rattle/RELATED_WORK.md`
- `/Users/matthew/Documents/GitHub/rattle/antt/README.md`, `antt/docs/overview.md`, `antt/docs/soundness-ledger.md`, `antt/mathlib/{README.md,DETAILS.md,grh/src/Statement.antt}`
- `/Users/matthew/Documents/GitHub/rattle/rattle/docs/{THREAT_MODEL.md,THREAT_MODEL_DETAILS.md,BY_HAND.md}`
- `/Users/matthew/Documents/GitHub/rattle/rattle/examples/{exprc,zlib,ray_tracer}/README.md`
- `/Users/matthew/Documents/GitHub/rattle/x86-model/{README.md,lean-toolchain,x86/README.md,x86-user/README.md,x86-examples/README.md,x86-demo/README.md}`
- `/Users/matthew/Documents/GitHub/babel/docs/research/concepts/{rattle-verification-methodology-and-babel.md,formal-verification-lean-and-models.md}`
