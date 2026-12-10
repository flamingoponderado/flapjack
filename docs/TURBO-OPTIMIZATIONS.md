# turbo: x86-64 backend optimizations

The `turbo` branch speeds up the x86-64 code Flapjack generates from Pancake.
Every optimization below is covered by the existing correctness proofs: as of
`f5bf853aff`, `x64CLIOutput_correct`, `panToTargetCompileSemanticsX64` and
`panToTargetCompileSemanticsX64Executable` build, with axioms `propext`,
`Classical.choice` and `Quot.sound`.

## How the impact is measured

- **Workload:** the con-panqueque checker (`pancake/checker_pool.pnk`,
  unmodified) on three lean-kernel-arena tests, with 4 worker processes
  (`PNK_JOBS=4`).
- **Baseline:** the same program compiled by stock CakeML `cake --pancake
  --reg_alg=2`.
- **Method:** wall-clock seconds, two runs per binary (median shown), all
  binaries timed in one session on a shared machine. Expect about ±1% noise.
- **Correctness check:** each binary gives the same verdicts on all 612
  con-leche end-to-end fixtures as the `cake` build.

## Results

| # | optimization | commit | init-prelude | reachability | init |
|---|---|---|---|---|---|
| 0 | baseline: stock `cake` | — | 0.18 | 11.93 | 20.42 |
| 1 | no re-raise handler on calls without a source handler | f17ee87895 | 0.18 | 11.51 (−3.5%) | 19.49 (−4.6%) |
| 2 | one-word stores keep their address expression | f17ee87895 | 0.18 | 11.56 (±0) | 19.85 (+1.8%, see note) |
| 3 | RBP made allocatable (12 registers instead of 11) | f055a6f653 | 0.18 | 11.11 (−3.9%) | 19.35 (−2.5%) |
| 4 | SSA loop setup refreshes only variables the loop may write | c7d905d13a | 0.17 | 9.71 (−12.6%) | 17.48 (−9.7%) |
| 4b | (4) plus the injectivity guard needed by the proof | f5bf853aff | 0.16 | 9.60 (−1.1%) | 17.36 (−0.7%) |
| | **cumulative vs stock `cake`** | | **−11%** | **−19.5%** | **−15%** |

Each percentage is relative to the row above it; the last row is relative to
row 0.

## The optimizations

### 1. No re-raise handler on calls without a source handler

- **File:** `Pancake/CrepToLoop/ContextExact.lean`, the call case of
  `compileHOLExact`.
- **Change:** CakeML gives every returning call an exception handler. When the
  source call has no handler, that handler only re-raises. The call now gets
  no handler, so the exception propagates directly. This saves a handler
  frame and a branch per call.
- **Proof:** `NCompileCorrect/Call.lean` handles the no-handler case. The
  return path has no extra live-set cut (new lemma `locals_rel_of_inter`).

### 2. One-word stores keep their address expression

- **File:** `Pancake/PanToCrep/CompileExact.lean`, `compileStoreExactHOLW`.
- **Change:** a store of a one-word value compiles to `store addr value`,
  instead of binding the address and value to temporaries first. The backend
  can then fold `p + k` into the store's offset.
- **Impact note:** no measurable gain on the checker, and init came out about
  1.8% slower in this session. Kept because it shrinks code, and it is a
  prerequisite for further store optimizations. It is a candidate for
  re-measurement or reverting.
- **Proof:** `PcCompileCorrect/Store.lean` adds a single-store branch;
  `PanToCrepCompileValidity` and `NotMemContextAssignedMemGt` split on it.

### 3. RBP made allocatable

- **Files:** `Compiler/Backend/X64Config/Names.lean` (`x64Names`,
  `x64NameMap`) and `Compiler/Encoders/X64/Target.lean`
  (`avoidRegs := [4]`).
- **Change:** stack-language registers 11, 12, 13 and 14 are remapped so that
  RBP is an ordinary allocatable register. The reserved registers are now
  R14, R13 and R12.
- **Proof:** `X64Config/BackendProof.lean`, inverse map `x64NameInv`.

### 4. SSA loop setup refreshes only variables the loop may write

- **Files:** `Compiler/Backend/WordAlloc/SSAHelpers.lean` (`progWrites`,
  `loopKeep`, `loopSetupW`), used in `SSACcTrans.lean` at `.loop`.
- **Change:** `word_alloc`'s `loop_setup` gave every live variable a fresh SSA
  name at each loop entry. With nested loops, every loop-invariant value then
  needed a reconciling move on each back edge, which became long
  register/stack shuffles under register pressure. Now a live variable keeps
  its SSA name if the body cannot write it. `progWrites` is an
  over-approximation of the body's writes, and it also counts every cutset
  variable of calls, `alloc`, `install` and `ffi`. In the checker's
  `internApp`, this cut code from 3532 to 2042 instructions and stack-frame
  accesses from 2010 to 579.
- **Injectivity guard (4b):** a variable keeps its name only if no other live
  variable has the same SSA name. This keeps the entry map injective on the
  live variables, which `loopSetupWCorrect` (`Proofs/SSALoopSetup.lean`)
  needs. Its measured cost is at most about 1%.
- **Proof:** `loopSetupWCorrect`; `SSASemanticLoop` and
  `SSAProgramPropsLoopControl` use it. The structural `loopSetup_*` lemmas are
  now generic in an implicit `writes` list.

## Pre-existing fixes in the same branch

These are needed for the end-to-end theorem to build on the Lean/Mathlib
v4.36 port; they don't change performance.

- **`Set` is now a structure in Mathlib:** predicates used as sets
  (`sptDomain`, `memDomain`) are wrapped as `{x | p x}`, or the lemmas are
  restated pointwise.
- **Induction case name:** `Nat.strong_induction_on`'s case is now named
  `ind`.
- **Smaller fixes:** `LabelSets.rhs` is marked `noncomputable`, and an
  ambiguous `code` pattern in `WordToWord` `CompileSemantics` is renamed.

## Where the remaining time goes (checker, init)

From a sampled profile, by instruction class:

| instruction class | share of samples |
|---|---|
| heap memory | 56% |
| ALU/branch | 22% |
| stack-frame loads/stores | 13.6% |
| register moves | 7.3% |
| frame setup | 1.2% |
| call/ret | 0.4% |

The checker is memory-latency bound (hash-table probes with dependent loads).
The remaining call-related cost, about 22%, bounds what callee-saved registers
could gain.

## Tools

- **`x64main`:** `lake build x64main`, then
  `.lake/build/bin/x64main < prog.pnk > prog.S` (Pancake in, x86-64 assembly
  out). Link with con-panqueque's `pancake/ffi_checker.c`.
