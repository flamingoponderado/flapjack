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

## Second round: `codegen-verified`

These build on `523368a19c`. As before, `x64CLIOutput_correct`,
`panToTargetCompileSemanticsX64` and `panToTargetCompileSemanticsX64Executable` build
after every item, with axioms `propext`, `Classical.choice` and `Quot.sound`.

**Measure:** instructions executed (`perf` counter, in units of 10^9 = G) by the
con-panqueque pool checker (`pancake/checker_pool.pnk`, `PNK_JOBS=1`) on the
lean-kernel-arena tests `init` and `std`. Run-to-run noise is under 0.2%. Each row
includes the rows above it.

| # | optimization | init G | std G | step (init) | compile time |
|---|---|---|---|---|---|
| | `523368a19c` | 326.0 | 507.1 | | 226 s |
| 5 | checked register colourings from an untrusted allocator | 294.7 | 458.5 | −9.6% | 38 s |
| 6 | loop liveness: `break` keeps only what is live after the loop | 283.6 | 441.7 | −3.8% | 27 s |
| 7 | conditions that are comparisons branch on the comparison | 273.8 | 426.2 | −3.4% | 26 s |
| 8 | `&` and `|` of comparisons short-circuit in conditions | 266.8 | 416.0 | −2.6% | 26 s |
| 9 | bit tests `x & mask` and `(x >> k) & 1` in conditions as test-with-mask | 262.4 | 409.2 | −1.6% | 24 s |
| 10 | allocator built into `x64main` (no Python) | 262.8 | 409.6 | +0.15% (noise) | 27 s |
| 11 | commutative operands exchanged before two-address conversion | 258.4 | 402.2 | −1.7% | 21 s |
| 12 | loops without `continue` rotated (test at the bottom) | 255.5 | 398.0 | −1.1% | 20 s |
<!-- ROWS -->

### 5. Checked register colourings from an untrusted allocator

- **What it does.** `word_to_word`'s configuration has always had a table
  `col_oracle` of optional colourings, one per function. `word_alloc` checks a
  supplied colouring with `oracleColourOk` and uses it if the check passes;
  otherwise it runs the verified allocator (IRC). Until now the x86-64 driver always
  passed the empty table. Now `X64.NativeSource.compile` and `X64.NativeCLI.output`
  take the table as an argument `col`, and `x64main --colours FILE` reads it from a
  file.
- **Statement change.** The theorems are now stated for every table.
  `panToTargetCompileSemanticsX64`, `panToTargetCompileSemanticsX64Executable`,
  `panToTargetCompileSemanticsX64AsmExecutable`, `panToTargetCompileSemanticsX64Source`
  and `x64NativeSourceCompile_correct` have a new argument
  `col : List (Option (Spt Nat))`, and their compiler premise is on
  `pancakeX64BackendConfigCol col` (`pancakeX64BackendConfig` with
  `colOracle := col`). `x64CLIOutput_correct` is about
  `X64.NativeCLI.output format col source` for every `col`;
  `NativeX64Correctness` and `x64NativeSourceLogicalBound` take `col`. Nothing else
  in the statements changed. `col = []` gives the old statements
  (`pancakeX64BackendConfigCol_nil`, by `rfl`).
- **Proof.** `backend_config_ok` and `mc_init_ok` do not read the table:
  `x64BackendConfigOkCol` (`X64Config/BackendProof.lean`) and `x64InitOkCol`
  (`X64Config/Proofs.lean`). The rest is the existing chain with `col` passed
  through (`PanToTarget/X64Instance.lean`, `X64InstanceExecutable.lean`,
  `X64Source.lean`, `X64NativeSourceCorrect.lean`, `X64NativeCLICorrect.lean`).
  The soundness of `oracleColourOk` was already part of `word_alloc`'s proof.
- **Untrusted parts.** `Flapjack/X64/ColourOracle.lean` (the dump, the file reader)
  and `scripts/colour-oracle/ra4.py` (the allocator; it imports `ra3.py`). A wrong
  dump or colouring can only cost speed: a rejected colouring falls back to IRC.
  On the checker all 1044 colourings are accepted.
- **The allocator** (`ra4.py`): aggressive coalescing by move weight, Chaitin-Briggs
  select and eviction; then every web gets a home frame slot and sets of names of one
  web compete for registers, a set that gets none being split along its cheapest
  moves; then a single-name local search. Splitting works because the SSA pass
  renames a variable at every read, call and written loop variable, so a colouring
  can put the parts of one variable in different places.
- **Use.**

  ```
  x64main --dump d.txt < prog.pnk
  python3 scripts/colour-oracle/ra4.py d.txt cols
  x64main --colours cols < prog.pnk > prog.S
  x64main --check-colours cols < prog.pnk     # optional: counts rejected colourings
  ```

  The table must have an entry (possibly empty) for every function, as `ra4.py`
  writes it: a table shorter than the number of functions is ignored as a whole
  (`nextNOracle`).
- **Compile time.** The verified allocator is about 90% of the 226 s. With
  colourings: dump 9 s, `ra4.py` 17 s (8 processes), compile 13 s.

### 10. The colouring allocator inside `x64main`

- **What.** `Flapjack/X64/ColourAlloc.lean` (about 480 lines) is a Lean port of
  `ra4.py`. `x64main` with no option now computes a colouring for every function
  (one task per function) and compiles with that table; `x64main --irc` is the old
  behaviour (verified allocator only); `x64main --emit-colours OUT` writes the table.
  `--dump`, `--colours` and `--check-colours` are unchanged, so an external allocator
  can still be used.
- **Proof.** None needed and none written: the table is an argument of
  `X64.NativeCLI.output`, and `x64CLIOutput_correct` is stated for every table. The
  allocator is unverified driver code, like the Python tool it replaces.
- **Result.** On the checker all 1044 colourings are accepted. 262.8 G init / 409.6 G
  std, against 262.4 / 409.2 with `ra4.py`: the port iterates over sets in a different
  order, so ties break differently. Compile time for the checker: 27 s in all
  (allocator about 7 s of it), against 38 s with the Python tool and 226 s with the
  verified allocator.

### 6. Loop liveness: `break` keeps only what is live after the loop

- **File:** `Pancake/LoopLive.lean`, `shrinkHOL` (loop case) and `fixedpointHOL`.
- **Change.** `loop_live` analyses a loop body with a live set for `continue` and one
  for `break`. HOL's `shrink` uses `bex = union live_in (inter live_out l)` for
  `break` in the fixed-point iteration. Every variable in the loop's entry cutset is
  then live at each `break`, so at each use of the loop condition, so across the whole
  body. Now `fixedpointHOL` takes the `break` set as a separate argument and `shrinkHOL`
  passes `inter live_out l`, the cutset the shrunk loop applies when it exits. The
  live set at the end of the body is still `bex`. Fewer variables are live in loops,
  so the allocator spills less and the loop setup has fewer moves.
- **Why it is sound.** A `break` ends the loop through `cut_res` with the shrunk
  loop's exit cutset `inter live_out l`, so agreement on that set is all the exit
  needs. The no-fixed-point branch of `shrink` already used it.
- **Proof.** `loopLive_loop_core` (`Proofs/LoopLive/CompileCorrect.lean`) was already
  parametric in the `break` set, for that second branch. The loop case now
  instantiates it with `inter live_out l` in both branches. `fixedpoint_thm`
  (`LoopLive/Fixedpoint.lean`) is restated with the extra argument. Two other proofs
  mention `fixedpointHOL` (`CrepToLoop/Proofs/LocValueFree.lean`,
  `Proofs/PanToWord/EveryInstOkLess.lean`). About 25 changed lines in all.
- **HOL correspondence.** `shrinkHOL` and `fixedpoint_thm` are no longer literal ports;
  their `@[hol]` tags are removed and the doc comments say how they differ.
  `docs/HOL-THEOREM-MAP.json` still lists both and should be regenerated. The
  `loopLive_compile_correct*` theorems keep their HOL statement shape, now about the
  modified `shrinkHOL`.
- **Alone on `523368a19c`** (verified allocator, no colourings): 310.5 G init / 483.4 G std (−4.8% / −4.6% against 326.0 / 507.0), compile 168 s.

### 7. Conditions that are comparisons branch on the comparison

- **File:** `Pancake/CrepToLoop/ContextExact.lean` (`condTestCmpHOLExact`,
  `condTestHOLExact`, `condBranchHOLExact`; used by the `If` and `While` cases of
  `compileHOLExact`).
- **What.** HOL's `compile_def` evaluates every condition to a word and then branches
  on `word ≠ 0`. For `If (a < b)` that is a compare, a materialised 0/1 (two
  assignments and a branch in `loop`), and a second compare with zero. Now a condition
  whose top is a comparison is tested directly: both operands are compiled, and the
  `If` of `loop` compares them (`a` in a temporary; `b` as an immediate when it is a
  constant, else in a second temporary). Other conditions are compiled as before.
  A constant that does not fit an instruction is legalised by `word_to_stack`, as for
  every other `If`.
- **Why it is sound.** The comparison's value is `1` when it holds and `0` otherwise,
  so "value ≠ 0" and "comparison holds" agree (`wordCmpResultHOL_ne_zero`).
- **Proof.** New module `CrepToLoop/Proofs/NCompileCorrect/CondBranch.lean` (389
  lines): `condTest_ok` says what the test code establishes and `condBranch_eval`
  what the whole branch does, for any two branch programs. The `If` and `While` cases
  of `ncompile_correct` (`Proofs/NcompileCorrect.lean`, `NCompileCorrect/While.lean`)
  now go through `condBranch_eval` and are shorter than before. Four syntactic
  invariants each get one lemma about `condBranchHOLExact`
  (`CompExpSurvives.lean`, `NotMemContextAssigned.lean`, `LocValueFree.lean`,
  `Proofs/PanToWord/EveryInstOkLess.lean`). The end-to-end statement is unchanged.
- **HOL correspondence.** The `If` and `While` cases of `compileHOLExact` deviate from
  `compile_def` for comparison conditions only; `Test/CrepToLoopCompileExactParity.lean`
  still checks the HOL shape for other conditions.
- **Impact** (on top of 5 and 6): 273.8 G init / 426.2 G std, −3.4% / −3.5%.

### 8. `&` and `|` of comparisons short-circuit in conditions

- **File:** `Pancake/CrepToLoop/ContextExact.lean` (`crepIsBool`, `loopSizeHOL`,
  `condBranchHOLExact`; the previous whole-condition branch is now
  `condBranchBaseHOLExact`).
- **What.** For a condition `a & b` whose operands are comparisons (or `&`/`|` of
  comparisons), the branch is `if a then (if b then T else E) else E`; for `a | b` it
  is `if a then T else (if b then T else E)`. The second operand is not evaluated
  when the first decides, and no 0/1 values are built. The duplicated branch (`E` for
  `&`, `T` for `|`) must be small (`loopSizeHOL ≤ 4`, loops and handler calls count
  as large); otherwise the condition is compiled as in item 7.
- **Why it is sound.** The source semantics evaluates both operands, so both have
  values; skipping the second one loses nothing because expressions have no effects.
  Operands that are 0/1-valued (`crepIsBool_eval`) make `a & b ≠ 0` the same as
  `a ≠ 0 ∧ b ≠ 0`; for `|` this holds for all words.
- **Proof.** `CrepToLoop/Proofs/NCompileCorrect/CondBranch.lean` grows to 572 lines:
  `condBranchBase_eval` is item 7's theorem, and `condBranch_eval` (same statement, so
  the `If` and `While` proofs are untouched) follows by induction on the size of the
  condition; the nested conditionals are why its conclusion counts `n` conditionals
  to leave (`cutResN`). The four syntactic invariants use one generic lemma,
  `condBranchHOLExact_preserves` (`ContextExact.lean`). End-to-end statement unchanged.
- **Impact** (on top of 5 to 7): 266.8 G init / 416.0 G std, −2.6% / −2.4%.

### 9. Bit tests in conditions as test-with-mask

- **File:** `Pancake/CrepToLoop/ContextExact.lean` (`condBitPattern`,
  `condTestHOLExact`; the previous test is `condTestPlainHOLExact`).
- **What.** The conditions `x & c`, `(x & c) != 0` and `(x & c) == 0` with a constant
  `c` compile to the `Test`/`NotTest` comparison of `loop`'s `If` on `x` and the
  immediate `c` (x86 `test`), instead of an `and` into a temporary followed by a
  compare with zero (and, for the last two, a materialised 0/1).
- **Proof.** `condBitPattern_sound` and `condTestDefault_run` in
  `CrepToLoop/Proofs/NCompileCorrect/CondBranch.lean` (about 110 new lines);
  `condTest_ok` keeps its statement, so nothing above it changes. The syntactic
  invariants use `condTestHOLExact_code_cases` (`ContextExact.lean`): the code of a
  bit test is the plain test code of `x`. End-to-end statement unchanged.
- **Shifted bit.** `crepBitShift` further turns a test of `(y >> k) & 1` (logical
  shift by a constant `k ≤ 30`) into a test of `y` against `1 << k`, saving the shift.
  Proof: `test_shift` (a `BitVec` fact, by bit extensionality) and
  `crepBitShift_sound`, about 75 more lines in `CondBranch.lean`.
- **Impact** (on top of 5 to 8): 262.4 G init / 409.2 G std, −1.6% / −1.6%
  (266.0 / 414.3 without the shifted-bit case).

### 11. Commutative operands exchanged before two-address conversion

- **Files:** `Compiler/Backend/WordInst.lean` (`swapOps`, `binopComm`, `readNames`,
  `readCounts`, `swapChoice`; `threeToTwoRegProg` now runs `swapOps` first).
- **What.** x86-64 arithmetic is two-address, so `three_to_two_reg` turns
  `r1 := r2 op r3` into `r1 := r2; r1 := r1 op r3`. The move disappears only when the
  allocator can give `r1` and `r2` one register, that is when `r2` dies here. For
  `add`, `and`, `or`, `xor` the pass now first rewrites the instruction to
  `r1 := r3 op r2` when `r3` is read exactly once in the function and `r2` more than
  once (and `r1 ≠ r2`), so the destination starts from the operand that dies. Typical
  case: `x + 0x13981001220` with `x` used again, where the constant's temporary dies
  (`movabs $c,%rax; mov %rsi,%rdi; add %rax,%rdi` becomes `movabs $c,%rax; add %rsi,%rax`).
- **Why it is sound.** The exchange is sound for every choice function `sw`; the read
  counts are only a heuristic and nothing is proved about them.
- **Proof.** `evaluate_binop_comm`, `swapOps_correct` (with `swapOps_Loop` and
  `swapOps_call_some`, which follow the three `three_to_two_reg` proofs line by line)
  and `swapOps_distinctTarReg` in `WordInst/Proofs/ThreeToTwo.lean` (about 300 lines);
  `evaluate_three_to_two_reg_prog` keeps its statement. Eight syntactic invariants
  each get one equation `P (swapOps sw p) = P p`
  (`Pancake/Proofs/WordConvs/ThreeToTwo.lean`, `NotCreatedTail.lean`; about 260
  lines), and the `threeToTwoRegProg_*` theorems keep their statements. End-to-end
  statement unchanged.
- **HOL correspondence.** `threeToTwoRegProg` is no longer a literal port of
  `three_to_two_reg_prog_def`; its `@[hol]` tag is removed. `threeToTwoReg` is
  unchanged.
- **Impact** (on top of 5 to 10): 258.4 G init / 402.2 G std, −1.7% / −1.8%.

### 12. Loops without `continue` are rotated

- **File:** `Pancake/CrepToLoop/ContextExact.lean` (`crepNoContinue`,
  `rotLoopHOLExact`, the `While` clause of `compileHOLExact`).
- **Deviation from CakeML.** `while c {B}` whose body contains no `continue` (at any
  depth) is compiled as `if c { loop { B; if c continue else break } }`: one test
  before the loop and one conditional jump per iteration, instead of a test at the top
  and a jump back to it. A body with a `continue` keeps HOL's shape (a `continue`
  would skip the bottom test).
- **Proof.** `NCompileCorrect/NoContinue.lean` (`crepNoContinue_sound`: such a body
  never ends in `Continue n`, by `evaluate_ind`). `NCompileCorrect/While.lean` adds
  `WhileLoopAt` (the rotated loop is correct from any related target state in which
  the condition holds), `crepToLoop_while_rot_loop` (one turn: body, bottom test via
  `condBranch_eval`, then the loop again) and `crepToLoop_while_rot` (first test, then
  the loop). The re-entry state after the bottom test differs from the entry state, so
  the induction of `ncompile_correct` (`Assembly.lean`) now carries
  `PropertyAt ∧ WhileLoopOf`; no frame lemma for `loopSem` was needed. The HOL-shaped
  case theorem `crepToLoop_ncompile_correct_while` gains the premise
  `crepNoContinue c = false`. Four syntactic invariants got the extra shape
  (`CompExpSurvives`, `NotMemContextAssigned`, `LocValueFree`,
  `PanToWord/EveryInstOkLess`). About 590 lines added. `crepToLoop_ncompile_correct`,
  `crepToLoop_ocompile_correct` and the end-to-end statements are unchanged.
- **Test.** `Test/CrepToLoopCompileExactParity.lean`: the HOL-shape example now uses a
  body with `continue`; a second example shows the rotated shape.
- **Impact** (on top of 5 to 11): 255.5 G init / 398.0 G std, −1.1% / −1.0%. The
  unverified experiment's −2.0% included the jump-to-a-jump change below: without it
  the bottom test is emitted as `jcc L; jmp head; L: jmp exit`.

### Not done

- **Conditional jump to a jump** (`stack_to_lab`): done later, see item 14.
- **Three-address add and shift (`lea`)**. After item 11 the remaining copies before
  a two-address operation are `mov r,r; shl $i,r` 1.56%, `mov r,r; add $i,r` 0.70%,
  `mov r,r; add r,r` 0.13% of executed instructions (≤ 2.3% together). The x64 `asm`
  constructors can only express them with a general `lea`, and the trusted machine
  model (`X64/Machine/Decode.lean`) accepts only rip-relative `lea` and rejects SIB
  bytes with an index. Extending decoder, executor and the encoder proof
  (`MemDecodeProof` is 2817 lines for base+displacement alone) is estimated at 2000
  to 3000 lines and enlarges the trusted model. Not attempted.
- **Address arithmetic folded into loads and stores** (base+index×scale). Adds that
  feed a load address are ≈ 5.0% of instructions, `shl; add` pairs ≈ 4.3%.
  Displacement folding already works (missed cases 0.03%). Needs either a `Lea`
  arithmetic constructor through the whole backend (3000 to 5000 lines; `LongMul`
  touches about 109 files) or an index register in `Addr` (6000 to 10000 lines), plus
  the machine-model extension above. Not attempted.
- **Constants.** `movabs` ≈ 4%, `mov $imm` 2.5%, `xor`-zero 2.7% of instructions;
  these are already the shortest encodings the model has, the cost is in
  rematerialisation, an allocator matter (unverified side), not instruction selection.
- **`nop` padding only at address-taken labels.** Done later in another way, see item 17.
  `nop`s are 1.3 to 1.5% of executed
  instructions. Every label is kept at an even address by `lab_to_target`; the
  evenness invariant is used in 25 files of `LabToTarget/` (code-pointer tagging in
  the word-to-stack relation relies on it for all labels). Restricting it to
  address-taken labels needs a new label classification carried through those
  proofs; estimated 1000 to 2000 lines. Not attempted.
- **Calling convention** (native `call`/`ret`, callee-saved registers, stack-limit
  check). Not attempted this round. The stack-limit check costs ≈ 1.4% but removing it
  is unsound without a guard-page model; `call`/`ret` and callee-saved registers
  change `word_to_stack` (≈ 40k proof lines) and `stack_alloc` (≈ 20k); no cheap
  verified part was found.
## Third round: the kernel checker `nm-pancake`

Same branch, same three theorems with the same statements and axioms after every item.

**Measure:** instructions executed (10^9 = G) by the single-process kernel checker
`nm-pancake` (commit `2298357`; `build/full/nm.pnk`) on
the lean-kernel-arena tests `init` and `std`; the verdict lines are compared too
(identical in every build). The same `.pnk` translated to C and compiled with `gcc -O2`
needs 20.756 G / 35.389 G. Each row includes the rows above it. The benchmark moves:
all rows were re-measured at `2298357` with the compiler of each row. At the earlier
benchmark commit `de038e0` the same three compilers gave 28.073 / 48.062,
26.896 / 46.142 and 26.611 / 45.608 (gcc 20.228 / 34.407).

| # | optimization | init G | std G | step (init) | ratio to gcc (init / std) | compile time |
|---|---|---|---|---|---|---|
| | `cdc84d415e` (items 1 to 12) | 28.575 | 49.084 | | 1.377 / 1.387 | 2.5 s |
| 13 | offset of a sub-word load folded into the load | 27.480 | 47.296 | −3.8% | 1.324 / 1.336 | 2.3 s |
| 14 | `if c { break }` / `{ continue }` is the conditional jump itself | 27.195 | 46.758 | −1.0% | 1.310 / 1.321 | 2.3 s |
<!-- ROWS3 -->

### 13. The offset of a sub-word load is folded into the load

- **Files:** `Compiler/Backend/WordInst.lean` (`foldLoadPair`, `foldLoadOffset`); the
  pass runs in `compileSingle` (`WordToWord/Compile.lean`) between `word_simp` and
  `inst_select`, and in the copies of that pipeline (`ExecutableCompile.lean`,
  `FastCompile.lean`, `BackendPasses/WordOptimise.lean`, `X64/ColourOracle.lean`).
- **What.** `ld32 (e + k)` and `ld8 (e + k)` reach `word` as
  `t := e + k; t := mem32[t + 0]`: only the word-sized `Load` expression got its offset
  from `inst_select`. The pass rewrites the pair to `t := e; t := mem32[t + k]` when `k`
  passes `addr_offset_ok` (`byte_offset_ok` for `ld8`). `ld32 ((w << 5) + 24)` was
  `shl; add; mov (reg)` and is now `shl; mov 24(reg)`. The pair is recognised at the end
  of the left-nested sequences that `word_simp` produces.
- **Why it is sound.** The destination of the load is the temporary that held the
  address, so the first assignment is overwritten either way and both programs end in
  the same state.
- **Proof.** `WordInst/Proofs/FoldLoadOffset.lean` (361 lines): `evaluate_foldLoadPair`
  for the pair, `foldLoadOffset_correct` for the pass (the congruence cases follow
  `swapOps_correct`). `Pancake/Proofs/WordConvs/FoldLoadOffset.lean` (137 lines): labels,
  handlers, created sub-programs unchanged, instructions stay valid
  (`foldLoadOffset_everyInstOkLess`). Each chain proof over `compileSingle` gets one
  step (`compile_single_lem`, `singleValid`, `singleLabels`,
  `goodHandlers_fullCompileSingle`, `compile_single_not_created_subprogs`). End-to-end
  statements unchanged.
- **HOL correspondence.** `compileSingle` is no longer a literal port of
  `compile_single_def`; its `@[hol]` tag is removed.
- **Not covered.** Stores `st32 (e + k), v` and `st8`: the address temporary is not
  overwritten, so the rewrite needs either a base that is a variable or a liveness
  argument. After this item `add $k,r` directly before a memory access through `r` is
  0.19% of executed instructions (2.3% before).
- **Impact:** −3.8% init / −3.6% std (−4.2% / −4.0% at benchmark commit `de038e0`).

### 14. A branch that only breaks or continues is the conditional jump itself

- **Files:** `Compiler/Backend/StackToLab/Native.lean` (`jumpLabHOL`, two new clauses in
  the `If` case of `flattenHOL`).
- **What.** `If c (Break) q` was flattened as `jcc-not L; jmp exit; L: q`: a conditional
  jump around an unconditional one. When a branch is a bare `Break` or `Continue`
  (possibly behind `Skip;`), `flatten` now emits the single conditional jump to the loop
  label and lets the other branch fall through, with no fresh label. The bottom test of
  a rotated loop was `jcc L; jmp head; L: jmp exit` and is now `jcc exit; jmp head`.
- **Proof.** The simulation invariant of `flatten` (`FlattenConcl`,
  `Proofs/FlattenCorrect/Statement.lean`, repeated in `FlattenCorrect.lean`) said that
  after a `Continue` the machine is poised at an unconditional jump line. It now says
  what the loop case needs: one step from that state reaches the loop head
  (`∀ p c, locToPc n1 n2 t2.code = some p → evaluate {t2 with clock := c+1} =
  evaluate {t2 with pc := p, clock := c}`), which a taken conditional jump satisfies
  as well. Changed: `Leaves.lean` (`Continue`), `Loop.lean` (`loopReentry`),
  `If.lean` (two new shapes, `flattenConclJumpTaken`), `FlattenHelpers.lean`
  (`jumpLabEvaluate`, `noRetCorrect`, label preservation), `LabelSets.lean`
  (`jumpLab_getD_mem_rhs`, `complex_of_jumpLab`, `handler_of_jumpLab`),
  `CodeInstalled.lean` (`jumpLabNoLabels`). 276 lines added, 47 removed, in 11 files.
  This is an internal invariant; the end-to-end statements are unchanged.
- **HOL correspondence.** `flattenHOL` deviates from `stack_to_lab$flatten` in these two
  clauses.
- **Impact:** 27.195 G init / 46.758 G std, −1.0% / −1.1%.

### 15. Layout hints: rarely taken branches go behind the function

- **Files:** `Compiler/Backend/StackToLab/Native.lean` (`flattenHOL`,
  `progToSectionHOL`), `StackToLab/Compile.lean` (`Config.layout`),
  `X64Config/BackendConfig.lean` (`pancakeX64BackendConfigCol col lay`),
  `X64/LayoutHint.lean` and `X64Main.lean` (`--layout FILE`, `--labels OUT`),
  `scripts/layout-hints.py`.
- **What.** `flatten` returns two pieces of code, the one in line and the cold one, and
  a section is the first, then the second, then its final label. A
  table of hints, by section and label, is asked at every conditional that needs a label of
  its own. With 1 the `else` branch goes to the cold code, `jcc-not L; then; L': ...
  L: else; jmp L'`; with 2 the `then` branch does; with any other answer both branches
  stay in line as before. So the common path runs straight through: an executed branch
  costs a slot of the fetch unit when it is taken, not when it falls through.
- **The hint is not trusted.** The theorems hold for every table, as they do for
  every colouring table (item 5). `layout-hints.py` derives one from the processor's
  branch records (`perf record -b`): for every conditional it counts how often each side
  ran and picks the placement with the fewest taken branches, or with `-i` the one with the
  fewest executed instructions (on con-panqueque 0.8 % fewer instructions, the same cycles).
  It needs a rebuild of the hints when the program changes; a stale file costs speed only.
- **Proof.** All in `StackToLab/Proofs`. The simulation theorem of `flatten`
  (`FlattenProp`) quantifies over the hint and has one more hypothesis: the cold code is
  installed somewhere (`coldInstalled`). The conclusion is about the code in line, as
  before; the new case in `If.lean` jumps to the cold branch, runs it by the induction
  hypothesis at that position and jumps back. The state relation says for every function
  that both pieces of its section are installed. The lemmas about lines (labels
  distinct and defined, no `Install`, no shared memory, encodable) are stated for the
  code in line followed by the cold code. `compileNoStubs` takes the layout too, since
  the oracle of installed code uses the same sections.
- **HOL correspondence.** `flattenHOL` and `progToSectionHOL` lose their `@[hol]` tags.
  Without hints the lines are the same as before up to label numbers (a conditional
  always takes two labels now, so that label numbers do not depend on the hints), and
  the assembly is byte for byte the same.
- **Impact** (`nm-pancake` as of 2026-12-28, one process, hints from branch records of `std` and
  `cslib`; the two binaries ran side by side, 8 rounds, medians, on a shared machine with a few
  percent of noise):

  | test | taken branches | instructions | user cycles | user time |
  |---|---|---|---|---|
  | `std` | 5.58 G → 3.12 G | 49.71 G → 50.13 G | 29.09 G → 28.64 G | 6.03 s → 5.95 s |
  | `cslib` | 20.01 G → 11.24 G | 180.1 G → 181.6 G | 133.7 G → 129.1 G | 27.59 s → 26.84 s |

  Reordering the same blocks freely in the assembly text (not verified; also without the `nop`s
  that pad labels) gives 126.9 G cycles on `cslib`: what is left are unconditional jumps at
  the end of loops and the padding (3.5% and 3.3% of the instructions).

### Measured and left alone (third round)

- **Placement of frame set-up and stack check (shrink-wrapping).** From block-smoothed
  samples: entries of functions with a frame are about 0.21% of executed instructions,
  and at least half of these executions return without a call (`eval_c`, `eval_n`,
  `fr_make_c`, `infer_val_full_x`, `tab_put`, `fr_make_n`, `apply_all`). At 4 to 6
  instructions saved per such execution the bound is about 0.4 to 0.65%. In the
  compiler this is a change to `word_to_stack` and `stack_alloc`, whose proofs are the
  largest of the backend (about 60k lines); not attempted. A source author gets the
  same effect by moving the slow path of a hot function into its own function.
- **Allocator (unverified, behind the checker).** Three variants of the weights in
  `X64/ColourAlloc.lean`: loop weight 16 (26.934 / 46.169), loop weight 4
  (26.955 / 46.260), cold branches divided by 8 (26.900 / 46.147), against
  26.896 / 46.142 at `de038e0`. No variant gains; the allocator is unchanged.
  Rematerialising a constant instead of reloading it is not expressible as a colouring.
  `movabs $addr, r; mov (r), r` for globals at 64-bit addresses is 3.3% of instructions:
  several accesses share one `movabs` only if the source names the base
  (`var t = BASE; ... ld64 (t + 8)`).
- **Base+index addressing, `lea`.** `add r, r; access (r)` is 1.26% of instructions.
  The trusted x86-64 model decodes no SIB form; adding one (decoder, encoder,
  `asm_ok`, a new `Addr` shape through `word`, `stack`, `lab`) is estimated at 3 to 10k
  lines and extends the trusted base. Not started.
- **Stores with offset** (`st32 (e + k), v`, `st8`): 0.19% left after item 13.
- **`nop` padding** (0.84% of instructions): every label is padded. Done later, see item 17.
- **Inlining.** The verified inliner already exists (`Pancake/CrepInline.lean`, port of
  CakeML's `crep_inline`), driven by the source keyword `inline fun`; `nm.pnk` uses it
  nowhere. Marking 15 tiny leaf functions `inline` compiled and checked, but cost
  +0.4% (27.007 / 46.337 at `de038e0`): the inlined bodies raise register pressure in
  hot callers. Selection is a source-level matter and needs measuring per function.

### Functional fix: locals under `ld32` and `st32`

- **File:** `Parser/Localise.lean`. CakeML's `localise_exp` and `localise_prog` have no
  clause for `Load32` and `Store32`, so a local variable in their operands stayed
  marked global and the static check rejected the program. Flapjack now localises
  these operands. This is a deliberate deviation from CakeML's parser; the tests in
  `Test/Parser.lean` record it.
- **Proof:** `Parser/LocaliseByteRanged.lean` (two cases).
- **Impact:** none on the checker (it does not use `ld32` on locals).

## Sixth round: the reader of con-panqueque, and single instructions

Same three theorems, same statements and axioms after every item. Measured with a prototype of
con-panqueque's checker of 2027-01-02, which was not published, so the numbers cannot be repeated exactly: proved
builds of the compiler, instructions executed, one process where nothing else is said. The verdict lines are the same in every build.

Items 16 to 19 together, on `mathlib` with the version of the checker that came after the prototype:
239.52 → 226.78 G with eight processes (−5.3%), 212.60 → 201.17 G with one (−5.4%).

### 16. Eight bytes at any address are one load

- **Files:** `Compiler/Backend/WordInst/UnalignedLoad.lean` (`unalignedLoad?`, the recogniser),
  `WordInst.lean` (`instSelectExp`, first clause of a binary operation); the new memory operation
  `loadU` in `WordMemOp`, in the semantics of `word`, `stack`, `lab` and `asm`
  (`memLoadUExact`, `AsmSem.memLoadU`), in the X64 encoder (the bytes of `load`) and in
  `asmInstOkExact`; `Test/UnalignedLoad.lean`.
- **What.** Pancake reads words at aligned addresses only. A program that wants the eight bytes at
  any `q` takes them from the two words that hold them:
  `((ld64 (q & -8)) >>> ((q & 7) << 3)) | (((ld64 ((q & -8) + 8)) << 1) << (63 ^ ((q & 7) << 3)))`,
  about 16 instructions. Instruction selection recognises this expression, in the form that
  `pullExp` and `flattenExp` leave of it, and emits `mov w(e), r`, where `q = e + w` if `w` is a
  valid offset. `q` must be the same expression in all four places, the constants must be these.
- **The target.** `asm_ok` accepts `loadU` for little-endian x86-64 only, and the recogniser asks for
  the same, so the other targets never see it. The model of x86-64 already reads at any address; nothing
  in the trusted base changes.
- **Why it is sound.** `loadU` at `a` has a value if each of the eight bytes lies in a word of the
  domain, otherwise the semantics is stuck, as for `load`. The source expression has a value only if
  both aligned words are in the domain and hold words (not code locations), also where `q` is aligned
  and the second word contributes nothing. That gives every byte of the `loadU`
  (`loadU_two_words`). The converse is false and not needed.
- **Proof.** `WordInst/Proofs/UnalignedLoad.lean` (346 lines): `unalignedLoad?_value`, the recognised
  expression and the `loadU` have the same value; used in `inst_select_exp_thm`. Every proof
  that goes through the memory operations has a case more: dead code, colouring, SSA
  (`SSASemanticInstLoadU.lean`), common subexpressions, `word_to_stack`, `stack_alloc`, `stack_remove`,
  `stack_names`, `stack_to_lab`, `lab_filter`, `lab_to_target`, the X64 encoder. A `loadU` in `lab`
  reads bytes through the same relation as `load8`, so no alignment is needed there. In shared
  memory (`sh_mem`) `loadU` is a second name of `load` and is never generated.
- **HOL correspondence.** `instSelectExp` loses its `@[hol]` tag. `WordMemOp` has one constructor more
  than `memop`; definitions by cases on it have a clause more than in HOL and agree on the others.
- **Test.** `Test/UnalignedLoad.lean` compiles the source text of con-panqueque's macro `LDU` at several
  kinds of addresses and compares the machine code with that of the same program with `lds 1 q`. No
  proof notices when an earlier pass changes the expression and the recogniser misses it; this does.
- **Credit.** Recognising a load written with shifts and ors is what GCC does in its `bswap` /
  store-merging pass and LLVM in AggressiveInstCombine (`foldLoadsRecursive`). They
  start from byte loads; the two-word form is con-panqueque's.
- **Impact:**

  | test | before | after | |
  |---|---|---|---|
  | `init` | 9.861 G | 9.003 G | −8.7% |
  | `std` | 16.988 G | 15.481 G | −8.9% |
  | `mathlib` | 191.995 G | 177.956 G | −7.3% |

### 17. No `nop` in front of a label inside a function

- **Files:** `Compiler/Backend/LabToTarget/SecondPass.lean` (`onlyLabels`, `linesUpdLabLen`),
  `LabToTarget/LabelRuns.lean` (new, the invariant).
- **What.** `lab_to_target` gave every label an even position, with a `nop` in the instruction before
  it where needed, and that `nop` is executed each time control falls through to the label. Now only
  the labels behind the last instruction of a section ask for one. The next section
  starts at an even position, and nothing runs through the end of a section.
- **Why it is sound.** The semantics uses the evenness of a code address in one place: the comparison
  `Test` of a code location with 1 is false. `word_cmp` defines it for the start of a
  section (`Loc n 0`) only, and is stuck for any other location.
- **Proof.** The theorem about label removal (`removeLabels_correct`) and the state relation (`stateRel`)
  now say that the position of each label 0 is even, in place of each label; `wordCmp_lemma`
  shows that no other label can be tested. The padding
  proofs used "a label at an even position has length 0, at an odd one length 1"; they now
  use `labelRunsOk`: a label directly after a label has length 0, so the `nop` for a label
  moves that label only. Every section has an even length (`padCode_evenSections`), which gives the
  position of its start. No statement outside `LabToTarget/` changes.
- **HOL correspondence.** `linesUpdLabLen`, `lineOk`, `stateRel` and the theorems whose statements
  change lose their `@[hol]` tags.
  `LabelPositionUpdates.lean` (`lines_upd_lab_len_pos_ok`, `upd_lab_len_pos_ok`) is removed, since its
  statements are false now; the files on even labels that only it connected stay as unused ports.
- **Left.** The `nop`s that fill up an instruction whose final encoding came out shorter than
  the length reserved for it.
- **Impact** (after item 16):

  | test | before | after | |
  |---|---|---|---|
  | `init` | 9.003 G | 8.823 G | −2.0% |
  | `std` | 15.481 G | 15.147 G | −2.2% |
  | `mathlib` | 177.956 G | 174.041 G | −2.2% |

### 18. A jump to a jump goes to the final target

- **Files:** `Compiler/Backend/LabThread.lean` and `LabThread/Proofs/` (new), `LabToTarget/Compile.lean`.
- **What.** If the first instruction after the target label of a `Jump` or `JumpCmp` is a `Jump`, the
  target of that one is taken, and so on. Only these two change their label: `Call` and
  `LocValue` produce code addresses, and the code and its labels stay where they are. The pass runs
  in `lab_to_target`, after `filter_skip`.
- **Loops of jumps.** A chain is followed for at most 32 steps. A jump whose chain is longer, so also every
  jump into a loop of jumps, keeps its target.
- **Proof.** `threadJumps_simulation`: the old code, given one more tick of the clock for each skipped
  jump, has the same result and FFI state. `thread_semantics` turns that into equal semantics, with
  the argument of the `filter_skip` proof, now a lemma of its own
  (`LabProps/SemanticsOfClock.lean`). The labels need not be distinct: the map keeps the first of
  two, as `loc_to_pc` does.
- **Code that installs code.** With `Install`, a label could be defined again in the new code. Such a
  program is left alone by the pass, and the theorems of `lab_to_target` (`semanticsCompile` and its two
  lemmas) now ask for code without `Install`. HOL also allows `Install` without
  shared-memory instructions. Pancake programs have no `Install` (`from_pan_to_lab_no_install`), so the
  end-to-end theorems do not change.
- **HOL correspondence.** `compile` and the three theorems lose their `@[hol]` tags.
- **Origin.** A textbook optimization ("flow-of-control optimizations" in Aho, Sethi and Ullman's
  *Compilers*); GCC and LLVM do it as part of their jump optimizations.
- **Impact** (after item 17; con-panqueque's checker, one process):

  | test | before | after | |
  |---|---|---|---|
  | `init` | 8.823 G | 8.777 G | −0.5% |
  | `std` | 15.147 G | 15.070 G | −0.5% |
  | `mathlib` | 174.041 G | 173.201 G | −0.5% |

### 19. Comparing with memory, storing an immediate

- **Files:** `Compiler/Backend/LabFuse.lean` and `LabFuse/Proofs/` (new, the pass), `LabThread.lean`
  (`prepare`), `Encoders/AsmMem.lean` and `LabSem/MemOperand.lean` (new, the instructions and what they
  mean in `labLang`), `Encoders/X64/Machine/MemOperandCase.lean` (new, the encoder proof).
- **What.** `asm` and `labLang` have two instructions more, and the pass puts one of them in place of two
  adjacent ones, if the register that the first of the two writes is not read afterwards:

  | before | after | x86-64 |
  |---|---|---|
  | load a byte, `JumpCmp` with a number below 256 | `jumpCmpMem` | `cmp byte [mem], imm8`, `jcc` |
  | load a word, `JumpCmp` with a register | `jumpCmpMem` | `cmp [mem], reg` or `cmp reg, [mem]`, `jcc` |
  | `Const`, store of a word | `storeImm` | `mov qword [mem], imm32` |

  The pass runs in `lab_to_target`, after the jumps to jumps are gone and before `filter_skip` removes
  the place of the second line. Only x86-64 accepts the new instructions (`asm_ok`), and for other targets
  the pass does nothing.
- **Which registers are not read.** A register is dead at a label if every path from there writes it before
  it reads it. The pass computes this from the last line to the first until nothing changes, and
  nothing relies on that computation: `checkClaims` goes through the code once and compares what was
  found with the code behind each label. The proof is for any claims that pass. All registers
  count as read at shared-memory instructions, `Install`, writes of the code buffer and the end of a
  section, and before item 21 also at calls, FFI calls and jumps to registers.
- **Only adjacent lines.** So no instruction that writes memory stands between the load and the comparison. A
  rewriting of the finished code that also looked past other instructions gained 0.6% more on `std`.
- **Bytes.** The processor takes the highest bit of a byte as its sign. A zero-extended byte is not
  negative, so a signed comparison with a number below 256 becomes the unsigned one (`byteCompare_same`).
- **Proof.** `fused_simulation`: the two programs run in step, with registers that agree except where they
  are dead. `fuse_semantics` turns this into equal semantics. In `compile_correct`, `jumpCmpMem` is a case like
  `JumpCmp` and `storeImm` one like a store. `case_jumpCmpMem` and `case_storeImm` are the new cases of
  `encoder_correct x64Target`, and the other targets have none to prove.
- **Range of the jump.** The two instructions of `jumpCmpMem` have up to 15 bytes, two more than any other
  comparison with its jump, so `asm_ok` asks for two bytes of room in the displacement.
- **Trusted.** The clauses for the four instruction forms in the machine model (`docs/X64.md`,
  "Instruction forms added to CakeML's"). The text of the end-to-end theorems does not change.
- **HOL correspondence.** The types `asm` and `asm_with_lab`, `asm_ok`, the semantics of both languages and the
  functions on them have one or two clauses more than in HOL and agree on the others. `compile` has lost
  its tag with item 18. As there, code with `Install` is left alone.
- **Test.** `Test/LabFuse.lean`: each form, and the cases that must stay as they are.
- **Origin.** A standard step of instruction selection: GCC does it in its `combine` pass, LLVM by folding
  loads into their users. A result that is checked and not proved is the method of item 5.
- **Impact** (after item 18; con-panqueque's checker, instructions of all processes):

  | test | processes | before | after | |
  |---|---|---|---|---|
  | `init` | 1 | 8.777 G | 8.569 G | −2.4% |
  | `std` | 1 | 15.070 G | 14.713 G | −2.4% |
  | `mathlib` | 1 | 173.202 G | 168.986 G | −2.4% |
  | `std` | 8 | 18.144 G | 17.733 G | −2.3% |
  | `mathlib` | 8 | 186.947 G | 182.413 G | −2.4% |

### 20. The computation of an address becomes part of the load or store

- **Files:** `Compiler/Backend/LabAddr.lean` and `LabAddr/Proofs/` (new, the pass), `LabThread.lean`
  (`prepare`), `Encoders/AsmMem.lean`, `AsmSem/Step.lean` and `LabSem/MemOperand.lean` (the new
  instruction `address` and what it means), `LabToTarget/MemOperandSim.lean`,
  `Encoders/X64/Machine/AddrCase.lean` (new, the encoder proof).
- **What.** An element of an array took a copy, a shift, an addition and the load. x86-64 can add up
  `base + index * scale + offset` in the load, with a scale of 1, 2, 4 or 8:

  | before | after |
  |---|---|
  | `mov rax, rcx`; `shl rax, 2`; `add rax, rdx`; `mov ebx, [rax+8]` | `mov ebx, [rdx+rcx*4+8]` |
  | `mov rax, rcx`; `add rax, rdx`, other uses of `rax` | `lea rax, [rcx+rdx]` |
  | `mov rax, rcx`; `add rax, 16`; `mov rbx, [rax]` | `mov rbx, [rcx+16]` |

  `asm` and `labLang` have one instruction more, `address`: a load or store of 32 bits, or `lea`. Loads
  and stores of other widths can get another base register and another offset, but no index.
  The pass runs in `lab_to_target`, after item 18 and before item 19. Only x86-64 accepts the new
  instruction (`asm_ok`), and for other targets the pass does nothing.
- **How.** A copy, an addition, a subtraction of a number or a shift to the left by 1 to 3 is *postponed*:
  its line becomes `Skip`, and the pass writes down which expression of other registers its register would
  hold. A later instruction that uses the register as an address gets the expression. At every line, each
  postponed register is not read there in another way, and no register of its expression is written; where
  it is no longer postponed, it is dead (see item 19). Nothing stays postponed at a label.
- **What moves.** Only these computations, and they use registers only. Loads, stores and everything else
  stay where they are, in the same order, so no load crosses an instruction that writes memory. The flags
  do not matter: no `labLang` instruction reads flags that another one left. At the level of the
  processor, each `labLang` instruction that reads flags also sets them.
- **The choice is not trusted.** `decideLines` chooses what to postpone: what ends in an address, or saves an
  instruction, within the next 12 lines. `stepLine` checks each line for any choice, and the proof is about
  `stepLine`. A section for which the check fails stays as it is.
- **Proof.** `fold_simulation`: the programs run in step, one line for one line. Registers agree except
  where they are dead or postponed, and a postponed one has the value of its expression. Adding to
  a code label makes the old program fail, and the new one may go on, so `fold_semantics` needs that the semantics of the
  program is not `Fail`. `compile_correct` has this hypothesis already, and its statement is as before. `case_address` is the new
  case of `encoder_correct x64Target`; for the other targets there is nothing to prove.
- **Trusted.** The clauses for the three instruction forms in the machine model (`docs/X64.md`,
  "Instruction forms added to CakeML's"). The text of the end-to-end theorems does not change.
- **HOL correspondence.** As for item 19: one clause more, and code with `Install` is left alone.
- **Test.** `Test/LabAddr.lean`: each form, the cases that must stay as they are, and a wrong choice
  that the check refuses.
- **Origin.** A standard step of instruction selection (the matching of addressing modes in LLVM, `fwprop` and
  `combine` in GCC). A result that is checked and not proved is the method of item 5.
- **Impact** (after item 19, the later version of con-panqueque's checker, proved builds of the compiler,
  instructions of all processes). The code is 1.3% shorter.

  | test | processes | before | after | |
  |---|---|---|---|---|
  | `init` | 1 | 10.369 G | 10.113 G | −2.5% |
  | `std` | 1 | 17.660 G | 17.200 G | −2.6% |
  | `mathlib` | 1 | 201.169 G | 196.551 G | −2.3% |
  | `std` | 8 | 22.266 G | 21.491 G | −3.5% |
  | `mathlib` | 8 | 226.774 G | 220.293 G | −2.9% |

### 21. Dead registers over calls and returns

- **Files:** `Compiler/Backend/LabFuse.lean` (the claims, used by items 19 and 20), `LabProps/CodeAddresses.lean`
  and `LabFuse/Proofs/Step.lean` (new), `LabToTarget/Compile.lean` and `Backend.lean` (the argument `foreign`).
- **What.** Before each call that returns, the code writes a number (the descriptor of the stack frame, for a garbage
  collector) to the stack: `mov r10, n`; `mov [r14], r10`. Item 19 can make one instruction of the two, if `r10`
  is not read afterwards. Until now all registers counted as read at a call and at a return. Now the claims are
  for the whole program, and all 9009 places in con-panqueque's checker become `mov qword [r14], n`.
- **Calls.** They are jumps to label 0 of a section. There is now a claim for label 0 also, and the computation goes
  over all sections until nothing changes.
- **Returns.** A return is a jump to a register, and so is the return from an FFI call. labLang code makes a code
  address only with `LocValue` or `Call` (or `Install`, and then the passes do nothing). So the address is that of
  a label that some `LocValue` names, or the program has a `Call`. `named` is one claim for all of
  these labels, and with a `Call` it has to be empty. x86-64 code has no `Call`.
- **FFI calls.** They read five registers: the return address, two pointers and two lengths. The end of the program reads
  one of them. `lab_to_target` does not know which ones, as they are in the configuration of `stack_names`. `Backend.fromLab`
  has that configuration, so it computes the set of all others (`notForeign`) and passes it as the
  argument `foreign` of `LabToTarget.compile`. The empty set is always right; the incremental compiler for RISC-V uses it.
- **Not trusted.** As before, `checkClaims` compares the claims with the code, now also those for section
  starts and for each `LocValue`, and the proof is for any claims that pass.
- **Proof.** `LabelsIn P s`: every code address in a register or an aligned word of the memory of `s` is a label of `P`. At the
  start there is none, and each step keeps it (`Follows`). `step_dead` is one step of the same line with dead
  registers that differ, for every kind of line; the simulations of items 19 and 20 both use it. The condition on
  `foreign` (`ForeignOk`) is a hypothesis of `semanticsCompile`. The end-to-end theorems get it from `mc_init_ok`, which
  they ask for anyway, so their text does not change.
- **HOL correspondence.** `compile` has one argument more, and `from_lab` passes it, so `fromLab` loses its `@[hol]`
  tag.
- **Test.** `Test/LabFuse.lean`, the second half: the register is read in the called section, after the return, after an FFI call
  or not at all, a program with a `Call`, and wrong claims that are refused.
- **Origin.** The idea for the returns is that of the labels "whose address is taken", as GCC and LLVM keep them for
  indirect jumps; liveness over calls is known as interprocedural register allocation (`-fipa-ra` in GCC).
- **Time.** `x64main` needs 112 s instead of 95 s for con-panqueque's checker.
- **Impact** (after item 20, proved builds of the compiler, instructions of all processes). The code is 0.8% shorter.

  | test | processes | before | after | |
  |---|---|---|---|---|
  | `init` | 1 | 10.113 G | 9.983 G | −1.3% |
  | `std` | 1 | 17.200 G | 16.962 G | −1.4% |
  | `mathlib` | 1 | 196.551 G | 193.908 G | −1.3% |
  | `std` | 8 | 21.482 G | 21.184 G | −1.4% |
  | `mathlib` | 8 | 220.225 G | 217.194 G | −1.4% |

### Considered and not done (sixth round)

**Loads and stores of other widths with an index.** Rewriting the finished code, in place of a proved build:
with 64, 16 and 8 bits as well, −2.5% instead of −2.1% on `mathlib`. Each form is one more trusted
clause in the machine model.

**Other comparisons with memory.** From the same kind of measurement (`std`, 15.147 G instructions):
`cmp [mem], imm` with 64 bits −0.3%, with 32 bits −0.1%; `lea` with base and offset, without an index, −0.1%.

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

## Lean 4.37

The branch `codegen-437` is `codegen-verified` under Lean and Mathlib v4.37.0. Only proofs changed.
Built there: `x64main` and `Flapjack.Pancake.Proofs.PanToTarget.X64NativeCLICorrect` with everything
below it. For con-panqueque's new checker, `x64main` of both branches writes the same assembly.

The whole library was tried later (2027-01-02). The Pancake part, the backend from `word` down and the
encoders of all targets build. These proof files do not yet, nor anything above them, which is the
ML half of the compiler (`source` to `data`): `Misc/Multiword/Compare`,
`Misc/Sptree/Subspt/DomainSubset`, `NamespaceProps/LiftDomains`, `EvaluateProps/Length`,
`ClosFvs/Source`, `ClosCall/Proofs/InsertDomain`, `ClosMti/Proofs/TotalView`,
`DataToWord/.../CompareLoop`, `LabToTarget/OuterLabelDomain` and the `EvaluateClock` files of `FlatSem`,
`ClosSem`, `BvlSem` and `BviSem`. The reasons are three: a predicate is no longer taken for a `Set`,
`have`s left by `rw`, and a renamed case of an induction principle. Two more files fail for a reason of
this branch: `WordAlloc/ProductionFullSSAMemoryGuard` and the test `WordAllocSSACcTransParity`, both not
adapted to item 4. Further failing tests: `LabToTargetComputedLabelDomainParity`,
`LabToTargetZeroLabelExistenceParity`, `LabToTargetLabsDomainParity` (`Set`), `PanLangLoadStoreOpParity`
(no native code for a declaration), `CompileDefParity` (item 2), `AsmPropsPcCoverageParity` (a timeout) and with
it `CompilerParity`. `CompileMain.lean`, the program `flapjack-compile`, calls `X64.NativeCLI.output` without the
argument of item 15. All of these fail in the same way at the commit before item 16.

A build of the whole root `Flapjack` after item 21: 23 of its 5418 files fail and 971 are not tried, as they import one
of the 23. Apart from `LabToTarget/OuterLabelDomain`, `ProductionFullSSAMemoryGuard` and tests, all of them belong to the
ML half. Eight of the 23 are not in the list above:
`CakeParser/FromSexp/RoundTrip`, `FlatPattern/Proofs/BindingFold`, `FlatProps/PatternBindings` and
`Misc/Sptree/FromList/Domain` (neither they nor what they import has changed on this branch), `GcShared/Filter`,
`DataToWord/.../HeapPointerSizes`, `DataToWord/.../Depth/Limit` and `DataSpace/Proofs/Simulation` (the
errors are of the three kinds above). They were not built at the earlier commit for comparison.
Of the files that this branch changes, `BackendPasses/Stack` and `SourceToFlat/ToRiscVIncremental` are among
those not tried. Only the expressions that item 21 changes there were elaborated, separately.

What 4.37 asked for: an equation's `let`s stay as `have`s after `rw`, so a `split` needs a `dsimp only`
before it; an equation for a catch-all pattern leaves the condition that the earlier patterns do not
match (`InstSelect.lean`); `dsimp only` fails where it has nothing to do.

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
  out). Link with con-panqueque's `pancake/ffi_checker.c`. See item 5 for
  `--dump`, `--colours` and `--check-colours`, item 15 for `--layout` and `--labels`.

### Measured and left alone (fourth round, 2026-12-29)

All on `cslib`, one process, `nm-pancake` with layout hints (item 15).

- **Which functions to mark `inline`.** The program had 35 marked functions by then. Building it
  once per function without that mark, and then with combinations, showed that inlining is
  limited by code size, not by registers: with 18 marks instead of 35 it executes more
  instructions (181.6 G → 186.6 G) and is still faster, because the hot code is about half as
  large. Instruction-cache refills go from 2.8 G to 1.15 G, corrections from the second-level
  branch target buffer from 1.2 G to 0.6 G, instruction-TLB misses from 87 M to 2 M. User cycles
  of paired runs: about 2.5% fewer (median of 14 pairs, noisy machine). Rules of thumb: keep
  `inline` for small bodies and for bodies with one hot call site in a small caller; do not
  inline anything with a loop or a slow path into a function that is already large. Inlining
  further small functions brought nothing. Nothing in the compiler changes: the theorems hold
  for every choice of marks.
- **Allocator weights from a profile.** Execution counts of every conditional (from
  `layout-hints.py`'s data) instead of the loop depth: 186.6 G → 186.4 G instructions, no
  change in cycles. Dropped.
- **More registers.** The same program through `gcc -O2`, with registers taken away
  (`-ffixed-…`): 147.2 G instructions with 15 registers, 143.6 G with 10. So the gap to gcc
  is instruction selection (memory operands, scaled addresses, padding), not the two or three
  registers that our register assignment reserves.
- **Real `call` and `ret`.** 18% of the mispredicted branches (0.22 G) are returns, which are
  `jmp *reg` here; gcc has almost none. A `call` that leaves the machine stack balanced and a
  `push r; ret` would need about five more micro-operations per call and return, some 2 G of them,
  so perhaps half of the gain is left, and a place on the machine stack that the
  target's state relation must allow to be written. Not started.

### Upper bounds for instruction selection (fifth round, 2026-12-29)

The items above that were left out because of their proof effort had never been measured for their gain.
A script rewrote the finished assembly of `nm-pancake` (unproved, for measuring only; register liveness over
the whole program, results checked by running the checker on `init`). `cslib`, one process, instructions
executed, 203.2 G without a change:

| pattern | instructions (G) |
|---|---|
| short jumps where they reach | 203.2 (smaller code only) |
| no `nop` before labels | 196.9 |
| no frame descriptor stored before a call (nothing reads it without a garbage collector) | 202.9 |
| copy and add or shift as one `lea` | 202.5 |
| the same, and base + scaled index in loads and stores | 199.3 |
| compare with memory | 198.1 |
| store of a constant without a register | 201.8 |
| `test r, r` for a comparison with 0 | 201.7 |
| all together | 187.9 |

Every row includes short jumps. All together saved about
3% of the user cycles (median of 6 pairs, 0.967, with single pairs between 0.81 and 1.24, so the size of the
effect is uncertain). The removed instructions are cheap ones; the program waits for memory and for
instruction fetch. None of these is worth a change of the encoder and the machine model by itself.
