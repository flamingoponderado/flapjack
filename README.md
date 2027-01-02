# Flapjack

> **Warning** Although there is a Lean theorem about the Flapjack compiler, it might not mean anything. Flapjack is very young, and nobody has examined it carefully. Distributed “as is” under the BSD-3-Clause license.

Flapjack is an in-progress Lean 4 port of the formally verified Pancake compiler.

- A compiler correctness theorem from Pancake to a vibe-ported RISC-V semantics
  has been proven, under explicit assumptions: [Lean theorem](https://github.com/flamingoponderado/flapjack/blob/4e120dd7303f7e66a13f04ad60404273a9d90e9c/Flapjack/Pancake/Proofs/PanToTarget/RiscVInstance.lean#L45),
  [corresponding original CakeML theorem](https://github.com/CakeML/cakeml/blob/857f0d98da8f8a3580f34423338e697809308ede/pancake/proofs/pan_to_targetProofScript.sml#L1257).
- The vibe-ported RISC-V semantics differs from the authoritative Sail RISC-V
  model. [flapjack-riscv-check](https://github.com/flamingoponderado/flapjack-riscv-check)
  compares the two models. It proves that they run in lockstep, but only on
  the 37 instructions Flapjack's backend emits and only under restrictions:
  no hint encodings, aligned accesses to plain RAM, and a Sail configuration
  fixed to match the L3 model. Outside those restrictions the two models
  behave differently. The compiler correctness theorem has not been carried
  over to Sail. See [`docs/SOUNDNESS.md`](docs/SOUNDNESS.md) item 2.

> [!IMPORTANT]
> **Review the RISC-V semantics before using Flapjack.** The correctness
> theorem is about Flapjack's own L3-derived RISC-V model
> (`Flapjack.RiscV.L3`), not about the official RISC-V specification. Check
> that this model, and the conditions under which it agrees with Sail, fit
> your hardware and intended use. Flapjack's `main` branch tries to follow
> the original Pancake compiler's choices about RISC-V semantics. Where L3 and
> Sail differ, `main` keeps the L3 behaviour instead of changing the model to
> match Sail.
- An experimental ARMv8 (AArch64) backend follows CakeML's `arm8` target. Its
  source-to-assembly output is byte-for-byte parity-tested against the original
  Pancake compiler. It proves `encoderCorrect arm8Target` for a closed ARMv8
  machine model covering the emitted instruction subset and instantiates the
  Pancake-to-machine-code theorem there, and it also proves the L3 obligation
  `arm8EncoderCorrectL3 : encoderCorrect arm8TargetL3` over CakeML's
  `arm8_state`/`NextStateARM8` model, with `panToTargetCompileSemanticsArm8L3`
  instantiating the Pancake-to-target theorem at that configuration.
  `arm8CLIOutput_correct` connects the output of `--target=arm8` to that model; see
  [`docs/ARM8.md`](docs/ARM8.md) and [`docs/SOUNDNESS.md`](docs/SOUNDNESS.md)
  item 10.
- An x86-64 backend follows CakeML's `x64` target. Its source-to-assembly
  output is byte-for-byte parity-tested against the original Pancake compiler.
  The machine model is a closed model for the emitted instruction subset, not a
  port of CakeML's full L3 x86-64 semantics; see [`docs/X64.md`](docs/X64.md).
- Other backends, including 32-bit ARM and 32-bit x86, have not yet been ported
  to Lean.
- An experimental CakeML front end and `cake` executable compile CakeML source
  to RISC-V. The ports are bounded, and full output parity and end-to-end
  correctness remain unproved; see [parity testing](docs/PARITY-TESTING.md).

The Lean specifications and their implications still require independent review. See
[`docs/SOUNDNESS.md`](docs/SOUNDNESS.md) for limitations and
[`docs/PARITY-TESTING.md`](docs/PARITY-TESTING.md) for reference comparisons.

## Usage

Install the pinned Lean toolchain and build the library:

```sh
lake build
```

Run the executable regression suite, including the CakeML-derived RISC-V
byte goldens:

```sh
lake test
```

Compile CakeML source to RISC-V assembly with the experimental frontend:

```sh
lake exe cake --target=riscv < program.cml > program.riscv.S
```

For output comparisons, pass `--target=riscv` to both compilers. Flapjack's
`cake` defaults to RISC-V; the pinned upstream `cake` defaults to x86-64,
which this executable does not support. The tested output comparisons do not
establish equivalence for all inputs.

Both executables trust the Lean runtime; see
[Trusting the output](#trusting-the-output) before relying on what they emit.

Compile a Pancake source file through the source-facing RV64I path:

```sh
lake exe flapjack-compile program.pnk > program.riscv.S
```

The compiler also reads source from standard input:

```sh
printf 'fun 1 main() { return 7; }\n' | lake exe flapjack-compile
```

The default output (also selected by `--assembly` or `--pancake`) follows the
original Pancake/CakeML RISC-V assembly artifact boundary: runtime data and
bitmap framing, `cml_main` startup, `cake_main`, linked code-section labels,
`.byte` payloads, and `cake_codebuffer_*` markers. It is not an ELF file. For
the historical raw byte artifact, use:

```sh
lake exe flapjack-compile --hex program.pnk > program.riscv.hex
```

The MIPS32 backend has been removed; `flapjack-compile --target=mips32` reports an
unsupported-target error. `cake --target=mips` remains CakeML's own 64-bit target.

For the x86-64 target, pass `--target=x64`; the output is a GNU x86-64
assembler file in CakeML's `x64_export` frame (see [`docs/X64.md`](docs/X64.md)):

```sh
lake exe flapjack-compile --target=x64 program.pnk > program.x64.S
```

Use the parity tests, [`docs/PARITY-TESTING.md`](docs/PARITY-TESTING.md), and
[`docs/SOUNDNESS.md`](docs/SOUNDNESS.md) when interpreting comparisons with the
original compiler's output. For randomized cross-checking, the deterministic
differential fuzzer `scripts/parity-difffuzz.py` compares full artifacts
(sections, bytes, frame, acceptance) against `cake` and files every unknown
mismatch as a bead; see the differential-fuzzing section of
[`docs/PARITY-TESTING.md`](docs/PARITY-TESTING.md).

For the parser API and its current limitations, see
[`Flapjack/Parser/README.md`](Flapjack/Parser/README.md).

When porting a definition or theorem, generate the local CakeML/HOL source
index with `python3 scripts/index-hol.py`. It records declaration locations,
theory dependencies, and the CakeML commit used; see
[`docs/HOL-INDEX.md`](docs/HOL-INDEX.md). The generated `.hol-index/` directory
is gitignored.
The evolving HOL-to-Lean source layout is recorded in
[`docs/HOL-LAYOUT.md`](docs/HOL-LAYOUT.md).

## Trusting the output

### Running the compiler trusts the Lean runtime

`lake exe cake` and `lake exe flapjack-compile` run native code. Lean's kernel
checks the theorems about the compiler's definitions, but it does not check that
a particular run computed what those definitions say. When you use the output of
such a run, you also trust Lean's code generator, its runtime and the C toolchain
that built the executable.

Lean's code generator and runtime have had bugs, including
[memory corruption from a reference-counting race](https://github.com/leanprover/lean4/issues/14584),
[a use-after-free for constructors with 256 fields](https://github.com/leanprover/lean4/issues/15072)
and [a wrong result when matching on a boxed `USize`](https://github.com/leanprover/lean4/issues/16205).
Two ways to rely less on them are described below.

### Compare with the original compiler (recommended)

Compile the same source with the original CakeML compiler, which is developed in
HOL4, and check that the output is identical. The version matters: a newer
CakeML can emit different code or take different options. On x86-64 Linux,
release [v3479](https://github.com/CakeML/cakeml/releases/tag/v3479) is close to
the revision Flapjack ports, and is quick to set up:

```sh
curl -LO https://github.com/CakeML/cakeml/releases/download/v3479/cake-x64-64.tar.gz
tar xzf cake-x64-64.tar.gz
make -C cake-x64-64 cake
```

To compare with exactly the ported revision, build it with
`scripts/build-pinned-cake.sh`, as described in
[`docs/PARITY-TESTING.md`](docs/PARITY-TESTING.md).

For Pancake:

```sh
lake exe flapjack-compile program.pnk > program.riscv.S
cake-x64-64/cake --pancake --target=riscv < program.pnk > program.cake.S
cmp program.riscv.S program.cake.S
```

For CakeML:

```sh
lake exe cake --target=riscv < program.cml > program.riscv.S
cake-x64-64/cake --target=riscv < program.cml > program.cake.S
cmp program.riscv.S program.cake.S
```

`cmp` prints nothing when the files are identical. If they differ, first check
that the reference has the right version, then please report it.

A match is evidence about that one program. It is not a proof, and a bug present
in both compilers would not show up.

### Compile in the Lean kernel

You can instead have the kernel check the compiled bytes, so that you do not have
to trust a native run of the Flapjack compiler. You still trust Lean's kernel and
the `lean` binary that runs it, which is itself native code on the same runtime.
State that the compiler definition applied to your program equals a literal list
of bytes, and prove it by evaluation.

First, let native code propose the program's syntax tree and its bytes. After
`lake build`, save this as `Propose.lean` and run `lake env lean Propose.lean`:

```lean
import Flapjack.RiscV.NativeSource
open Flapjack

def source := "fun 1 main() { return 7; }"

#eval IO.println (repr (Parser.parseTopDecs (fun v => BitVec.ofInt 64 v) source))
#eval IO.println (repr (((RiscV.NativeSource.compile source).toOption.bind
  (·.artifact)).map fun artifact => artifact.1.map BitVec.toNat))
```

Then paste both into a theorem, replacing `[179, 224, …]` with all the bytes
printed above:

```lean
import Flapjack.RiscV.NativeSource
open Flapjack

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 10000000

-- Evaluate this pass through its executable version, which is proved equal.
attribute [local cbv_eval ←] compileProgHOLExactExecutable_eq

def program : List (Decl (BitVec 64)) :=
  [.function { name := "main", inline := false, exported := false, params := [],
               body := .return (.const 7), returnShape := .one }]

theorem program_compiles :
    (RiscV.NativeSource.compileDeclarations program).map (fun artifact => artifact.1) =
      some ([179, 224, …] : List (BitVec 8)) := by
  decide_cbv

#print axioms program_compiles
```

Save it as `Program.lean` and run `lake env lean Program.lean`. The last command
should list only `propext`, `Classical.choice` and `Quot.sound`. Do not use
`native_decide`: it trusts a native run of the compiler again. A wrong byte makes
the proof fail, so the first step does not have to be trusted.

Things to know before relying on this:

- **It is slow.** On one machine, this program (1,012 bytes) took 21 seconds and
  5.4 GB of memory. A program with two functions, a loop and an FFI call (1,256
  bytes) took 61 seconds and 10 GB.
- **It starts from the syntax tree, not the source text.** You still trust the
  parser, or have to read the tree. The static checks and the assembly file
  around the bytes are not covered either.
- **It leaves out the backend guards.** `flapjack-compile` also rejects programs
  containing operations the backend would silently drop or instructions it cannot
  encode. `compileDeclarations` has no such guards, so the theorem does not show
  that `flapjack-compile` accepts the program. When it does, the results agree
  (`compileProgAsmFastChecked_ok_agrees`).
- **It is not a correctness proof by itself.** It says what the compiler
  produces. To conclude anything about execution, combine it with the correctness
  theorem and prove that theorem's premises for your program and machine. That
  theorem also needs the bitmaps and the final configuration, which
  `artifact.1` drops, so prove the equation for the whole result.
- **It covers the Pancake compiler.** We have not tried it with the CakeML
  front end.

[init-e](https://github.com/flamingoponderado/init-e) applies this approach to a
large Pancake program. Evaluating a program of that size in one step is not
practical, so it proves each compiler stage separately, often function by
function, and composes the results.
[`ArtifactFacts.lean`](https://github.com/flamingoponderado/init-e/blob/6a33cd05291fad613086df258825496a3ba32660/submission/InitECandidate/Proofs/ArtifactFacts.lean)
states the final equation, and its
[performance notes](https://github.com/flamingoponderado/init-e/blob/6a33cd05291fad613086df258825496a3ba32660/docs/PROOF-PERFORMANCE.md)
record what was tried. init-e uses an older Flapjack branch, so its helper lemmas
may not apply to `main` unchanged, and its README reports that its full
certificate is not yet verified end to end.

## Port in progress

The RISC-V compiler port and its correctness proof
are still in progress. [GitHub issues](https://github.com/pirapira/flapjack/issues)
track work and claims; [`PLAN.md`](PLAN.md) gives the staged direction.
[`docs/SOUNDNESS.md`](docs/SOUNDNESS.md) describes limitations, external
assumptions, and out-of-scope gaps.
Start with the porting and verification rules in [`AGENTS.md`](AGENTS.md).

Work bottom-up from a desired theorem through its HOL dependencies: port small
definitions and supporting lemmas first. Use `@[hol ...]` tags and
`scripts/check-hol-refs.py --mapping` to locate existing work. Run
`python3 scripts/next-hol-port.py --file cakeml/pancake/FILE.sml` to list
untagged candidates in a script; `--goal HOL_NAME` limits the list to earlier
declarations, and `--kind Theorem` includes theorem candidates. Check the
source, Lean analogues, and issue claims before choosing a target: tags are
navigation aids, not evidence of equivalence or of a missing port.

## Acknowledgements

Flapjack was started with the support of [zkSecurity](https://zksecurity.xyz)
and the [Ethereum Foundation](https://ethereum.foundation).
