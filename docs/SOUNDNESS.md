# Soundness status

This list is not exhaustive. Items are added occasionally as they
are noted down rather than as a complete inventory of every open question.

Flapjack is an in-progress Lean 4 port of the CakeML Pancake compiler. This
document records what the current repository does and does not establish. It
is deliberately conservative: a theorem that elaborates and a compiler path
that runs are not, by themselves, evidence that the port is equivalent to the
HOL development or ready for production use.

## Scope

The intended target is Pancake source compiled to RISC-V. An experimental second
backend compiles to MIPS32 (little-endian MIPS32r2) for the Ziren zkVM; item 9
describes its separate trust base. An experimental x86-64 backend targets the CakeML x64 assembly; item 11 describes its trust base. Other backends are out of scope. The CakeML checkout in `cakeml` is the reference for
the ASTs, pass ordering, semantics, compiler, and correctness theorem. The
current source-facing command is documented in the repository README and is
implemented by `Flapjack.CompileMain`.

## What is currently checked

- Lean checks the definitions and proof terms that are present in the tree.
- The repository builds with `lake build Flapjack.lean`.
- `lake test` runs executable regression tests for selected parser, lowering,
  linked-image, and RISC-V encoding cases.
- Selected pass-local theorems cover small source, allocation, Stack, and
  RISC-V fragments. Their statements have not received an independent
  correspondence review against HOL.
- The source-facing compiler reports parse, static-check, entry-point, and
  lowering failures instead of silently treating every unsupported construct as
  compiled code. The default CLI artifact is Pancake-compatible RISC-V
  assembly; `--hex` is an explicitly named compatibility mode for the historical
  raw byte line.

These checks establish useful local properties of the covered fragments. They
do not establish whole-compiler equivalence.

## HOL-to-Lean trust boundary

Similarity to HOL artifacts does not establish equivalence. HOL-to-Lean
equivalence proofs are out of scope; `@[hol]` tags record reviewed provenance,
not equivalence certificates. Lean proofs establish results only about the
Lean definitions in their statements. Those definitions, statements, and their
implications must be evaluated independently of the HOL artifacts; HOL's
assurance does not automatically transfer to Flapjack.

The translation of HOL's choice operators is also an external assumption.
`holOptionSome` and `buildLprefixLub` use Lean's classical choice; in particular,
no cross-language agreement is established for choices on non-chain prefix
families. These already-present definitions do not add a new Lean trust root,
but kernel-checked wrapper theorems do not resolve this translation assumption.

## Explicit limitations

The following are open review or verification obligations:

1. The source-to-RISC-V theorem chain and its connection to the default compiler
   have been ported. Their statements, assumptions, and implications still
   require independent review.
2. The RISC-V semantics in Flapjack differ from the authoritative Sail RISC-V
   model. Users should review Flapjack's RISC-V semantics
   (`Flapjack.RiscV.L3`, a port of the HOL4 L3 RISC-V model) before relying
   on the compiler. The correctness theorem is stated against that model
   through `riscvNext`, not against Sail. Flapjack's `main` branch tries to
   follow the original Pancake compiler's choices about RISC-V semantics,
   including its use of the L3 model. Where L3 and Sail differ, `main` keeps
   the L3 behaviour instead of changing the model to match Sail.

   The separate project
   [flapjack-riscv-check](https://github.com/flamingoponderado/flapjack-riscv-check)
   (at commit `20c1d8e`, which pins Flapjack `0496e86c3`) compares the two
   models in Lean against `LeanRV64D`, the Lean extraction of the Sail model.

   That project proves a simulation from L3 steps to Sail steps (`step_sim`
   and `run_sim`). The simulation holds only under the following
   restrictions. Outside them, the models are known to diverge or have not
   been compared:

   - **Instructions.** It covers only the 37 instructions that `riscvEnc`
     emits: LUI, AUIPC, ADDI, ORI, XORI, ANDI, ADD, SUB, AND, OR, XOR, SLTU,
     SLLI, SRLI, SRAI, SLL, SRL, SRA, DIV, MUL, MULHU, LD, LWU, LHU, LBU, SD,
     SW, SH, SB, BEQ, BNE, BLT, BGE, BLTU, BGEU, JAL and JALR.
   - **Hint encodings.** Sail decodes `ADD x0, x0, x2..x5` as a Zihintntl
     `NTL` hint. It decodes `ORI x0, rs1, imm` with `imm[4:0] ∈ {0,1,3}` as a
     Zicbop prefetch, which probes PMA/PMP. L3 decodes both as ordinary ALU
     operations writing `x0`. These encodings are excluded.
   - **Misaligned loads and stores.** L3 performs them. Sail traps or splits
     them depending on the PMA region. All accesses are assumed aligned.
   - **Memory.** L3's `MEM8` is total. Sail's memory is a partial map with
     PMA regions and MMIO windows (CLINT, signature, HTIF). Fetches, loads
     and stores must lie in a suitable RAM region, miss the MMIO windows,
     and stay within the related memory domain.
   - **Sail configuration.** The following are fixed as invariants:
     - machine mode with `mstatus.MPRV = 0`;
     - pointer masking off and every PMP entry OFF;
     - `misa.C = misa.M = 1`;
     - `mseccfg.MLPE = 0` and `elp = 0` (otherwise Sail's JALR updates
       Zicfilp landing-pad state, which L3 does not model);
     - `mstatus.MIE = 0`, so there are no interrupts;
     - a 4-aligned PC.
   - **Not compared.** Floating point is not compared, because every Sail
     floating-point primitive is an uninterpreted `axiom`. Also not compared:
     CSRs, traps, privilege changes and virtual memory (L3 follows the old
     privileged spec 1.7), atomics, and RV64IM instructions outside the set
     above. The cycle and instret counters are not related.

   The compiler correctness theorem has not been transferred to Sail. That
   needs a Sail-based machine configuration and a proof that every execution
   of compiled code meets the side conditions above. The code must be
   hint-free encodings of the covered instructions, every access must be
   aligned plain RAM in the related domain, and the PC must stay 4-aligned.
   Neither has been done. The comparison is also not a proof that L3 and
   Sail are equivalent: only the L3-to-Sail direction is proved, and only on
   the restricted fragment.
3. Compiler behavior has not been tested extensively against the original
   Pancake compiler. The executable parity suite and differential fuzzer cover
   only a small corpus and do not establish equivalence for arbitrary input.
   This limitation applies to internal and intermediate regression tests as
   well: a test that compares two Lean definitions is not evidence of Pancake
   equivalence. New porting tests must use an original CakeML executable run
   or an original HOL EVAL/probe, and record the exact source definition,
   fixture, comparison boundary, and regeneration command.
4. The compiler does not yet cover every Pancake construct or emit the same
   complete runtime/ELF artifacts as CakeML. The current command emits a
   Pancake-compatible RISC-V assembly, including M-extension multiplication and division;
   `--hex` is the raw-byte compatibility view.
5. The ported correctness results retain explicit source, machine, installation,
   FFI, and resource premises. They do not establish correctness of every driver
   mode, parser behavior, runtime installation, or configuration.
   The theorem concerns `parsed.map declToHOL`: the parser and `declToHOL`
   are trusted. It requires a `main` function and source premises such as
   `good_code` and distinct parameters; compilation does not check all these
   premises. No witness establishes that the machine, memory-layout and
   `panInstalled` premises are jointly satisfiable, so vacuity remains a risk.
   Assembly rendering and startup code are also trusted: the output theorem
   identifies a rendering of the compiled tuple, but does not prove that the
   assembly frame emits those bytes or establishes installation. Only `--hex`
   directly renders `hexBytes bytes`.
6. Passing `lake build`, `lake test`, or CI proves only the checked repository
   state and selected regressions. It does not review the mathematical
   adequacy of the specifications or prove untested source programs compile
   identically to CakeML.
8. HOL's floating-point library specifies rounding over real numbers. The
   current Lean binary64 arithmetic rendering uses `Rat` for finite float
   values and rational operation inputs. Lean proves its computable
   round-to-nearest-even algorithm agrees with the Lean choice-based
   specification for every rational input, but the correspondence between
   that rational rendering and HOL's real-number specification is a
   source-reviewed external assumption, not a kernel-checked cross-prover
   theorem. The value-component theorems do not establish flag equivalence;
   NaN payload choice remains unspecified. HOL `real_to_float` and
   `real_to_fp64` accept arbitrary reals. The executed path renders them
   only for rational inputs (`holRealToFloat`, `holRealToFp64`); the
   general-real `real_to_float` over Mathlib `ℝ` is `holRealToFloatR`, and
   `holRealToFloatR_ratCast` proves that at every rational argument it equals
   the executed `holRealToFloat` (likewise `round`, `float_round` and
   `float_round_with_flags`, in `Flapjack/Misc/BinaryIeeeSqrt/RealCarrier.lean`).
   The one wordSem
   use, `int_to_fp64`, applies them to integers, which are in scope. The
   WordSem and StackSem `FPSqrt`/`FPToInt`/`FPFromInt` instruction clauses
   are proved equal, with no premise, to the same clauses over the tagged
   Mathlib-real `fp64_sqrt`, `fp64_to_int` and `real_to_fp64` ports
   (`WordSem/Inst/RealSqrtAgreement.lean`, `WordSem/Inst/RealConvertAgreement.lean`,
   `StackSem/FpRegisterInstructions/RealAgreement.lean`). Likewise the executed
   `float_add`/`float_sub`/`float_mul`/`float_div`/`float_mul_add`/`float_compare`
   and their generated fp64 lifts and comparisons are proved equal, for every mode
   and input, to literal Mathlib-real transcriptions
   (`Misc/BinaryIeeeArith/RealCarrier.lean`, `Misc/MachineIeee/ArithReal.lean`), so
   no executed binary64 operation relies on an unproved `Rat`-versus-real step; the
   reading of Mathlib `ℝ` as HOL `real` remains the standard carrier assumption.
   Irrational square-root rounding
   is not covered by these rational-input theorems, and is handled
   separately below.

   `float_sqrt` rounds the real `sqrt r` of a nonnegative rational `r`.
   `Flapjack/Misc/BinaryIeeeSqrt.lean` replaces each HOL comparison against
   `s = sqrt r` with an exact rational criterion:
   - `s ≤ q` iff `0 ≤ q ∧ r ≤ q²`;
   - `s < q` iff `0 < q ∧ r < q²`;
   - `q ≤ s` iff `q ≤ 0 ∨ q² ≤ r`;
   - `q < s` iff `q < 0 ∨ q² < r`;
   - `q = s` iff `0 ≤ q ∧ q² = r`;
   - `|A − s| ≤ |B − s|` iff `A = B`, or `A < B ∧ s ≤ (A+B)/2`, or
     `B < A ∧ (A+B)/2 ≤ s`;
   - `|s| = s`.

   `Misc/BinaryIeeeSqrt/RealAgreement.lean` now kernel-checks the rational-cut
   comparisons against Mathlib's `Real.sqrt`, including distance comparisons,
   and `Misc/BinaryIeeeSqrt/RealCarrier.lean` (with `Misc/MachineIeee/SqrtReal.lean`
   for `fp64_sqrt`) kernel-checks that the executed
   cut `float_sqrt`/`fp64_sqrt` equal literal transcriptions of HOL `round`,
   `float_round`, `float_round_with_flags` and `float_sqrt` over Mathlib `ℝ`
   (with `Real.sqrt`, HOL `abs` and all flag tests kept), for every rounding
   mode and input.
   The agreement of that Lean real specification with HOL's
   real specification remains an external assurance assumption. The fixed
   binary64 `holFp64SqrtR` wrapper has a source-reviewed `@[hol]` tag with
   the conservative IEEE real-representation qualifier; the generic
   zero-width-capable real helpers remain untagged. Consumer agreement proofs
   cover the actual unary evaluator and native WordSem sqrt instruction,
   including missing-register failure. These kernel equalities remove the
   cut-comparison proof gap without proving cross-assistant real equivalence. Lean proves that the
   computable binary64 sqrt equals the cut specification for every rational
   `r ≥ 0` (`holFloatRoundSqrt_rte_fp64`).

   HOL's rounding specification (`float_round_with_flags`, `float_round`,
   `round`, `closest_such`, `is_closest`, `threshold`) inspects its real
   argument only through order, equality and absolute-difference comparisons
   with rationals, including the flag computations, and its rounded value does
   not depend on HOL's choice operator. So the rational and rational-cut
   renderings are a representation of HOL's reals rather than a different
   specification. Every tagged declaration that uses them directly carries
   the `(reals_as_rational_cuts)` qualifier (AGENTS.md): the wordSem
   `inst_def` and the `fpSem` `fp_uop_comp_def`, `fp_bop_comp_def`,
   `fpfma_def`, `fp_cmp_comp_def` and `fp_cmp_def` renderings.
   Declarations stated over those, such as the wordSem `evaluate_def` and
   its theorems, record the inherited assumption in the theorem map
   (`inherits_reals_as_rational_cuts`, checked against a constant-closure
   export). That marker propagates the assumption only; it does not review
   the untagged definitions on the path. The qualifier is a reviewed
   representation, not an equivalence theorem, and does not remove the
   external assumption stated above.

   Every real value these renderings reach is rational except `sqrt r`:
   finite comparisons, the sum, difference, product and nonzero quotient of
   two float values, the fused `x * y + z`, `float_to_int`'s floor, ceiling
   and comparison with `1/2`, and `int_to_fp64` of an integer. Subnormal
   values are dyadic rationals, signed zeros and infinities are decided by
   sign bits and case splits without reals, the value-level `fp64_*`
   operations discard the flags, and no transcendental function is reached.
   NaN results are HOL's choice `float_some_qnan`, rendered by
   `Classical.epsilon` over the same predicate; their payload is unspecified
   in both systems, and this choice rendering is not covered by the
   qualifier.

9. The MIPS32 (Ziren) backend has a different machine model and no HOL original.
   - **Machine model.** Its correctness theorem
     (`panToTargetCompileSemanticsMips32` and the CLI corollary
     `mips32CLIOutput_correct`) is stated against `mips32Next`. That function
     fetches each instruction word from machine memory and runs it with Ziren's
     `ZirenDet.Isa.decode`/`exec`, a Lake dependency pinned to Ziren commit
     `e08a982`. A branch is run together with its delay slot, as in CakeML's
     MIPS64 `mips_next`.
   - **What Ziren's model is.** Ziren checks `ZirenDet.Isa` against QEMU oracle
     vectors and its executor's decoder; it is not a proof. Ziren's own
     `Isa.run` fetches from a separate program image rather than from memory.
     Whether the model agrees with Ziren's executor and circuits is outside
     Flapjack.
   - **Known model gaps.** At the pinned commit, the model has:
     - no `SYSCALL`, `MOD` or `MODU`;
     - no alignment faults;
     - a default result, not an error, for division by zero;
     - an always-successful `SC`;
     - `J`/`JAL` targets computed from the `pc` region bits.

     The backend emits none of `SYSCALL`, `MOD`, `J`, `JAL` or `SC`. Under the
     theorem's premises it makes only aligned accesses and only divides by
     nonzero values, because the asm semantics asserts both.
   - **Halts and FFI calls.** As for RISC-V, these are handled at addresses
     outside the code by the machine semantics and its interference oracle. The
     FFI stubs, startup code and any mapping of FFI calls to Ziren syscalls are
     trusted and unverified.
   - **What is proved.** `mips32_encoder_correct` (CakeML's `encoder_correct`
     for this target) is kernel-checked using only the standard axioms
     `propext`, `Classical.choice` and `Quot.sound`.
   - **No HOL original.** The encoder, target, configuration and proofs are
     Flapjack-specific and untagged. CakeML's MIPS target is MIPS64 big-endian
     over the L3 model. The backend configuration also departs from HOL's
     `mips_backend_config`: it is little-endian and uses CakeML's 32-bit data
     layout. Only `mips_names` is reused unchanged.
   - **Testing.** The emitted instruction encodings are checked against
     `llvm-mc`. Compiled programs are run end to end on Ziren's model with
     simulated FFI calls. Nothing is compared with Ziren's Rust executor or the
     original Pancake compiler, which has no MIPS32 target.

10. The ARMv8 (AArch64) backend proves a closed-subset machine theorem and,
    separately, CakeML's L3 encoder-correctness obligation; the closed model is
    not an L3 port, and the executed configuration is not yet proved identical
    to the L3 one.
    - **What is checked.** `flapjack-compile --target=arm8` emits the same GNU
      AArch64 assembly as `cake --pancake --target=arm8` for the checked-in
      corpus in `scripts/arm8/parity/`, including the code bytes, frame and
      `makesym` symbol lines. During development the comparison covered all 244
      standalone Pancake programs embedded in `cakeml/pancake/**/*.sml`.
      In addition, `Flapjack/Compiler/Encoders/Arm8/Machine/Complete.lean`
      proves `encoderCorrect arm8Target` for a closed ARMv8 model that covers
      the instruction forms `arm8_ast` emits, and
      `Flapjack/Pancake/Proofs/PanToTarget/Arm8Instance.lean` instantiates the
      Pancake-to-machine-code theorem at that model with no encoder premise.
      The L3 `arm8_state` carrier and the model's datatype carriers
      (`instruction`, `LoadStore`, `Data`, `System`, etc.), CakeML's
      `arm8_proj` and `arm8_ok` are ported in
      `Flapjack/Compiler/Encoders/Arm8/L3/`, and `arm8Ok_of_closed` proves
      that the closed model's validity implies the L3 validity gate under the
      L3-only privilege, control-register and exception hypotheses.
    - **What is not checked.** The closed model is not CakeML's full L3 ARMv8
      semantics.  The decoder is a permissive recognizer and can also accept
      non-emitted AArch64 words with closed-model (not L3) semantics; only
      emitted forms have inversion and simulation proofs.  In particular it can
      accept sign-extending loads but executes them as zero-extending (the
      emitted loads are all zero-extending), and it treats `r31` as XZR in every
      operand position rather than as the context-dependent stack pointer.
      The emitted subset passes `r31` only in slots where AArch64 defines ZR
      (ORR-immediate and ORR-shifted `Rn`, MADD/MSUB `Ra`, ADC `Rm`, CSINC
      `Rn`/`Rm`, CMP `Rd`, TST/ANDS-shifted `Rd`, SUBS-shifted `Rd`, and
      ANDS-immediate `Rd`); the ANDS-immediate case relies on `setflags = true`,
      since the non-flag-setting logical-immediate slot means SP.  That per-slot
      AArch64 fact is an external assumption, not checked by the model.  Unknown
      instruction words set `failed`.  The L3 carriers, projection, validity gate,
      target record, configuration, lowering and transition-definition closure
      are ported: `L3/Support.lean` supplies the
      bitstring/FCP/list/set/word/integer helpers, `L3/Defs.lean` renders the
      129 definitions reachable from `NextStateARM8` (118 tagged: 67
      `reviewed_exact` and 51 `reviewed_words_as_type_indexed_bitvec`),
      `L3/Target.lean` has `arm8_next`, `L3/Ast.lean`
      the lowering `arm8_ast`/`arm8_enc`, `L3/Configuration.lean` the exact
      `arm8_config` and `arm8ConfigL3_encOk`, and `L3/Target/State.lean` the
      `arm8TargetL3` record.  `L3/CorrectnessEncoding/` proves all 64
      per-constructor cases of `encoder_correct` and the assembling
      `arm8EncoderCorrectL3 : encoderCorrect arm8TargetL3`, together with
      `arm8TargetL3_targetOk`; those 66 declarations and the target,
      configuration and lowering definitions are `reviewed_exact`.  The
      encoder-correctness theorem therefore applies to the L3 target directly,
      with no added hypothesis, and needs no closed-model-to-L3 transition
      refinement: it is stated over `NextStateARM8` from the start.  The
      `Defs.lean` renderings those statements unfold to were compared
      declaration-by-declaration with the pinned HOL definitions and are
      reviewed (`reviewed_exact` or `reviewed_words_as_type_indexed_bitvec`);
      `scripts/l3/check-renderings.py` also drift-checks them
      against the committed `scripts/l3/arm8_defs.sexp.gz` export (with two
      documented handwritten exceptions).  The review is a declaration-level
      source comparison, not a formal cross-prover equivalence proof, and the
      only out-of-range extensions are the documented `HD []` and `num2...`
      totalizations, which do not affect the emitted subset.  The 51
      `reviewed_words_as_type_indexed_bitvec` rows record the standard
      translation of HOL's type-indexed word dimension to `BitVec <width>` with
      `[NeZero <width>]`.  Every declaration
      whose constant closure reaches the FP renderings
      inherits the item 8 real-rendering assumption.  There is no proof about
      arbitrary ARMv8 code, and nothing shows that the model agrees with real
      AArch64 hardware.  The two encoders are proved to agree, not merely
      parity-tested: `arm8Enc_eq` (`L3/Executable/Composition.lean`, landed with
      #1357) states `Arm8.arm8Enc a = arm8Enc a` for every `HolAsm 64`, not only
      the emitted subset, and `validImmediate_eq`
      (`L3/Executable/ConfigurationBridge.lean`) states the computable
      `validImmediate` equal to the L3 `arm8ValidImmediate`.  The executed
      encoder therefore emits exactly the L3 encoder's bytes and makes the same
      immediate decisions; a divergence between the two encoders would be caught
      by these theorems, not only by compiler-output parity.  What remains is
      configuration-level and structural, not encoder-level: no theorem yet
      identifies the executed computable `arm8Config` with `arm8ConfigL3` (the
      two non-literal fields are exactly the ones the equalities above cover, and
      the other fourteen are identical literal values), and the closed model is
      still in the tree.  Both are tracked in #1270; until that step lands the
      trusted compiler claim rests on the closed model plus the parity evidence.
    - **Proof port status.** The structural length lemmas at the start of
      `arm8_targetProofScript.sml`, the word64 conjunct of
      `Decode_EncodeBitMask`, `mul_long`, and the length half of
      `arm8_encoding` are ported.  `L3/Support.lean` supplies the bitstring/FCP
      helpers the remaining ones need (`holRotate`, `holShiftr`, `holShiftl`,
      `holField`, `holTestbit`, `holV2w`, `holBitwise`, `holReplicate`), and
      `arm8LsrMaskIdentity`/`arm8LslMaskIdentity` restate HOL's `lsr`/`lsl`
      identities (tagged, `reviewed_exact`); `asr_mask` remains
      untagged Flapjack infrastructure because HOL's `asr2` is a statement about
      the mask value rather than a shift identity.  `arm8EncoderCorrectL3`
      proves the L3 `encoder_correct arm8_target` obligation; the closed-model
      `encoderCorrect arm8Target` theorem remains a closed-subset analogue.

11. The x86-64 backend emits byte-identical machine code to the original
    CakeML x64 target, and its correctness theorem is proved against a closed
    model of the emitted instruction subset, not CakeML's L3 x86-64 semantics.
    - **What is checked.** `flapjack-compile --target=x64` emits exactly the
      same code bytes as `cake --pancake --target=x64` for the checked-in
      corpus in `scripts/x64/parity/` (24 fixtures), for 1500 differentially
      fuzzed programs, and for the 244 standalone Pancake programs embedded in
      `cakeml/pancake/**/*.sml`, of which 87 are accepted by the original
      compiler and therefore actually compared. `scripts/x64/check-parity.py` exits 0 against
      the original `cake` binary, and the executed `flapjack-compile
      --target=x64` reproduces every checked-in fixture. `Flapjack/Compiler/
      Encoders/X64/Machine/` defines a closed machine model for the emitted
      instruction forms; `TargetProof.lean` proves `encOk x64Config` and
      `targetOk x64Target`, the decoder inverses are complete for the emitted
      subset, and `Machine/Complete.lean` proves `x64EncoderCorrect :
      encoderCorrect x64Target` from `targetOk` and all 42 instruction cases.
      `Pancake/Proofs/PanToTarget/X64Instance.lean` instantiates
      `panToTargetCompileSemantics` at the closed model with `backendConfigOk`
      and the machine-config facts discharged, and
      `X64NativeCLICorrect.lean`'s `x64CLIOutput_correct` connects every
      successful `flapjack-compile --target=x64` run to the Pancake semantics
      of the parsed declarations under the original non-configuration
      premises. These theorems use no native computation: their axiom
      footprint is exactly `propext`, `Classical.choice`, `Quot.sound`.
    - **What is not checked.** The closed model is not CakeML's full L3
      x86-64 semantics: `x64EncoderCorrect` is Flapjack's closed-subset
      analogue of HOL's per-target theorem, not a port of it, so the model's
      faithfulness to real x86-64 execution remains an external assumption; the
      parity evidence above does not establish it, because it compares emitted
      bytes rather than model execution. Flags are modelled per
      emitted instruction rather than by an L3 `Run` port, `div` failure is
      approximated, and SSE `min`/`max` are
      approximated; floating-point results use `holFp64*` and therefore agree
      with the source semantics by construction, not by a model refinement.
      Unknown instruction words set `failed`. The parity evidence compares
      emitted assembly and bytes only: it does not run the closed model against
      CakeML's L3 `NextStateX64` or against hardware, so it cannot establish a
      semantic connection between them. `Flapjack/Test/X64Hardware.lean` compares
      the integer instructions of the model with the processor on examples, which
      is a test and not a proof. `docs/X64.md` ("What the machine model says about a
      processor") lists what it found, what was corrected, and what is not compared. No refinement relation from the closed
      model to the L3 model is proved or claimed, and `x64EncoderCorrect` is a
      theorem about the closed model alone. CakeML's L3 x86-64 model
      (`HOL/examples/l3-machine-code/x64/model/x64Script.sml`) — its
      `NextStateX64` transition, the `x64_ok` MXCSR and exception validity
      condition, and the full instruction semantics — is not ported, so this is
      not the HOL `x64_encoder_correct` theorem. No `@[hol]` tag is claimed for
      any declaration in the machine model, and no `reviewed_*` row for it is
      present in `docs/HOL-THEOREM-MAP.json`.
    - **Forms that CakeML does not emit.** The model also has `cmp byte
      [base+disp], imm8`, `cmp reg, qword [base+disp]`, `cmp qword
      [base+disp], reg` and `mov qword [base+disp], imm32`, 32-bit loads and
      stores and `lea` with the address `[base+index*scale+disp]`, and `lea`
      with `[base+disp]`. Their clauses in
      `decode` and `execInsn` follow the Intel manual and are trusted like the
      rest of the model. `docs/X64.md` lists what the clauses say and what they
      leave out.

## Stack bounds and liveness

Compiler correctness does not unconditionally preserve source liveness on a
finite-memory RISC-V machine. HOL's `pan_to_target_compile_semantics`
(`cakeml/pancake/proofs/pan_to_targetProofScript.sml`) gives a precise
source-behavior guarantee only when the statically computed `stack_max` is
known and strictly below the available stack limit. `compile_prog_max` computes
that bound from frame sizes and the call graph; an unknown bound (`NONE`)
does not satisfy the condition.

Otherwise, the theorem uses `extend_with_resource_limit'`: the target may
terminate with `Resource_limit_hit` after a prefix of the source's I/O trace,
even when the source would continue or terminate normally. In particular,
recursive Pancake programs whose stack usage cannot be statically bounded can
exhaust the target stack. The theorem is therefore not an exact liveness or
complete-trace preservation guarantee for such programs; it permits RISC-V
resource exhaustion. Recursion alone is not a proof of exhaustion, and a known
bound must also fit the configured stack. A faithful Lean port must retain
this distinction, not silently strengthen the theorem to exclude out-of-memory
behavior. The assembled theorem retains this resource-limit condition.

## Trust and reproducibility notes

The Lean kernel checks elaborated theorem statements and proof terms.
Elaboration adds implicit arguments, inferred types, and resolved notation
not explicit in the source; the resulting statement may differ from what
the author intended. Some existing concrete
regressions use `native_decide`; their locations are audited by
`scripts/check-native-decide.sh` and the allowlist. This is a repository
engineering policy and should not be confused with an independent review of
the theorem statements or a proof of semantic equivalence to HOL.

## The correctness theorem cannot be summarized faithfully

The compiler correctness theorem is the top-level source-to-target result. Its
statement is large by construction: it names every definition the result
recursively depends on — the parser, lowering, the abstract CakeML semantics,
each compiler pass, the RISC-V machine semantics, the assembly rendering, and
the machine, memory-layout, and resource premises. Reading the statement
therefore means following every one of those definitions; the statement is not
a short claim but the whole ported development written out.

No natural-language summary of the theorem is accurate. Every paraphrase,
including the ones in this document and in commit messages, issue trackers, and
beads, omits or simplifies something the kernel actually checks, and can mislead
a reader who trusts the prose instead of the statement. Treat such summaries as
pointers to the theorem, never as the theorem itself.

To know what Flapjack actually proves, read the Lean statement and confirm that
the kernel checks it. `lake build` and `lake test` show only that a statement
elaborates and its proof term type-checks; neither reviews whether the
elaborated statement is the result its author intended, whether it matches the
HOL original, or whether the statement is what the reader wants. See
"Trust and reproducibility notes" for how elaboration can expand the written
statement beyond what the author typed.

## Required next evidence for a stronger claim

Before describing Flapjack as a Pancake-equivalent compiler, the project needs
all of the following:

- an independently reviewed mapping of each ported theorem statement to its
  HOL counterpart;
- transfer of the compiler correctness theorem to the Sail RISC-V model. The
  L3-to-Sail step and run simulation for the backend's instructions exists
  (item 2). What remains is a Sail-based machine configuration and a proof
  that compiled code meets the simulation's side conditions: hint-free
  encodings, aligned plain-RAM accesses, and a 4-aligned PC;
- differential tests over a substantially representative Pancake corpus,
  comparing parse results, intermediate programs, and final artifacts with
  documented name/label normalization;
- validation of the ported source-to-RISC-V theorem's assumptions, and proofs
  connecting assembly rendering and runtime installation to its premises; and
- explicit coverage/error behavior for every remaining unsupported construct.
