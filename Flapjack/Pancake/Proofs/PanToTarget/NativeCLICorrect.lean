module

public import Flapjack.Pancake.Proofs.PanToTarget.NativeSourceCorrect
public import Flapjack.Pancake.Proofs.PanToTarget.SourcePremises
public import Flapjack.RiscV.NativeCLIAdapter

@[expose] public section


/-!
# Correctness of the default `flapjack-compile` output

The default `flapjack-compile` route prints `RiscV.NativeCLI.output format source`: the
rendering of the artifact of `RiscV.NativeSource.compile source`. This module states, for
every successful run, that the printed text is the rendering of a compiled tuple whose bytes,
bitmaps and configuration, together with its logical stack bound, satisfy the concrete
RISC-V correctness theorem for the parsed program. Untagged Flapjack theorem; HOL has no Pancake driver theorem.
-/

namespace Flapjack.Pancake.Proofs.PanToTarget

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend
open Flapjack.Compiler.Backend.BackendProof Flapjack.Basis.Pure.MlString
open Flapjack.Pancake.PanLang Flapjack.SemanticsPropsHOL
open Flapjack.Compiler.Backend.RiscVConfig Flapjack.Compiler.Encoders.RiscV.Target

/-- The concrete RISC-V correctness of a native driver run `out` on the parsed program
`parsed`: the conclusion of `nativeSourceCompile_correct`, for every machine configuration,
state and the original non-configuration premises, with `panInstalledWords` for
`panInstalled`. -/
def NativeRiscVCorrectness (parsed : List (Decl (BitVec 64)))
    (out : RiscV.NativeSource.Output) : Prop :=
  ∀ {σ : Type} (mc : MachineConfig 64 RiscV.L3.riscv_state RiscVProjection)
    (bytes : List (BitVec 8)) (bitmaps : List (BitVec 64))
    (c' : Backend.Config) (stack_max : Option Nat) (s : PanSemStateFiniteExact 64 σ)
    (ms : RiscV.L3.riscv_state) (globals_size heap_len : Nat) (adj_ptr2 adj_ptr4 : BitVec 64)
    (ffi : HolFfiState σ) (cbspace data_sp : Nat) (start : MlS),
    isRiscvMachineConfig mc →
    (∃ fi : FunDeclHOL 64, .function fi ∈ parsed.map declToHOL ∧ fi.name = ofString "main") →
    out.artifact = some (bytes, bitmaps, c') ∧
    stack_max = nativeSourceLogicalBound out ∧
    pancakeGoodCodeHOL out.declarations = true ∧
    distinctParamsHOL (functionsHOL out.declarations) ∧
    ((functionsHOL out.declarations).map Prod.fst).Nodup ∧
    s.code = HolFiniteMapExact.empty ∧
    s.locals = HolFiniteMapExact.empty ∧
    s.globals = HolFiniteMapExact.empty ∧
    sizeOfEidsHOL out.declarations < 2 ^ 64 ∧
    s.eshapes = HolFiniteMapExact.empty ∧
    (0 : BitVec 64) < mc.target.getReg ms mc.lenReg ∧
    globals_size =
      (let dec_shs := decShapesHOL out.declarations
       let struct_ctxt := decsStcnamesHOLExact (width := 64) [] out.declarations
       (dec_shs.map (sizeOfShapeWithContextHOL (holThe struct_ctxt))).sum) ∧
    mc.target.getReg ms mc.lenReg < mc.target.getReg ms mc.ptr2Reg ∧
    mc.target.getReg ms mc.lenReg = s.baseAddr ∧
    globalsAllocatableHOL s out.declarations ∧
    heap_len = (mc.target.getReg ms mc.ptr2Reg + -1 * s.baseAddr).toNat / (64 / 8) ∧
    s.topAddr = s.baseAddr + (wordSemBytesInWord : BitVec 64) * BitVec.ofNat 64 heap_len -
      BitVec.ofNat 64 (globals_size * 64 / 8) ∧
    globals_size ≤ heap_len ∧
    s.memaddrs = StackRemove.addresses (mc.target.getReg ms mc.lenReg) (heap_len - globals_size) ∧
    holAligned (wordShiftAmount 64 + 1)
      (mc.target.getReg ms mc.ptr2Reg + -1 * mc.target.getReg ms mc.lenReg) = true ∧
    adj_ptr2 = mc.target.getReg ms mc.lenReg +
      (wordSemBytesInWord : BitVec 64) * BitVec.ofNat 64 StackRemove.maxStackAlloc ∧
    adj_ptr4 = mc.target.getReg ms mc.len2Reg -
      (wordSemBytesInWord : BitVec 64) * BitVec.ofNat 64 StackRemove.maxStackAlloc ∧
    adj_ptr2 ≤ mc.target.getReg ms mc.ptr2Reg ∧
    mc.target.getReg ms mc.ptr2Reg ≤ adj_ptr4 ∧
    (mc.target.getReg ms mc.ptr2Reg + -1 * mc.target.getReg ms mc.lenReg).toNat ≤
      (wordSemBytesInWord : BitVec 64).toNat *
        (2 * DataToWord.maxHeapLimit 64 pancakeRiscVBackendConfig.dataConf - 1) ∧
    s.ffi = ffi ∧ mc.target.config.bigEndian = s.be ∧
    panInstalledWords bytes cbspace bitmaps data_sp c'.labConf.ffiNames
      (heapRegs pancakeRiscVBackendConfig.stackConf.regNames)
      mc c'.labConf.shmemExtra ms (wlabWlocExact ∘ s.memory) s.memaddrs s.shMemaddrs ∧
    start = ofString "main" ∧
    PanSemStateFiniteExact.semanticsDecls s start (parsed.map declToHOL) ≠ HolBehaviour.fail →
    ∀ b, machineSemHOL mc ffi ms b →
      extendWithResourceLimitPrimeHOL
        (optionLt stack_max (some (readLimits mc.target.config pancakeRiscVBackendConfig mc ms).1))
        (fun b' => b' = PanSemStateFiniteExact.semanticsDecls s start (parsed.map declToHOL)) b

/-- Default CLI correctness: every successful `flapjack-compile` run (any output mode) prints
the rendering of a compiled artifact `(bytes, bitmaps, config)` of `NativeSource.compile`
on a successfully parsed program, and that run satisfies the concrete RISC-V correctness
theorem `NativeRiscVCorrectness` for the parsed program; in particular the emitted code is
`bytes` (Flapjack-specific; no HOL original). -/
theorem nativeCLIOutput_correct {format : RiscV.NativeCLI.Format} {source : String}
    {warnings : List String} {text : String}
    (succeeded : RiscV.NativeCLI.output format source = .ok (warnings, text)) :
    ∃ (parsed : List (Decl (BitVec 64))) (out : RiscV.NativeSource.Output)
        (bytes : List (BitVec 8)) (bitmaps : List (BitVec 64)) (config : Backend.Config),
      Parser.parseTopDecs (fun value => BitVec.ofInt 64 value) source = .ok parsed ∧
      RiscV.NativeSource.compile source = .ok out ∧
      out.artifact = some (bytes, bitmaps, config) ∧
      text = RiscV.NativeCLI.render format bytes bitmaps config ∧
      compileProgMaxAsmExecutable pancakeRiscVBackendConfig riscvConfig out.declarations =
        (some (bytes, bitmaps, { config with symbols := notFoundSymbols config }),
          nativeSourceLogicalBound out) ∧
      NativeRiscVCorrectness parsed out := by
  obtain ⟨out, bytes, bitmaps, config, compiled, result, rendered, -⟩ :=
    RiscV.NativeCLI.output_ok succeeded
  obtain ⟨parsed, parsedEq, -, -⟩ := nativeSourceCompile_ok compiled
  refine ⟨parsed, out, bytes, bitmaps, config, parsedEq, compiled, result, rendered, ?_, ?_⟩
  · simpa only [result, Option.map_some] using nativeSourceCompile_full_result compiled
  · intro σ mc bytes' bitmaps' c' stack_max s ms globals_size heap_len adj_ptr2 adj_ptr4 ffi
      cbspace data_sp start hmc hasMain premises
    exact nativeSourceCompile_correct parsed compiled parsedEq mc bytes' bitmaps' c' stack_max s ms
      globals_size heap_len adj_ptr2 adj_ptr4 ffi cbspace data_sp start hmc hasMain premises

/-- Default CLI correctness for a run without a source-premise warning: if `succeeded` printed none
of the warnings of `SourcePremise`, the printed text renders a compiled artifact that satisfies
`CheckedSourceCorrectness` for the parsed program. So the reader does not have to check the
theorem's premises on the source program (Flapjack-specific; no HOL original). -/
theorem nativeCLIOutput_correct_of_noWarning {format : RiscV.NativeCLI.Format} {source : String}
    {warnings : List String} {text : String}
    (succeeded : RiscV.NativeCLI.output format source = .ok (warnings, text))
    (noWarning : ∀ premise : Pancake.PanToTarget.SourcePremise, premise.warning ∉ warnings) :
    ∃ (parsed : List (Decl (BitVec 64))) (out : RiscV.NativeSource.Output)
        (bytes : List (BitVec 8)) (bitmaps : List (BitVec 64)) (config : Backend.Config),
      Parser.parseTopDecs (fun value => BitVec.ofInt 64 value) source = .ok parsed ∧
      RiscV.NativeSource.compile source = .ok out ∧
      out.artifact = some (bytes, bitmaps, config) ∧
      text = RiscV.NativeCLI.render format bytes bitmaps config ∧
      CheckedSourceCorrectness isRiscvMachineConfig pancakeRiscVBackendConfig
        (parsed.map declToHOL) out.declarations out.artifact (nativeSourceLogicalBound out) := by
  obtain ⟨parsed, out, bytes, bitmaps, config, parsedEq, compiled, result, rendered, -, correct⟩ :=
    nativeCLIOutput_correct succeeded
  refine ⟨parsed, out, bytes, bitmaps, config, parsedEq, compiled, result, rendered, ?_⟩
  obtain ⟨out', -, -, -, compiled', -, -, warningsEq⟩ := RiscV.NativeCLI.output_ok succeeded
  cases Except.ok.inj (compiled.symm.trans compiled')
  have noFailure : out.failedPremises = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun premise member => noWarning premise ?_
    rw [warningsEq]
    exact List.mem_append_right _ (List.mem_map_of_mem member)
  obtain ⟨declsEq, failedEq⟩ := nativeSourceCompile_failedPremises compiled parsedEq
  obtain ⟨hasMain, good, params, names, eids⟩ := sourcePremises_of_check (failedEq ▸ noFailure)
  rw [← declsEq] at good params names eids
  intro σ mc bytes' bitmaps' c' stack_max s ms globals_size heap_len adj_ptr2 adj_ptr4 ffi
    cbspace data_sp start hmc ⟨h1, h2, h3, h4, h5, rest⟩
  exact correct mc bytes' bitmaps' c' stack_max s ms globals_size heap_len adj_ptr2 adj_ptr4 ffi
    cbspace data_sp start hmc hasMain ⟨h1, h2, good, params, names, h3, h4, h5, eids, rest⟩

end Flapjack.Pancake.Proofs.PanToTarget
