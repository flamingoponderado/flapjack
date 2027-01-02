module

public import Flapjack.Pancake.Proofs.PanToTarget.ExecutableCompileProgMaxAsm
public import Flapjack.Pancake.Proofs.PanToTarget.Arm8L3Instance
public import Flapjack.Compiler.Encoders.Arm8.L3.Executable.ConfigurationEq
public import Flapjack.Pancake.PanToTarget.MainFirstSemantics

@[expose] public section


/-!
# Source-level ARMv8 Pancake theorem for the CLI compiler call

The ARMv8 CLI compiles a parsed program by calling
`compileProgMaxAsmExecutable pancakeArm8BackendConfig arm8Config (mainFirstHOL decls)`, up to the
stack bound and the symbol names. This restates `panToTargetCompileSemanticsWordsArm8L3`, the
theorem over CakeML's L3 ARMv8 model, for exactly that call; `arm8Config_eq` identifies the
computable `arm8Config` with the configuration of the L3 target. The compiler-input premises
remain on `mainFirstHOL decls`, which the compiler receives; the semantic premise and the
conclusion are about the original declarations `decls`, using `semanticsDecls_mainFirstHOL`
(which needs a `main` function: without one, `mainFirstHOL` inserts a default `main` and the
semantics differ). Untagged Flapjack corollary; HOL has no ARMv8 Pancake driver theorem.
-/

namespace Flapjack.Pancake.Proofs.PanToTarget

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend
open Flapjack.Compiler.Backend.BackendProof Flapjack.Basis.Pure.MlString
open Flapjack.Pancake.PanLang Flapjack.SemanticsPropsHOL
open Flapjack.Compiler.Backend.Arm8Config Flapjack.Compiler.Encoders.Arm8.L3
open Flapjack.Compiler.Encoders.Arm8 (arm8Config)
open Flapjack.Pancake.PanToTarget (mainFirstHOL semanticsDecls_mainFirstHOL)

/-- The ARMv8 Pancake correctness theorem for the CLI's actual call: the compiler premise
is on `mainFirstHOL decls`, while the semantic premise and the conclusion are about the
original `decls` (Flapjack-specific corollary; no HOL original). -/
theorem panToTargetCompileSemanticsArm8Source {σ : Type}
    (mc : MachineConfig 64 arm8_state Arm8L3Projection)
    (decls : List (DeclHOL 64)) (bytes : List (BitVec 8)) (bitmaps : List (BitVec 64))
    (c' : Backend.Config) (stack_max : Option Nat) (s : PanSemStateFiniteExact 64 σ)
    (ms : arm8_state) (globals_size heap_len : Nat) (adj_ptr2 adj_ptr4 : BitVec 64)
    (ffi : HolFfiState σ) (cbspace data_sp : Nat) (start : MlS) :
    isArm8MachineConfigL3 mc →
    (∃ fi : FunDeclHOL 64, .function fi ∈ decls ∧ fi.name = ofString "main") →
    compileProgMaxAsmExecutable pancakeArm8BackendConfig arm8Config (mainFirstHOL decls) =
      (some (bytes, bitmaps, c'), stack_max) ∧
    pancakeGoodCodeHOL (mainFirstHOL decls) = true ∧
    distinctParamsHOL (functionsHOL (mainFirstHOL decls)) ∧
    ((functionsHOL (mainFirstHOL decls)).map Prod.fst).Nodup ∧
    s.code = HolFiniteMapExact.empty ∧
    s.locals = HolFiniteMapExact.empty ∧
    s.globals = HolFiniteMapExact.empty ∧
    sizeOfEidsHOL (mainFirstHOL decls) < 2 ^ 64 ∧
    s.eshapes = HolFiniteMapExact.empty ∧
    (0 : BitVec 64) < mc.target.getReg ms mc.lenReg ∧
    globals_size =
      (let dec_shs := decShapesHOL (mainFirstHOL decls)
       let struct_ctxt := decsStcnamesHOLExact (width := 64) [] (mainFirstHOL decls)
       (dec_shs.map (sizeOfShapeWithContextHOL (holThe struct_ctxt))).sum) ∧
    mc.target.getReg ms mc.lenReg < mc.target.getReg ms mc.ptr2Reg ∧
    mc.target.getReg ms mc.lenReg = s.baseAddr ∧
    globalsAllocatableHOL s (mainFirstHOL decls) ∧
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
        (2 * DataToWord.maxHeapLimit 64 pancakeArm8BackendConfig.dataConf - 1) ∧
    s.ffi = ffi ∧ mc.target.config.bigEndian = s.be ∧
    panInstalledWords bytes cbspace bitmaps data_sp c'.labConf.ffiNames
      (heapRegs pancakeArm8BackendConfig.stackConf.regNames)
      mc c'.labConf.shmemExtra ms (wlabWlocExact ∘ s.memory) s.memaddrs s.shMemaddrs ∧
    start = ofString "main" ∧
    PanSemStateFiniteExact.semanticsDecls s start decls ≠ HolBehaviour.fail →
    ∀ b, machineSemHOL mc ffi ms b →
      extendWithResourceLimitPrimeHOL
        (optionLt stack_max (some (readLimits mc.target.config pancakeArm8BackendConfig mc ms).1))
        (fun b' => b' = PanSemStateFiniteExact.semanticsDecls s start decls) b := by
  intro hmc hasMain ⟨hcomp, hgood, hparams, hnodup, hcode, hlocals, hglobals, heids, heshapes,
    hpos, hsize, hlt, hbase, halloc, hheapLen, htop, hglobLe, hmemaddrs, halign, hadj2, hadj4,
    hlo, hhi, hheap, hffi, hbe, hinst, hstart, hfail⟩
  have hsem := semanticsDecls_mainFirstHOL s start decls hasMain
  rw [← hsem] at hfail ⊢
  have hconfig : mc.target.config = arm8Config := by rw [hmc.1, arm8Config_eq]; rfl
  rw [← hconfig, compileProgMaxAsmExecutable_eq] at hcomp
  exact panToTargetCompileSemanticsWordsArm8L3 mc (mainFirstHOL decls) bytes bitmaps c'
    stack_max s ms globals_size heap_len adj_ptr2 adj_ptr4 ffi cbspace data_sp start hmc
    ⟨hcomp, hgood, hparams, hnodup, hcode, hlocals, hglobals, heids, heshapes, hpos, hsize, hlt,
      hbase, halloc, hheapLen, htop, hglobLe, hmemaddrs, halign, hadj2, hadj4, hlo, hhi, hheap,
      hffi, hbe, hinst, hstart, hfail⟩

end Flapjack.Pancake.Proofs.PanToTarget
