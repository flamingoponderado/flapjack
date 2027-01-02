module

public import Flapjack.Pancake.Proofs.PanToTarget.AssemblyLabChain
public import Flapjack.Pancake.Proofs.PanToTarget.AssemblyResourceStage

@[expose] public section


/-!
# `pan_to_target_compile_semantics` assembly, lab chain with the resource limit

The lab-state chain of the HOL proof of `pan_to_target_compile_semantics`
(`pan_to_targetProofScript.sml:1440-2506`) with the resource-limit implication of
lines 2285-2506 applied: the lab semantics of the initial lab state lies in
`extend_with_resource_limit' (option_lt stack_max (SOME (FST (read_limits ...))))` of
the Pancake behaviour.  Intermediate step of the single HOL proof, so untagged.
-/

namespace Flapjack.Pancake.Proofs.PanToTarget

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend
open Flapjack.Pancake.PanLang Flapjack.Basis.Pure.MlString

open Classical StackToLab.Proofs.FullMakeInitSemantics LabToTarget in
/-- Lab chain with stage G (HOL lines 1440-2506): under the hypotheses of
`panToTargetLabSemantics` and `stack_max` of `compile_prog_max`, the lab semantics
of the initial lab state is in `extend_with_resource_limit'` of the Pancake
declaration semantics with the original resource flag
`option_lt stack_max (SOME (FST (read_limits mc.target.config c mc ms)))`. -/
theorem panToTargetLabSemanticsResource {width : Nat} [NeZero width] {S Q C σ : Type}
    (c : Backend.Config) (mc : MachineConfig width S Q) (ffi : HolFfiState σ)
    (t : AsmState width) (m : BitVec width → WordLocW width)
    (dm sdm : BitVec width → Bool) (ms : S)
    (comp : C → LabSem.LabProgHOL width → Option (List (BitVec 8) × C))
    (bytes : List (BitVec 8)) (cbspace : Nat) (ltc : C)
    (panCode : List (DeclHOL width)) (col : List (Option (Spt Nat)))
    (wprog : List (Nat × Nat × WordLangProgHOL (BitVec width))) (bitmaps : List (BitVec width))
    (c'' : WordToStack.Native.Config) (fs : List Nat) (p : List (Nat × StackLang.HolProg width))
    (dataSp : Nat) {memory : Prop} {sst x : StackSemStateFiniteExact width C σ}
    (s : PanSemStateFiniteExact width σ) (start : MlS)
    (globalsSize heapLen : Nat) (stackMax : Option Nat)
    (hcfg : BackendProof.backendConfigOk mc.target.config c) (hmc : mcConfOk mc)
    (hisa : mc.target.config.isa ≠ .ag32)
    (hwtw : WordToWord.compile c.wordToWordConf mc.target.config
      (panToWordCompileProgHOL mc.target.config.isa panCode) = (col, wprog))
    (hwts : WordToStack.Native.compileNative mc.target.config false wprog =
      (bitmaps, c'', fs, p))
    (hmax : stackMax = WordDepth.maxDepth c''.stackFrameSize
      (WordDepth.fullCallGraph BvlToBvi.initGlobalsLocation (sptFromAList wprog)))
    (hnodup : ((functionsHOL panCode).map Prod.fst).Nodup)
    -- `pan_installed`'s components
    (hpm : ∀ a, decide (s.memaddrs a) = true → m a = wlabWlocExact (s.memory a))
    (hgi : goodInitState mc ms bytes cbspace t m dm sdm)
    (hsdm : (fun a => decide (s.shMemaddrs a)) = fun a => sdm a && holByteAligned a)
    -- the start of the program
    (hA : AssumptionsWith memory c.stackConf c.dataConf
      (2 * DataToWord.maxHeapLimit width c.dataConf - 1)
      (mc.target.config.regCount - (mc.target.config.avoidRegs.length + 3))
      mc.target.config.addrOffset p (initialLab c mc ffi t m dm sdm ms comp bytes cbspace ltc p)
      (fun k => decide (k ∈ mc.calleeSavedRegs)) (fun _ => (ltc, [], [])))
    (hst : StartResult c.stackConf c.dataConf
      (2 * DataToWord.maxHeapLimit width c.dataConf - 1)
      (mc.target.config.regCount - (mc.target.config.avoidRegs.length + 3))
      mc.target.config.addrOffset bitmaps p
      (initialLab c mc ffi t m dm sdm ms comp bytes cbspace ltc p)
      (fun k => decide (k ∈ mc.calleeSavedRegs)) dataSp (fun _ => (ltc, [], [])) sst x)
    -- the top theorem's register, bound and memory hypotheses
    (hbase : mc.target.getReg ms mc.lenReg = s.baseAddr)
    (hlt : mc.target.getReg ms mc.lenReg < mc.target.getReg ms mc.ptr2Reg)
    (hlo : mc.target.getReg ms mc.lenReg +
      StackRemove.bytesInWord width * BitVec.ofNat width StackRemove.maxStackAlloc ≤
        mc.target.getReg ms mc.ptr2Reg)
    (hhi : mc.target.getReg ms mc.ptr2Reg ≤ mc.target.getReg ms mc.len2Reg -
      StackRemove.bytesInWord width * BitVec.ofNat width StackRemove.maxStackAlloc)
    (hheap : (mc.target.getReg ms mc.ptr2Reg + -1 * mc.target.getReg ms mc.lenReg).toNat ≤
      (StackRemove.bytesInWord width).toNat * (2 * DataToWord.maxHeapLimit width c.dataConf - 1))
    (hheapLt : (StackRemove.bytesInWord width).toNat *
      (2 * DataToWord.maxHeapLimit width c.dataConf - 1) < 2 ^ width)
    (halign : holAligned (wordShiftAmount width + 1)
      (mc.target.getReg ms mc.ptr2Reg + -1 * mc.target.getReg ms mc.lenReg) = true)
    (hbe : mc.target.config.bigEndian = s.be) (hffi : s.ffi = ffi)
    (hheapLen : heapLen = (mc.target.getReg ms mc.ptr2Reg + -1 * s.baseAddr).toNat / (width / 8))
    (hglobLe : globalsSize ≤ heapLen)
    (hmemaddrs : s.memaddrs =
      StackRemove.addresses (mc.target.getReg ms mc.lenReg) (heapLen - globalsSize))
    (htop : s.topAddr = s.baseAddr + StackRemove.bytesInWord width * BitVec.ofNat width heapLen -
      BitVec.ofNat width (globalsSize * width / 8))
    (hstart : start = ofString "main")
    (hsize : globalsSize = ((decShapesHOL panCode).map
      (sizeOfShapeWithContextHOL (holThe (decsStcnamesHOLExact [] panCode)))).sum)
    (hparams : distinctParamsHOL (functionsHOL panCode))
    (halloc : globalsAllocatableHOL s panCode) (hcode : s.code = HolFiniteMapExact.empty)
    (hglobals : s.globals = HolFiniteMapExact.empty)
    (hlocals : s.locals = HolFiniteMapExact.empty) (heids : sizeOfEidsHOL panCode < 2 ^ width)
    (heshapes : s.eshapes = HolFiniteMapExact.empty)
    (hfail : PanSemStateFiniteExact.semanticsDecls s start panCode ≠ .fail) :
    SemanticsPropsHOL.extendWithResourceLimitPrimeHOL
      (optionLt stackMax (some (BackendProof.readLimits mc.target.config c mc ms).1))
      (fun b => b = PanSemStateFiniteExact.semanticsDecls s start panCode)
      (LabSem.semantics (initialLab c mc ffi t m dm sdm ms comp bytes cbspace ltc p)) := by
  obtain ⟨hmem, hsemEq⟩ := panToTargetLabSemantics c mc ffi t m dm sdm
    ms comp bytes cbspace ltc panCode col wprog bitmaps c'' fs p dataSp s start globalsSize heapLen
    hcfg hmc hisa hwtw hwts hnodup hpm hgi hsdm hA hst hbase hlt hlo hhi hheap hheapLt halign
    hbe hffi hheapLen hglobLe hmemaddrs htop hstart hsize hparams halloc hcode hglobals hlocals
    heids heshapes hfail
  refine extendPrime_flag_mono _ _ (fun hres => decide_eq_true
    (panToTargetResourceLimitOfSemantics c mc ms panCode col wprog bitmaps c'' fs p stackMax _
      hwtw hnodup hwts hmax hA hst
      (panToTargetLabRegWord mc ffi t _ _ _ ms _ comp _ cbspace _ hgi.1 _ hmc.2.2.2.1)
      (panToTargetLabRegWord mc ffi t _ _ _ ms _ comp _ cbspace _ hgi.1 _ hmc.2.2.2.2.1)
      (panToTargetLabRegWord mc ffi t _ _ _ ms _ comp _ cbspace _ hgi.1 _ hmc.2.2.2.2.2.1)
      hlo hhi hheap hheapLt halign (hsemEq ▸ hfail) hres)) _ _ hmem

end Flapjack.Pancake.Proofs.PanToTarget
