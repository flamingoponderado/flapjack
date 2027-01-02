module

public import Flapjack.Pancake.Proofs.PanToTarget.AssemblyWordToStack
public import Flapjack.Pancake.Proofs.PanToTarget.AssemblyPanToWord
public import Flapjack.Pancake.Proofs.PanToWord.NoInstallCode

@[expose] public section


/-!
# `pan_to_target_compile_semantics` assembly, lab-state chain

The composition of the stack-to-lab, word-to-stack, word-to-word and pan-to-word
stages of the HOL proof of `pan_to_target_compile_semantics`
(`pan_to_targetProofScript.sml:1440-2284`): on the initial lab state built from
`pan_installed`'s components, the lab semantics lies in
`extend_with_resource_limit'` of the Pancake behaviour, with the safe-for-space
flag of the word initial state. Each stage's premises are derived from the
`compile_prog_max` results, the configuration hypotheses and `pan_installed`'s
components, as in the HOL proof. An intermediate step of the single HOL proof, so
untagged.
-/

namespace Flapjack.Pancake.Proofs.PanToTarget

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend
open Flapjack.Pancake.PanLang Flapjack.Basis.Pure.MlString

open Classical StackToLab.Proofs.FullMakeInitSemantics LabToTarget in
/-- The lab-state chain of the HOL proof (lines 1440-2284): for the initial lab state
`labst` of `pan_installed`'s components, the stack state `sst` of
`full_make_init` and the word state `wst = word_to_stack$make_init ... sst`, the lab
semantics of `labst` is in `extend_with_resource_limit' (safe_for_space wst)` of the
Pancake declaration semantics, whenever the latter is not `Fail`. -/
theorem panToTargetLabSemantics {width : Nat} [NeZero width] {S Q C σ : Type}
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
    (globalsSize heapLen : Nat)
    (hcfg : BackendProof.backendConfigOk mc.target.config c) (hmc : mcConfOk mc)
    (hisa : mc.target.config.isa ≠ .ag32)
    (hwtw : WordToWord.compile c.wordToWordConf mc.target.config
      (panToWordCompileProgHOL mc.target.config.isa panCode) = (col, wprog))
    (hwts : WordToStack.Native.compileNative mc.target.config false wprog =
      (bitmaps, c'', fs, p))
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
    let wst := WordToStack.Native.Initialization.makeInit mc.target.config
      (mc.target.config.regCount - (5 + mc.target.config.avoidRegs.length)) sst
      (sptFromAList wprog)
      (fun _ => ((bitmaps.length, ltc), ([] : List (Nat × Nat × WordLangProgHOL (BitVec width)))))
    SemanticsPropsHOL.extendWithResourceLimitPrimeHOL
      (decide (WordSemStateFiniteExact.wordLangSafeForSpace wst BvlToBvi.initGlobalsLocation))
      (fun b => b = PanSemStateFiniteExact.semanticsDecls s start panCode)
      (LabSem.semantics (initialLab c mc ffi t m dm sdm ms comp bytes cbspace ltc p)) ∧
    WordSemStateFiniteExact.semantics wst BvlToBvi.initGlobalsLocation =
      PanSemStateFiniteExact.semanticsDecls s start panCode := by
  intro wst
  have good : goodDimindex width := hmc.1
  let k := mc.target.config.regCount - (5 + mc.target.config.avoidRegs.length)
  let worac : Nat → (Nat × C) × List (Nat × Nat × WordLangProgHOL (BitVec width)) :=
    fun _ => ((bitmaps.length, ltc), [])
  -- word_to_stack and word_to_word premises (HOL lines 1606-1736)
  have hbmS : sst.bitmaps = bitmaps := by rw [hst.state]; exact hst.bitmaps_eq
  have hcodeS : sst.code = sptFromAList p := by rw [hst.state]; rfl
  have hinitS := panToTargetInitStateOk mc.target.config wprog bitmaps c'' fs p ltc c.stackConf
    c.dataConf _ _ mc.target.config.addrOffset _ (fun k => decide (k ∈ mc.calleeSavedRegs))
    dataSp sst x good hcfg.2.2.2.1 hwts hst
  rw [Nat.add_comm mc.target.config.avoidRegs.length 5] at hinitS
  obtain ⟨hgc, -, -, -⟩ := panToTargetWordStateFacts mc.target.config k (sptFromAList wprog)
    worac c.stackConf c.dataConf _ _ mc.target.config.addrOffset bitmaps p _
    (fun k => decide (k ∈ mc.calleeSavedRegs)) dataSp _ sst x hst
  obtain ⟨hraise, hstore⟩ := panToTargetStubLocationsFree c.wordToWordConf mc.target.config
    panCode col wprog hisa hwtw
  have hconv := (BackendProof.compileToWordConventions2 c.wordToWordConf mc.target.config _ col
    wprog hwtw (fun _ _ => Or.inr hisa)).2.2
  have hchain := panToTargetWordChain mc.target.config c.wordToWordConf
    (panToWordCompileProgHOL mc.target.config.isa panCode) wprog col sst worac
    BvlToBvi.initGlobalsLocation hwtw hgc
    (PanToWord.pan_to_word_compile_prog_no_install_code _ panCode _ rfl)
    (PanToWord.pan_to_word_compile_prog_no_alloc_code _ panCode _ rfl)
    (PanToWord.pan_to_word_compile_prog_no_mt_code _ panCode _ rfl)
    (Flapjack.panToWordFirstCompileProgAllDistinctHOL _ panCode hnodup)
    (by rw [hwts, hcodeS]) hinitS hraise hstore (by rw [hwts, hbmS])
    (fun entry he => ⟨(hconv entry he).1, (hconv entry he).2.1⟩)
  -- the pan_to_word stage (HOL lines 2103-2284)
  have hstage := panToTargetPanToWordStageLab (C := C) mc ffi t m dm dm sdm ms _ comp
    (mc.target.getPc ms + BitVec.ofNat width bytes.length) cbspace _ bytes mc.target.config k
    (sptFromAList wprog) worac s mc.target.config.isa panCode start globalsSize heapLen hA hst hmc
    hpm hgi hsdm hbase hlt hlo hhi hheap hheapLt halign hbe hffi hheapLen hglobLe hmemaddrs htop
    hstart hsize hparams hnodup halloc hcode hglobals hlocals heids heshapes hfail
  -- compose (HOL lines 1552-1560 and 1649-1736)
  have hstack := hchain (by rw [hstage]; exact hfail)
  rw [hstage] at hstack
  have key := panToTargetLabStackLink _ _ hfail hA hst hstack
  -- the word_to_word equality of the HOL proof (lines 1716-1736)
  have hww : WordSemStateFiniteExact.semantics
      { WordToStack.Native.Initialization.makeInit mc.target.config k sst (sptFromAList wprog)
          worac with code := sptFromAList (panToWordCompileProgHOL mc.target.config.isa panCode) }
        BvlToBvi.initGlobalsLocation =
      WordSemStateFiniteExact.semantics
        (WordToStack.Native.Initialization.makeInit mc.target.config k sst (sptFromAList wprog)
          worac) BvlToBvi.initGlobalsLocation :=
    WordToWord.word_to_word_compile_semantics c.wordToWordConf mc.target.config
      (panToWordCompileProgHOL mc.target.config.isa panCode) col wprog _ _ _
      ⟨hwtw, hgc, PanToWord.pan_to_word_compile_prog_no_install_code _ panCode _ rfl,
        PanToWord.pan_to_word_compile_prog_no_alloc_code _ panCode _ rfl,
        PanToWord.pan_to_word_compile_prog_no_install_code _ panCode _ rfl,
        PanToWord.pan_to_word_compile_prog_no_alloc_code _ panCode _ rfl,
        PanToWord.pan_to_word_compile_prog_no_mt_code _ panCode _ rfl,
        Flapjack.panToWordFirstCompileProgAllDistinctHOL _ panCode hnodup, rfl, rfl,
        by simp [WordToStack.Native.Initialization.makeInit]; rfl, rfl, rfl,
        by rw [hstage]; exact hfail⟩
  refine ⟨key, ?_⟩
  rw [← hww]
  exact hstage

end Flapjack.Pancake.Proofs.PanToTarget
