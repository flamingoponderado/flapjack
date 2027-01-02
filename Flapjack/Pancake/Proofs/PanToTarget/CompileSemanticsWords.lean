module

public import Flapjack.Pancake.Proofs.PanToTarget.AssemblyTop
public import Flapjack.Pancake.Proofs.PanToWord.NoBitmaps
public import Flapjack.Compiler.Backend.WordToStack.Proofs.NoBitmaps
public import Flapjack.Compiler.Backend.StackToLab.Proofs.NoBitmaps

@[expose] public section

/-!
# Compiler correctness for arbitrary first heap words

HOL's `pan_installed` requires the first five words of the heap to hold the addresses of the
bitmaps, of the bitmap buffer and of the code buffer. The startup code that Pancake exports does
not write them. `panToTargetCompileSemanticsWords` has the conclusion of
`pan_to_target_compile_semantics` without this requirement (`panInstalledWords`), for a compiler
configuration without a garbage collector, as in Pancake's `compile_pancake`.

The compiled code does not rely on these words as bitmap or buffer pointers: it satisfies
`noBitmapsCode`. The program may still read them as ordinary input. So its semantics is the same
as the semantics from an initial state where the store slots of the bitmaps and the buffers hold
correct values.

These declarations are Flapjack-only: HOL's theorem has the stronger assumption.
-/

namespace Flapjack.Pancake.Proofs.PanToTarget

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend
open Flapjack.Compiler.Backend.BackendProof Flapjack.Basis.Pure.MlString
open Flapjack.Pancake.PanLang Flapjack.SemanticsPropsHOL

/-- The StackLang code of a Pancake program does not use the bitmaps and the buffers, except
for the stub for constants, which the program does not call. -/
theorem panToStack_noBitmapsCode {width : Nat} [NeZero width]
    {c : Backend.Config} {conf : AsmConfigExact width} {pan_code : List (DeclHOL width)}
    {col : List (Option (Spt Nat))} {wprog : List (Nat × Nat × WordLangProgHOL (BitVec width))}
    {bitmaps : List (BitVec width)} {wconf : WordToStack.Native.Config} {fs : List Nat}
    {p : List (Nat × StackLang.HolProg width)} (hisa : conf.isa ≠ .ag32)
    (hwtw : WordToWord.compile c.wordToWordConf conf
      (panToWordCompileProgHOL conf.isa pan_code) = (col, wprog))
    (hwts : WordToStack.Native.compileNative conf false wprog = (bitmaps, wconf, fs, p))
    (hgc : c.dataConf.gcKind = .none) :
    StackProps.noBitmapsCode storeConstsStubLocation
      (sptFromAList (StackToLab.Proofs.FullMakeInitSemantics.code1 c.dataConf p)) := by
  refine StackToLab.Proofs.NoBitmaps.compile_noBitmapsCode _ _ hgc _ ?_
  have hslots := WordConvs.compile_slotsOk _ _ _ _ _ _ hwtw
    (PanToWord.panToWord_noBitmaps storeConstsStubLocation (by decide) (by decide) conf.isa
      pan_code)
  obtain ⟨hfst, hrel, -⟩ := compileToWordConventions2 _ _ _ col wprog hwtw (fun _ _ => .inr hisa)
  have hlab := labels_of_labelsRel _ wprog hfst hrel
    (PanToWord.pan_to_word_compile_lab_pres _ pan_code _ rfl)
  have hbodies := WordToStack.Native.compileWordToStack_noBitmaps storeConstsStubLocation
    (by decide) conf (conf.regCount - (5 + conf.avoidRegs.length)) wprog (.list [4], 1)
    fun row h => ⟨(hslots row h).1, (hslots row h).2, fun q hq => ((hlab row h).1 q hq).2.1⟩
  have hp := congrArg (fun r => r.2.2.2) hwts
  simp only [WordToStack.Native.compileNative, Bool.false_eq_true, ↓reduceIte] at hp
  subst hp
  intro row hrow hne
  simp only [List.mem_cons] at hrow
  rcases hrow with rfl | rfl | hrow
  · simp [WordToStack.Native.raiseStubNative, StackProps.noBitmaps, StackProps.isBitmapSlot,
      StackSemRegisterTransfers.storeOfSyntax]
  · exact absurd rfl hne
  · exact hbodies row hrow

/-- The bytes of a smaller excluded set are still in memory. -/
theorem bytesInMem_excluded_mono {width : Nat} [NeZero width] {Value : Type}
    {memory : BitVec width → Value} {domain e1 e2 : BitVec width → Prop}
    (he : ∀ a, e2 a → e1 a) :
    ∀ (bytes : List Value) (a : BitVec width), bytesInMemHOL a bytes memory domain e1 →
      bytesInMemHOL a bytes memory domain e2
  | [], _, _ => trivial
  | _ :: bytes, _, h =>
    ⟨h.1, fun k => h.2.1 (he _ k), h.2.2.1, bytesInMem_excluded_mono he bytes _ h.2.2.2⟩

/-- `good_init_state` for a part of the memory: all of the memory can be taken to hold
words. -/
theorem goodInitState_heap {width : Nat} [NeZero width] {S Q : Type}
    {mc : MachineConfig width S Q} {ms : S} {bytes : List (BitVec 8)} {cbspace : Nat}
    {t : AsmState width} {m : BitVec width → WordLocW width} {dm dm1 sdm : BitVec width → Bool}
    (h : goodInitState mc ms bytes cbspace t m (fun a => dm a || dm1 a) sdm)
    (hdm : ∀ a, dm (holByteAlign a) = true → dm a = true) :
    goodInitState mc ms bytes cbspace t
      (fun a => match m a with | .word w => .word w | _ => .word 0) dm sdm := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, h13, h14, h15, h16, h17, h18⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
    bytesInMem_excluded_mono (fun a ha => by simp [ha]) _ _ h10,
    fun a ha => h11 a (by simp [ha]), hdm, h13, h14, h15, fun a => ?_, fun n hn => ?_, h18⟩
  · obtain ⟨w, e1, e2⟩ := h16 a
    exact ⟨w, e1, by simp only [e2]⟩
  · obtain ⟨e1, e2⟩ := h17 n hn
    exact ⟨e1, fun k => e2 (by simp [k])⟩

/-- An interval between aligned addresses contains the whole words of its bytes. -/
theorem byteAlign_range {width : Nat} [NeZero width] (good : goodDimindex width)
    {lo hi : BitVec width} (hhi : holByteAligned hi = true) (a : BitVec width)
    (h : lo ≤ holByteAlign a ∧ holByteAlign a < hi) : lo ≤ a ∧ a < hi := by
  rw [holByteAligned_iff_mod good] at hhi
  simp only [BitVec.le_def, BitVec.lt_def, holByteAlign_toNat good] at h ⊢
  rcases good with hw | hw <;> subst hw <;> omega

/-- `panInstalledWords` gives a `ProgramStart` when there is no garbage collector. -/
theorem programStart_of_panInstalledWords {width : Nat} [NeZero width] {S Q σ : Type}
    {c : Backend.Config} {mc : MachineConfig width S Q} {pan_code : List (DeclHOL width)}
    {bytes : List (BitVec 8)} {bitmaps : List (BitVec width)} {ltconf : LabToTarget.Config}
    {s : PanSemStateFiniteExact width σ} {ffi : HolFfiState σ} {ms : S} {cbspace data_sp : Nat}
    {col : List (Option (Spt Nat))} {wprog : List (Nat × Nat × WordLangProgHOL (BitVec width))}
    {wconf : WordToStack.Native.Config} {fs : List Nat}
    {p : List (Nat × StackLang.HolProg width)}
    (hcfg : backendConfigOk mc.target.config c) (hmc : LabToTarget.mcConfOk mc)
    (hinit : mcInitOk mc.target.config c mc) (hisa : mc.target.config.isa ≠ .ag32)
    (hnodup : ((functionsHOL pan_code).map Prod.fst).Nodup)
    (hwtw : WordToWord.compile c.wordToWordConf mc.target.config
      (panToWordCompileProgHOL mc.target.config.isa pan_code) = (col, wprog))
    (hwts : WordToStack.Native.compileNative mc.target.config false wprog =
      (bitmaps, wconf, fs, p))
    (hgc : c.dataConf.gcKind = .none)
    (hinst : panInstalledWords bytes cbspace bitmaps data_sp ltconf.ffiNames
      (heapRegs c.stackConf.regNames) mc ltconf.shmemExtra ms
      (wlabWlocExact ∘ s.memory) s.memaddrs s.shMemaddrs) :
    ProgramStart c mc s ffi ms bytes cbspace bitmaps data_sp p ltconf := by
  obtain ⟨t, m, bitmapPtr, bitmapsDm, sdm, hpm, hgi, hsdm, a1, a2, a3, hle, hbig, hdisj, hstar,
    hffiN, hmmio⟩ := hinst
  have good : goodDimindex width := hmc.1
  have hlen : bitmaps.length + data_sp + 1 < 2 ^ width := by
    refine StackRemove.Proofs.InitCodeCorrect.bitmapsLengthBound good (X := SetSep.emp)
      (bp := bitmapPtr) (memory := m)
      (D := fun a => holByteAligned a = true ∧ bitmapsDm a = true) ?_
    rw [StackRemove.StackHeap.starEmptyLeft]
    exact hstar
  have hgi' := goodInitState_heap hgi fun a ha => by
    simp only [decide_eq_true_eq] at ha ⊢
    exact byteAlign_range good a2 a ha
  let m' : BitVec width → WordLocW width :=
    fun a => match m a with | .word w => .word w | _ => .word 0
  let heapDm : BitVec width → Bool := fun w =>
    decide (t.regs (heapRegs c.stackConf.regNames).1 ≤ w ∧
      w < t.regs (heapRegs c.stackConf.regNames).2)
  have hmem : StackToLab.Proofs.FullMakeInitSemantics.memoryWords c.stackConf.regNames
      (initialLab c mc ffi t m' heapDm sdm ms (LabToTarget.compile mc.target.config) bytes
        cbspace ltconf p) := by
    refine ⟨fun r => ⟨_, rfl⟩, fun a => ?_, _, _, rfl, rfl, rfl, hle, a1, a2, hbig, ?_⟩
    · show ∃ w, m' a = .word w
      simp only [m']
      split <;> exact ⟨_, rfl⟩
    · simp only [LabToTarget.makeInit, bytesInWord_toNat good]
      refine wordListExistsImp _ _ _ _ ⟨?_, ?_, good⟩
      · refine Eq.trans ?_ (alignedInterval_eq_addresses good _ _ a1 a2 hle)
        funext a
        simp only [heapDm, Bool.and_eq_true, decide_eq_true_eq]
        exact propext and_comm
      · rw [Nat.mul_comm]
        exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) (BitVec.isLt _)
  have hA := panToTargetAssumptionsWith (C := LabToTarget.Config) c mc ffi t m' heapDm sdm ms
    (LabToTarget.compile mc.target.config) bytes cbspace ltconf pan_code col wprog bitmaps wconf
    fs p hcfg hmc hinit hisa hwtw hwts hnodup hmem
  obtain ⟨sst, x, hst⟩ :=
    StackToLab.Proofs.FullMakeInitSemantics.startResult_of_memoryWords hA hlen
      (panToStack_noBitmapsCode hisa hwtw hwts hgc) (by decide) (by decide)
  have hdm : (fun w => heapDm w || false) = heapDm := funext fun w => Bool.or_false _
  refine ⟨t, m', fun _ => false, sdm,
    StackToLab.Proofs.FullMakeInitSemantics.memoryWords c.stackConf.regNames
      (initialLab c mc ffi t m' heapDm sdm ms (LabToTarget.compile mc.target.config) bytes
        cbspace ltconf p), sst, x, ?_, ?_, hsdm, hffiN, hmmio, ?_, ?_⟩
  · intro a ha
    simp only [m', hpm a ha, Function.comp_apply]
    cases s.memory a
    rfl
  · exact hdm ▸ hgi'
  · exact hdm.symm ▸ hA
  · exact hdm.symm ▸ hst

/-- `panToTargetCompileSemantics` (HOL `pan_to_target_compile_semantics`) for arbitrary values of
the first five heap words: `panInstalledWords` instead of `panInstalled`. It needs a compiler
configuration without a garbage collector (`gcKind = none`), which `compile_pancake` uses.
Flapjack-only: HOL's theorem has the stronger assumption. All other assumptions and the
conclusion are those of `panToTargetCompileSemantics`. -/
theorem panToTargetCompileSemanticsWords {width : Nat} [NeZero width] {S Q : Type} {σ : Type}
    (c : Backend.Config) (mc : MachineConfig width S Q) (pan_code : List (DeclHOL width))
    (bytes : List (BitVec 8)) (bitmaps : List (BitVec width)) (c' : Backend.Config)
    (stack_max : Option Nat) (s : PanSemStateFiniteExact width σ) (ms : S)
    (globals_size heap_len : Nat) (adj_ptr2 adj_ptr4 : BitVec width) (ffi : HolFfiState σ)
    (cbspace data_sp : Nat) (start : MlS) :
    compileProgMax c mc pan_code = (some (bytes, bitmaps, c'), stack_max) ∧
    pancakeGoodCodeHOL pan_code = true ∧
    distinctParamsHOL (functionsHOL pan_code) ∧
    ((functionsHOL pan_code).map Prod.fst).Nodup ∧
    s.code = HolFiniteMapExact.empty ∧
    s.locals = HolFiniteMapExact.empty ∧
    s.globals = HolFiniteMapExact.empty ∧
    sizeOfEidsHOL pan_code < 2 ^ width ∧
    s.eshapes = HolFiniteMapExact.empty ∧
    backendConfigOk mc.target.config c ∧ LabToTarget.mcConfOk mc ∧
    mcInitOk mc.target.config c mc ∧ mc.target.config.isa ≠ .ag32 ∧
    (0 : BitVec width) < mc.target.getReg ms mc.lenReg ∧
    globals_size =
      (let dec_shs := decShapesHOL pan_code
       let struct_ctxt := decsStcnamesHOLExact (width := width) [] pan_code
       (dec_shs.map (sizeOfShapeWithContextHOL (holThe struct_ctxt))).sum) ∧
    mc.target.getReg ms mc.lenReg < mc.target.getReg ms mc.ptr2Reg ∧
    mc.target.getReg ms mc.lenReg = s.baseAddr ∧
    globalsAllocatableHOL s pan_code ∧
    heap_len = (mc.target.getReg ms mc.ptr2Reg + -1 * s.baseAddr).toNat / (width / 8) ∧
    s.topAddr = s.baseAddr + (wordSemBytesInWord : BitVec width) * BitVec.ofNat width heap_len -
      BitVec.ofNat width (globals_size * width / 8) ∧
    globals_size ≤ heap_len ∧
    s.memaddrs = StackRemove.addresses (mc.target.getReg ms mc.lenReg) (heap_len - globals_size) ∧
    holAligned (wordShiftAmount width + 1)
      (mc.target.getReg ms mc.ptr2Reg + -1 * mc.target.getReg ms mc.lenReg) = true ∧
    adj_ptr2 = mc.target.getReg ms mc.lenReg +
      (wordSemBytesInWord : BitVec width) * BitVec.ofNat width StackRemove.maxStackAlloc ∧
    adj_ptr4 = mc.target.getReg ms mc.len2Reg -
      (wordSemBytesInWord : BitVec width) * BitVec.ofNat width StackRemove.maxStackAlloc ∧
    adj_ptr2 ≤ mc.target.getReg ms mc.ptr2Reg ∧
    mc.target.getReg ms mc.ptr2Reg ≤ adj_ptr4 ∧
    (mc.target.getReg ms mc.ptr2Reg + -1 * mc.target.getReg ms mc.lenReg).toNat ≤
      (wordSemBytesInWord : BitVec width).toNat * (2 * DataToWord.maxHeapLimit width c.dataConf - 1) ∧
    (wordSemBytesInWord : BitVec width).toNat * (2 * DataToWord.maxHeapLimit width c.dataConf - 1) <
      2 ^ width ∧
    s.ffi = ffi ∧ mc.target.config.bigEndian = s.be ∧
    (match c.labConf.ffiNames with
      | none => True
      | some l => ∀ x ∈ l, ∃ s, x = HolFfiName.extCall s) ∧
    c.dataConf.gcKind = .none ∧
    panInstalledWords bytes cbspace bitmaps data_sp c'.labConf.ffiNames
      (heapRegs c.stackConf.regNames) mc c'.labConf.shmemExtra ms
      (wlabWlocExact ∘ s.memory) s.memaddrs s.shMemaddrs ∧
    start = ofString "main" ∧
    PanSemStateFiniteExact.semanticsDecls s start pan_code ≠ HolBehaviour.fail →
    ∀ b, machineSemHOL mc ffi ms b →
      extendWithResourceLimitPrimeHOL
        (optionLt stack_max (some (readLimits mc.target.config c mc ms).1))
        (fun b' => b' = PanSemStateFiniteExact.semanticsDecls s start pan_code) b := by
  rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, hgc, hinst, hstart, hfail⟩
  exact panToTargetCompileSemanticsStatementWith_proof c mc pan_code bytes bitmaps c' stack_max s
    ffi ms globals_size heap_len adj_ptr2 adj_ptr4 cbspace data_sp start _
    (fun _ _ _ _ _ hcfg hmc hinit hisa hnodup hwtw hwts hinst =>
      programStart_of_panInstalledWords hcfg hmc hinit hisa hnodup hwtw hwts hgc hinst)
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, hinst, hstart, hfail⟩

end Flapjack.Pancake.Proofs.PanToTarget
