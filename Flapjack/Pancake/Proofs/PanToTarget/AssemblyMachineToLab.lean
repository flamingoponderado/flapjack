module

public import Flapjack.Pancake.Proofs.PanToTarget.AssemblyLabToTarget
public import Flapjack.Pancake.Proofs.PanToTarget.AssemblyGoodCode
public import Flapjack.Pancake.Proofs.PanToTarget.AssemblyGoodCodeSource
public import Flapjack.Compiler.Backend.LabToTarget.SemanticsCompileFinal
public import Flapjack.Pancake.Proofs.PanToTarget.AssemblyWordToStack

@[expose] public section


/-!
# `pan_to_target_compile_semantics` assembly, stage A4

The application of `lab_to_targetProof$semantics_compile` in the HOL proof of
`pan_to_target_compile_semantics` (`pan_to_targetProofScript.sml:1316-1440`): the
machine semantics implements the lab semantics of the initial lab state
`labst = make_init mc ffi t m (dm ∩ byte_aligned) (sdm ∩ byte_aligned) ms lprog
(compile mc.target.config) ...` with the constant oracle of the HOL proof. An
intermediate step of the single HOL proof, so untagged.

Its premises are the `compile_prog_max` results, the configuration hypotheses,
`pan_installed`'s components and `good_code mc.target.config LN lprog` (stage A2).
`panToTargetMachineLabOfGoodCode` takes `good_code` itself, for the source-level
discharge of stage A2; `panToTargetMachineLab` derives it through the A2 helper from
the conclusion of `pan_to_word_every_inst_ok_less` (`hinst`). Neither `good_code` nor
`hinst` is a premise of the top theorem, which discharges them from
`pancake_good_code`. `panToTargetMachineSemExtend` composes A4 with a lab-level
`extend_with_resource_limit'` membership, as the HOL proof does with
`SUBSET_TRANS`.
-/

namespace Flapjack.Pancake.Proofs.PanToTarget

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend
open Flapjack.Compiler.Backend.LabToTarget Flapjack.Pancake.PanLang

/-- The registers that the FFI reads are the names of 0 to 4, so `foreign` has none of them. -/
theorem foreignOk_names {width : Nat} [NeZero width] {S Q : Type} {ac : AsmConfigExact width}
    {c : Backend.Config} {mc : MachineConfig width S Q} (h : BackendProof.mcInitOk ac c mc) :
    ForeignOk (LabFuse.notForeign c.stackConf.regNames) mc := by
  obtain ⟨-, h4, h3, h2, h1, h0, -⟩ := h
  have hread : ∀ (dead : LabFuse.Dead) (r x : Nat), (dead.read r).getLsbD x = true →
      dead.getLsbD x = true ∧ x ≠ r := by
    intro dead r x hx
    have hlt : x < 16 := BitVec.lt_of_getLsbD hx
    simp only [LabFuse.Dead.read, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_twoPow, hlt,
      Bool.and_eq_true, decide_true, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    refine ⟨hx.1, fun he => ?_⟩
    subst he
    simp [hlt] at hx
  intro r hr
  cases hb : (LabFuse.notForeign c.stackConf.regNames).getLsbD r with
  | false => rfl
  | true =>
    obtain ⟨hb, g4⟩ := hread _ _ _ hb
    obtain ⟨hb, g3⟩ := hread _ _ _ hb
    obtain ⟨hb, g2⟩ := hread _ _ _ hb
    obtain ⟨hb, g1⟩ := hread _ _ _ hb
    obtain ⟨-, g0⟩ := hread _ _ _ hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hr | hr | hr | hr | hr
    · exact absurd (hr.trans h1.symm) g1
    · exact absurd (hr.trans h2.symm) g2
    · exact absurd (hr.trans h3.symm) g3
    · exact absurd (hr.trans h4.symm) g4
    · refine absurd (hr.trans ?_) g0
      rw [h0]
      cases mc.target.config.linkReg <;> rfl

/-- Stage A4 of the HOL proof (lines 1316-1440): `semantics_compile` for the initial
lab state, with `no_install` (`from_pan_to_lab_no_install`), `compiler_oracle_ok` (A1),
`good_code` (A2, as a premise), `compile_lab_IMP_mmio_pcs_min_index` and
`pan_installed`'s `good_init_state`, MMIO and code-buffer facts. -/
theorem panToTargetMachineLabOfGoodCode {width : Nat} [NeZero width] {S Q σ : Type}
    (c : Backend.Config) (mc : MachineConfig width S Q) (ffi : HolFfiState σ)
    (t : AsmState width) (m : BitVec width → WordLocW width)
    (bitmapsDm sdm : BitVec width → Bool) (ms : S) (bytes : List (BitVec 8)) (cbspace : Nat)
    (panCode : List (DeclHOL width)) (col : List (Option (Spt Nat)))
    (wprog : List (Nat × Nat × WordLangProgHOL (BitVec width))) (bitmaps : List (BitVec width))
    (wconf : WordToStack.Native.Config) (fs : List Nat) (p : List (Nat × StackLang.HolProg width))
    (ltconf : LabToTarget.Config)
    (hcfg : BackendProof.backendConfigOk mc.target.config c) (hmc : mcConfOk mc)
    (hinit : BackendProof.mcInitOk mc.target.config c mc)
    (hisa : mc.target.config.isa ≠ .ag32)
    (hwtw : WordToWord.compile c.wordToWordConf mc.target.config
      (panToWordCompileProgHOL mc.target.config.isa panCode) = (col, wprog))
    (hwts : WordToStack.Native.compileNative mc.target.config false wprog =
      (bitmaps, wconf, fs, p))
    (hlab : LabToTarget.compile mc.target.config (LabFuse.notForeign c.stackConf.regNames) c.labConf
      (StackToLab.compile c.stackConf c.dataConf (2 * DataToWord.maxHeapLimit width c.dataConf - 1)
        (mc.target.config.regCount - (mc.target.config.avoidRegs.length + 3))
        mc.target.config.addrOffset p) = some (bytes, ltconf))
    (hnodup : ((functionsHOL panCode).map Prod.fst).Nodup)
    (hffiOk : match c.labConf.ffiNames with
      | none => True
      | some l => ∀ x ∈ l, ∃ s, x = HolFfiName.extCall s)
    -- `pan_installed`'s components
    (hgi : goodInitState mc ms bytes cbspace t m
      (fun w => decide (t.regs (StackNames.findNameSpt c.stackConf.regNames 2) ≤ w ∧
        w < t.regs (StackNames.findNameSpt c.stackConf.regNames 4)) || bitmapsDm w) sdm)
    (hffi : ltconf.ffiNames = some mc.ffiNames)
    (hmmio : ∀ i, mmioPcsMinIndex mc.ffiNames = some i →
      ltconf.shmemExtra.map (fun rec => (mc.target.getPc ms).toNat + rec.entryPc) =
          (mc.ffiEntryPcs.map BitVec.toNat).drop i ∧
        mc.mmioInfo = List.zip ((List.range ltconf.shmemExtra.length).map (fun index => index + i))
          (ltconf.shmemExtra.map fun rec => (rec.nbytes,
            HolAddr.addr rec.addrReg (BitVec.ofNat width rec.addrOff),
            rec.reg, BitVec.ofNat width rec.exitPc + mc.target.getPc ms)) ∧
        cbspace + bytes.length + ffiOffset * (i + 3) < 2 ^ width)
    -- stage A2's conclusion
    (hgc : LabToTarget.goodCode mc.target.config (.ln : Spt (Spt Nat))
      (StackToLab.compile c.stackConf c.dataConf (2 * DataToWord.maxHeapLimit width c.dataConf - 1)
        (mc.target.config.regCount - (mc.target.config.avoidRegs.length + 3))
        mc.target.config.addrOffset p)) :
    let regNames := c.stackConf.regNames
    let r1 := StackNames.findNameSpt regNames 2
    let r2 := StackNames.findNameSpt regNames 4
    let heapStackDm : BitVec width → Bool := fun w => decide (t.regs r1 ≤ w ∧ w < t.regs r2)
    let sp := mc.target.config.regCount - (mc.target.config.avoidRegs.length + 3)
    let maxHeap := 2 * DataToWord.maxHeapLimit width c.dataConf - 1
    let labst := LabToTarget.makeInit (C := LabToTarget.Config) mc ffi t m
      (fun a => (heapStackDm a || bitmapsDm a) && holByteAligned a)
      (fun a => sdm a && holByteAligned a) ms
      (StackToLab.compile c.stackConf c.dataConf maxHeap sp mc.target.config.addrOffset p)
      (LabToTarget.compile mc.target.config (LabFuse.notForeign regNames))
      (mc.target.getPc ms + BitVec.ofNat width bytes.length) cbspace
      (fun _ => (ltconf, StackToLab.compileNoStubs c.stackConf.layout regNames c.stackConf.jump
        mc.target.config.addrOffset sp []))
    SemanticsPropsHOL.implementsPrimeHOL true (machineSemHOL mc ffi ms)
      (fun b => b = LabSem.semantics labst) := by
  intro regNames r1 r2 heapStackDm sp maxHeap labst
  have hpos : c.labConf.pos = 0 := hcfg.2.2.2.2.1
  have hlabels : c.labConf.labels = .ln := hcfg.2.2.2.2.2.1
  obtain ⟨ffis, hffis, i, hi⟩ := BackendProof.compileLabIMPMmioPcsMinIndex mc.target.config
    c.labConf _ bytes ltconf ⟨hlab, hffiOk⟩
  rw [hffi] at hffis
  cases hffis
  obtain ⟨hshm, hmmioI, hbound⟩ := hmmio i hi
  have horacle := panToTargetCompilerOracleOk (layout := c.stackConf.layout) mc.target.config c.labConf ltconf _ bytes
    mc.ffiNames _ regNames c.stackConf.jump mc.target.config.addrOffset sp hlab hpos hffi
  have hnis := from_pan_to_lab_no_install panCode mc.target.config mc.target.config.isa _
    c.wordToWordConf col wprog bitmaps wconf fs p c.stackConf c.dataConf maxHeap sp
    mc.target.config.addrOffset ⟨hnodup, hisa, rfl, hwtw, hwts⟩
  exact semanticsCompile mc ffi ms _ mc.target.config c.labConf ltconf bytes cbspace i t m
    (fun w => heapStackDm w || bitmapsDm w) sdm _ _ (foreignOk_names hinit)
    ⟨hmc, fun _ => horacle, by rw [hlabels]; exact hgc, rfl, hlabels, hpos, hlab, hffi, hgi, hi,
      hshm, hmmioI, hnis, hbound, fun ffis h => by rw [h] at hffiOk; exact hffiOk⟩

/-- Stage A4 with `good_code` from the A2 helper (`panToTargetGoodCode`) over the
conclusion of `pan_to_word_every_inst_ok_less` (`hinst`). -/
theorem panToTargetMachineLab {width : Nat} [NeZero width] {S Q σ : Type}
    (c : Backend.Config) (mc : MachineConfig width S Q) (ffi : HolFfiState σ)
    (t : AsmState width) (m : BitVec width → WordLocW width)
    (bitmapsDm sdm : BitVec width → Bool) (ms : S) (bytes : List (BitVec 8)) (cbspace : Nat)
    (panCode : List (DeclHOL width)) (col : List (Option (Spt Nat)))
    (wprog : List (Nat × Nat × WordLangProgHOL (BitVec width))) (bitmaps : List (BitVec width))
    (wconf : WordToStack.Native.Config) (fs : List Nat) (p : List (Nat × StackLang.HolProg width))
    (ltconf : LabToTarget.Config)
    (hcfg : BackendProof.backendConfigOk mc.target.config c) (hmc : mcConfOk mc)
    (hinit : BackendProof.mcInitOk mc.target.config c mc)
    (hisa : mc.target.config.isa ≠ .ag32)
    (hwtw : WordToWord.compile c.wordToWordConf mc.target.config
      (panToWordCompileProgHOL mc.target.config.isa panCode) = (col, wprog))
    (hwts : WordToStack.Native.compileNative mc.target.config false wprog =
      (bitmaps, wconf, fs, p))
    (hlab : LabToTarget.compile mc.target.config (LabFuse.notForeign c.stackConf.regNames) c.labConf
      (StackToLab.compile c.stackConf c.dataConf (2 * DataToWord.maxHeapLimit width c.dataConf - 1)
        (mc.target.config.regCount - (mc.target.config.avoidRegs.length + 3))
        mc.target.config.addrOffset p) = some (bytes, ltconf))
    (hnodup : ((functionsHOL panCode).map Prod.fst).Nodup)
    (hffiOk : match c.labConf.ffiNames with
      | none => True
      | some l => ∀ x ∈ l, ∃ s, x = HolFfiName.extCall s)
    (hgi : goodInitState mc ms bytes cbspace t m
      (fun w => decide (t.regs (StackNames.findNameSpt c.stackConf.regNames 2) ≤ w ∧
        w < t.regs (StackNames.findNameSpt c.stackConf.regNames 4)) || bitmapsDm w) sdm)
    (hffi : ltconf.ffiNames = some mc.ffiNames)
    (hmmio : ∀ i, mmioPcsMinIndex mc.ffiNames = some i →
      ltconf.shmemExtra.map (fun rec => (mc.target.getPc ms).toNat + rec.entryPc) =
          (mc.ffiEntryPcs.map BitVec.toNat).drop i ∧
        mc.mmioInfo = List.zip ((List.range ltconf.shmemExtra.length).map (fun index => index + i))
          (ltconf.shmemExtra.map fun rec => (rec.nbytes,
            HolAddr.addr rec.addrReg (BitVec.ofNat width rec.addrOff),
            rec.reg, BitVec.ofNat width rec.exitPc + mc.target.getPc ms)) ∧
        cbspace + bytes.length + ffiOffset * (i + 3) < 2 ^ width)
    (hinst : ∀ q ∈ panToWordCompileProgHOL mc.target.config.isa panCode,
      everyInst (fun i => instOkLessExact mc.target.config (HolInst.ofWordLangInst i)) q.2.2 =
        true) :
    let regNames := c.stackConf.regNames
    let r1 := StackNames.findNameSpt regNames 2
    let r2 := StackNames.findNameSpt regNames 4
    let heapStackDm : BitVec width → Bool := fun w => decide (t.regs r1 ≤ w ∧ w < t.regs r2)
    let sp := mc.target.config.regCount - (mc.target.config.avoidRegs.length + 3)
    let maxHeap := 2 * DataToWord.maxHeapLimit width c.dataConf - 1
    let labst := LabToTarget.makeInit (C := LabToTarget.Config) mc ffi t m
      (fun a => (heapStackDm a || bitmapsDm a) && holByteAligned a)
      (fun a => sdm a && holByteAligned a) ms
      (StackToLab.compile c.stackConf c.dataConf maxHeap sp mc.target.config.addrOffset p)
      (LabToTarget.compile mc.target.config (LabFuse.notForeign regNames))
      (mc.target.getPc ms + BitVec.ofNat width bytes.length) cbspace
      (fun _ => (ltconf, StackToLab.compileNoStubs c.stackConf.layout regNames c.stackConf.jump
        mc.target.config.addrOffset sp []))
    SemanticsPropsHOL.implementsPrimeHOL true (machineSemHOL mc ffi ms)
      (fun b => b = LabSem.semantics labst) :=
  panToTargetMachineLabOfGoodCode c mc ffi t m bitmapsDm sdm ms bytes cbspace panCode col wprog
    bitmaps wconf fs p ltconf hcfg hmc hinit hisa hwtw hwts hlab hnodup hffiOk hgi hffi hmmio
    (panToTargetGoodCode (β := Nat) c mc panCode col wprog bitmaps wconf fs p hcfg hmc.1 hisa hwtw
      hwts hnodup hinst)


/-- Stage A4 with `good_code` from the source-level stage A2
(`panToTargetGoodCodeFromSource`) over the top theorem's `pancake_good_code`. -/
theorem panToTargetMachineLabSource {width : Nat} [NeZero width] {S Q σ : Type}
    (c : Backend.Config) (mc : MachineConfig width S Q) (ffi : HolFfiState σ)
    (t : AsmState width) (m : BitVec width → WordLocW width)
    (bitmapsDm sdm : BitVec width → Bool) (ms : S) (bytes : List (BitVec 8)) (cbspace : Nat)
    (panCode : List (DeclHOL width)) (col : List (Option (Spt Nat)))
    (wprog : List (Nat × Nat × WordLangProgHOL (BitVec width))) (bitmaps : List (BitVec width))
    (wconf : WordToStack.Native.Config) (fs : List Nat) (p : List (Nat × StackLang.HolProg width))
    (ltconf : LabToTarget.Config)
    (hcfg : BackendProof.backendConfigOk mc.target.config c) (hmc : mcConfOk mc)
    (hinit : BackendProof.mcInitOk mc.target.config c mc)
    (hisa : mc.target.config.isa ≠ .ag32)
    (hwtw : WordToWord.compile c.wordToWordConf mc.target.config
      (panToWordCompileProgHOL mc.target.config.isa panCode) = (col, wprog))
    (hwts : WordToStack.Native.compileNative mc.target.config false wprog =
      (bitmaps, wconf, fs, p))
    (hlab : LabToTarget.compile mc.target.config (LabFuse.notForeign c.stackConf.regNames) c.labConf
      (StackToLab.compile c.stackConf c.dataConf (2 * DataToWord.maxHeapLimit width c.dataConf - 1)
        (mc.target.config.regCount - (mc.target.config.avoidRegs.length + 3))
        mc.target.config.addrOffset p) = some (bytes, ltconf))
    (hnodup : ((functionsHOL panCode).map Prod.fst).Nodup)
    (hffiOk : match c.labConf.ffiNames with
      | none => True
      | some l => ∀ x ∈ l, ∃ s, x = HolFfiName.extCall s)
    (hgi : goodInitState mc ms bytes cbspace t m
      (fun w => decide (t.regs (StackNames.findNameSpt c.stackConf.regNames 2) ≤ w ∧
        w < t.regs (StackNames.findNameSpt c.stackConf.regNames 4)) || bitmapsDm w) sdm)
    (hffi : ltconf.ffiNames = some mc.ffiNames)
    (hmmio : ∀ i, mmioPcsMinIndex mc.ffiNames = some i →
      ltconf.shmemExtra.map (fun rec => (mc.target.getPc ms).toNat + rec.entryPc) =
          (mc.ffiEntryPcs.map BitVec.toNat).drop i ∧
        mc.mmioInfo = List.zip ((List.range ltconf.shmemExtra.length).map (fun index => index + i))
          (ltconf.shmemExtra.map fun rec => (rec.nbytes,
            HolAddr.addr rec.addrReg (BitVec.ofNat width rec.addrOff),
            rec.reg, BitVec.ofNat width rec.exitPc + mc.target.getPc ms)) ∧
        cbspace + bytes.length + ffiOffset * (i + 3) < 2 ^ width)
    (hsource : pancakeGoodCodeHOL panCode = true) :
    let regNames := c.stackConf.regNames
    let r1 := StackNames.findNameSpt regNames 2
    let r2 := StackNames.findNameSpt regNames 4
    let heapStackDm : BitVec width → Bool := fun w => decide (t.regs r1 ≤ w ∧ w < t.regs r2)
    let sp := mc.target.config.regCount - (mc.target.config.avoidRegs.length + 3)
    let maxHeap := 2 * DataToWord.maxHeapLimit width c.dataConf - 1
    let labst := LabToTarget.makeInit (C := LabToTarget.Config) mc ffi t m
      (fun a => (heapStackDm a || bitmapsDm a) && holByteAligned a)
      (fun a => sdm a && holByteAligned a) ms
      (StackToLab.compile c.stackConf c.dataConf maxHeap sp mc.target.config.addrOffset p)
      (LabToTarget.compile mc.target.config (LabFuse.notForeign regNames))
      (mc.target.getPc ms + BitVec.ofNat width bytes.length) cbspace
      (fun _ => (ltconf, StackToLab.compileNoStubs c.stackConf.layout regNames c.stackConf.jump
        mc.target.config.addrOffset sp []))
    SemanticsPropsHOL.implementsPrimeHOL true (machineSemHOL mc ffi ms)
      (fun b => b = LabSem.semantics labst) :=
  panToTargetMachineLabOfGoodCode c mc ffi t m bitmapsDm sdm ms bytes cbspace panCode col wprog
    bitmaps wconf fs p ltconf hcfg hmc hinit hisa hwtw hwts hlab hnodup hffiOk hgi hffi hmmio
    (panToTargetGoodCodeFromSource (β := Nat) c mc panCode col wprog bitmaps wconf fs p hcfg hmc.1
      hisa hwtw hwts hnodup hsource)

/-- The composition step of the HOL proof (line 1316, `SUBSET_TRANS` with
`implements'` unfolded): when the machine semantics implements the lab behaviour
precisely and the lab behaviour lies in `extend_with_resource_limit' prec {w}` for a
non-`Fail` source behaviour `w`, every machine behaviour does (Flapjack
infrastructure). -/
theorem panToTargetMachineSemExtend (machine : SemanticsPropsHOL.BehaviourSetHOL)
    (lab w : HolBehaviour) (precise : Bool) (hw : w ≠ .fail)
    (himpl : SemanticsPropsHOL.implementsPrimeHOL true machine (fun b => b = lab))
    (hlab : SemanticsPropsHOL.extendWithResourceLimitPrimeHOL precise (fun b => b = w) lab) :
    ∀ b, machine b → SemanticsPropsHOL.extendWithResourceLimitPrimeHOL precise (fun b => b = w) b := by
  intro b hb
  have hlabnf : lab ≠ .fail := extendPrime_singleton_ne_fail precise w lab hlab hw
  have := himpl (fun h => hlabnf h.symm) b hb
  simp only [SemanticsPropsHOL.extendWithResourceLimitPrimeHOL, ite_true] at this
  rw [this]
  exact hlab

end Flapjack.Pancake.Proofs.PanToTarget
