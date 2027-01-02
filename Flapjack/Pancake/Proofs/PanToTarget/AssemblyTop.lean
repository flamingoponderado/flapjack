module

public import Flapjack.Pancake.Proofs.PanToTarget.CompileSemanticsStatement
public import Flapjack.Pancake.Proofs.PanToTarget.AssemblyTopResource
public import Flapjack.Pancake.Proofs.PanToTarget.AssemblyMachineToLab
public import Flapjack.Pancake.Proofs.PanToTarget.AssemblyLabToTarget
public import Flapjack.Pancake.Proofs.PanToWord.CompileProgInstOkLess

@[expose] public section


/-!
# `pan_to_target_compile_semantics`: final assembly

The complete proof of the statement interface `PanToTargetCompileSemanticsStatement`
(`pan_to_targetProofScript.sml:1257-2506`): `compile_prog_max` and `pan_installed`
are unfolded into the stage inputs; `pan_to_word_every_inst_ok_less` supplies the
instruction validity, the machine-to-lab stage (`lab_to_target` `semantics_compile`)
relates the machine semantics to the lab semantics of the initial lab state, and the
lab-state chain with the resource-limit stage concludes.

`PanToTargetCompileSemanticsStatement` is the untagged statement interface; as in HOL,
`pan_installed` receives `s.memaddrs`/`s.sh_memaddrs` directly on the same predicate
carrier. The tagged `panToTargetCompileSemantics` below states the HOL theorem itself.
-/

namespace Flapjack.Pancake.Proofs.PanToTarget

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Backend
open Flapjack.Compiler.Backend.BackendProof Flapjack.Basis.Pure.MlString
open Flapjack.Pancake.PanLang Flapjack.SemanticsPropsHOL

open Classical StackToLab.Proofs.FullMakeInitSemantics LabToTarget in
/-- What the proof needs about the loaded program: the memory and the registers satisfy
`good_init_state`, and there is a start state for the initial lab state. `p` is the StackLang
program and `ltconf` the `lab_to_target` configuration of `compile_prog_max`. Flapjack
infrastructure: both `pan_installed` (`programStart_of_panInstalled`) and `panInstalledWords`
give it. -/
def ProgramStart {width : Nat} [NeZero width] {S Q σ : Type} (c : Backend.Config)
    (mc : MachineConfig width S Q) (s : PanSemStateFiniteExact width σ) (ffi : HolFfiState σ)
    (ms : S) (bytes : List (BitVec 8)) (cbspace : Nat) (bitmaps : List (BitVec width))
    (dataSp : Nat) (p : List (Nat × StackLang.HolProg width)) (ltconf : LabToTarget.Config) :
    Prop :=
  ∃ (t : AsmState width) (m : BitVec width → WordLocW width) (bitmapsDm sdm : BitVec width → Bool)
    (memory : Prop) (sst x : StackSemStateFiniteExact width LabToTarget.Config σ),
    let dm : BitVec width → Bool := fun w =>
      decide (t.regs (StackNames.findNameSpt c.stackConf.regNames 2) ≤ w ∧
        w < t.regs (StackNames.findNameSpt c.stackConf.regNames 4)) || bitmapsDm w
    let labst := initialLab c mc ffi t m dm sdm ms (LabToTarget.compile mc.target.config) bytes
      cbspace ltconf p
    (∀ a, s.memaddrs a → m a = wlabWlocExact (s.memory a)) ∧
    goodInitState mc ms bytes cbspace t m dm sdm ∧
    s.shMemaddrs = (fun a => sdm a = true ∧ holByteAligned a = true) ∧
    ltconf.ffiNames = some mc.ffiNames ∧
    (∀ i, mmioPcsMinIndex mc.ffiNames = some i →
      ltconf.shmemExtra.map (fun rec => (mc.target.getPc ms).toNat + rec.entryPc) =
          (mc.ffiEntryPcs.map BitVec.toNat).drop i ∧
        mc.mmioInfo = List.zip ((List.range ltconf.shmemExtra.length).map (fun index => index + i))
          (ltconf.shmemExtra.map fun rec => (rec.nbytes,
            HolAddr.addr rec.addrReg (BitVec.ofNat width rec.addrOff),
            rec.reg, BitVec.ofNat width rec.exitPc + mc.target.getPc ms)) ∧
        cbspace + bytes.length + ffiOffset * (i + 3) < 2 ^ width) ∧
    AssumptionsWith memory c.stackConf c.dataConf
      (2 * DataToWord.maxHeapLimit width c.dataConf - 1)
      (mc.target.config.regCount - (mc.target.config.avoidRegs.length + 3))
      mc.target.config.addrOffset p labst
      (fun k => decide (k ∈ mc.calleeSavedRegs)) (fun _ => (ltconf, [], [])) ∧
    StartResult c.stackConf c.dataConf
      (2 * DataToWord.maxHeapLimit width c.dataConf - 1)
      (mc.target.config.regCount - (mc.target.config.avoidRegs.length + 3))
      mc.target.config.addrOffset bitmaps p labst
      (fun k => decide (k ∈ mc.calleeSavedRegs)) dataSp (fun _ => (ltconf, [], [])) sst x

open Classical in
/-- The compiler correctness statement from any `installed` that gives a `ProgramStart`
(Flapjack proof assembly, shared by `panToTargetCompileSemantics` and
`panToTargetCompileSemanticsWords`). -/
theorem panToTargetCompileSemanticsStatementWith_proof {width : Nat} [NeZero width]
    {S Q σ : Type}
    (c : Backend.Config) (mc : MachineConfig width S Q) (pan_code : List (DeclHOL width))
    (bytes : List (BitVec 8)) (bitmaps : List (BitVec width)) (c' : Backend.Config)
    (stack_max : Option Nat) (s : PanSemStateFiniteExact width σ) (ffi : HolFfiState σ)
    (ms : S) (globals_size heap_len : Nat) (adj_ptr2 adj_ptr4 : BitVec width)
    (cbspace data_sp : Nat) (start : MlS) (installed : Prop)
    (hinstalled : ∀ col wprog wconf fs p,
      backendConfigOk mc.target.config c → LabToTarget.mcConfOk mc →
      mcInitOk mc.target.config c mc → mc.target.config.isa ≠ .ag32 →
      ((functionsHOL pan_code).map Prod.fst).Nodup →
      WordToWord.compile c.wordToWordConf mc.target.config
        (panToWordCompileProgHOL mc.target.config.isa pan_code) = (col, wprog) →
      WordToStack.Native.compileNative mc.target.config false wprog =
        (bitmaps, wconf, fs, p) →
      installed → ProgramStart c mc s ffi ms bytes cbspace bitmaps data_sp p c'.labConf) :
    PanToTargetCompileSemanticsStatementWith c mc pan_code bytes bitmaps c' stack_max s ffi ms
      globals_size heap_len adj_ptr2 adj_ptr4 start installed := by
  rintro ⟨hcomp, hgood, hparams, hnodup, hcode, hlocals, hglobals, heids, heshapes, hcfg, hmc,
    hinit, hisa, -, hsize, hlt, hbase, halloc, hheapLen, htop, hglobLe, hmemaddrs, halign,
    rfl, rfl, hlo, hhi, hheap, hheapLt, hffi, hbe, hffiOk, hinst, hstart, hfail⟩ b hb
  obtain ⟨col, wprog, wconf, fs, p, ltconf, hwtw, hwts, hlab, rfl, hmax⟩ :=
    compileProgMax_some c mc pan_code bytes bitmaps _ stack_max hcomp
  obtain ⟨t, m, bitmapsDm, sdm, memory, sst, x, hpm, hgi, hsdm, hffiN, hmmio, hA, hst⟩ :=
    hinstalled col wprog wconf fs p hcfg hmc hinit hisa hnodup hwtw hwts hinst
  -- `pan_to_word_every_inst_ok_less` (stage .20), from `pancake_good_code`
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hao, -, hbo, -⟩ := id hcfg
  have hz := good_dimindex_0w_8w hmc.1
  have hevery := PanToWord.panToWordEveryInstOkLess mc.target.config pan_code _ rfl
    (hbo 0 ⟨hz.2, hz.1⟩) hao hgood
  -- the machine-to-lab stage (`lab_to_target` `semantics_compile`)
  have hA4 := panToTargetMachineLab c mc ffi t m bitmapsDm sdm ms bytes cbspace pan_code col
    wprog bitmaps wconf fs p ltconf hcfg hmc hisa hwtw hwts hlab hnodup hffiOk hgi hffiN hmmio
    hevery
  -- the lab-state chain with the resource-limit stage
  have hres := panToTargetLabSemanticsResource (C := LabToTarget.Config) c mc ffi t m _ sdm ms
    (LabToTarget.compile mc.target.config) bytes cbspace ltconf pan_code col wprog
    bitmaps wconf fs p data_sp s start globals_size heap_len stack_max hcfg hmc hisa hwtw
    hwts hmax hnodup (fun a h => hpm a (of_decide_eq_true h)) hgi
    (by funext a; rw [hsdm]; simp only [Bool.decide_and, Bool.decide_eq_true]) hA hst hbase
    hlt hlo hhi hheap hheapLt halign hbe hffi hheapLen hglobLe hmemaddrs htop hstart hsize hparams
    halloc hcode hglobals hlocals heids heshapes hfail
  have hlabne := extendPrime_singleton_ne_fail _ _ _ hres hfail
  have hb' := hA4 (fun h => hlabne h.symm) b hb
  simp only [extendWithResourceLimitPrimeHOL, ite_true] at hb'
  rw [hb']
  exact hres

/-- `pan_installed` gives a `ProgramStart` (HOL lines 1440-1585: the hypotheses of
`full_make_init_semantics`, and its success). -/
theorem programStart_of_panInstalled {width : Nat} [NeZero width] {S Q σ : Type}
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
    (hinst : panInstalled bytes cbspace bitmaps data_sp ltconf.ffiNames
      (heapRegs c.stackConf.regNames) mc ltconf.shmemExtra ms
      (wlabWlocExact ∘ s.memory) s.memaddrs s.shMemaddrs) :
    ProgramStart c mc s ffi ms bytes cbspace bitmaps data_sp p ltconf := by
  obtain ⟨t, m, bitmapPtr, bitmapsDm, sdm, hpm, hgi, hsdm, a1, a2, a3, hle, hbig, hdisj, m0, m1,
    m2, m3, m4, hstar, hffiN, hmmio⟩ := hinst
  have hA := panToTargetFullMakeInitAssumptions (C := LabToTarget.Config) c mc ffi t m bitmapPtr
    bitmapsDm sdm ms (LabToTarget.compile mc.target.config) bytes cbspace ltconf pan_code col wprog
    bitmaps wconf fs p data_sp hcfg hmc hinit hisa hwtw hwts hnodup
    ⟨a1, a2, a3, hle, hbig, hdisj, m0, m1, m2, m3, m4, hstar⟩
  obtain ⟨x, -, hst⟩ :=
    StackToLab.Proofs.FullMakeInitSemantics.startResult_of_fullMakeInit rfl hA
  exact ⟨t, m, bitmapsDm, sdm, _, _, x, hpm, hgi, hsdm, hffiN, hmmio, hA, hst⟩

/-- The statement interface `PanToTargetCompileSemanticsStatement` holds for every input
(Flapjack proof assembly; the tagged `panToTargetCompileSemantics` below states the HOL
theorem itself). -/
theorem panToTargetCompileSemanticsStatement_proof {width : Nat} [NeZero width] {S Q σ : Type}
    (c : Backend.Config) (mc : MachineConfig width S Q) (pan_code : List (DeclHOL width))
    (bytes : List (BitVec 8)) (bitmaps : List (BitVec width)) (c' : Backend.Config)
    (stack_max : Option Nat) (s : PanSemStateFiniteExact width σ) (ffi : HolFfiState σ)
    (ms : S) (globals_size heap_len : Nat) (adj_ptr2 adj_ptr4 : BitVec width)
    (cbspace data_sp : Nat) (start : MlS) :
    PanToTargetCompileSemanticsStatement c mc pan_code bytes bitmaps c' stack_max s ffi ms
      globals_size heap_len adj_ptr2 adj_ptr4 cbspace data_sp start :=
  panToTargetCompileSemanticsStatementWith_proof c mc pan_code bytes bitmaps c' stack_max s ffi ms
    globals_size heap_len adj_ptr2 adj_ptr4 cbspace data_sp start _
    fun _ _ _ _ _ hcfg hmc hinit hisa hnodup hwtw hwts hinst =>
      programStart_of_panInstalled hcfg hmc hinit hisa hnodup hwtw hwts hinst

namespace TopWitness

/-- Canonical roundtrip for the four `panSem` state finite maps named by the theorem
(re-export of the reviewed `PanSemStateFiniteExact` witness). -/
theorem holFmapAsFiniteSupportRelationWitness_PanSemStateFiniteExact
    {width : Nat} [NeZero width] {σ : Type} :
    (∀ (state : PanSemStateExact width σ) (h : state.FiniteSupport),
      (PanSemStateFiniteExact.ofExact state h).toExact = state) ∧
    (∀ state : PanSemStateFiniteExact width σ,
      PanSemStateFiniteExact.ofExact state.toExact state.toExact_finiteSupport = state) :=
  PanSemStateFiniteExact.holFmapAsFiniteSupportWitness

end TopWitness

/-- HOL `pan_to_target_compile_semantics` (`pan_to_targetProofScript.sml:1256-1300`).
HOL's free variables are explicit in their order of appearance (typed capture
`pan_to_target_compile_semantics_statement_replay`); every constituent is its reviewed
port (`compile_prog_max`, `pancake_good_code`, `backend_config_ok`, `mc_conf_ok`,
`mc_init_ok`, `pan_installed` with the panSem predicate domains, `read_limits`,
`option_lt`, `extend_with_resource_limit'`, `machine_sem`, `semantics_decls`,
`bytes_in_word`, ...).  `0w <₊ x` and `x ≤₊ y` are unsigned `BitVec` order, `dimword (:α)`
is `2 ^ width`, `dimindex (:α)` is `width`, `shift (:α)` is `wordShiftAmount width`,
`OPTION_ALL (EVERY P)` is the `Option` match, and `machine_sem ⊆ X` is membership for
every machine behaviour.  The `panSem` state's `code`/`locals`/`globals`/`eshapes` are the
reviewed finite-support maps. -/
@[hol "cakeml/pancake/proofs/pan_to_targetProofScript.sml" "pan_to_target_compile_semantics"
  (fmap_as_finite_support_relation :=
    [PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals, PanSemStateFiniteExact.code,
      PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
theorem panToTargetCompileSemantics {width : Nat} [NeZero width] {S Q : Type} {σ : Type}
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
    panInstalled bytes cbspace bitmaps data_sp c'.labConf.ffiNames
      (heapRegs c.stackConf.regNames) mc c'.labConf.shmemExtra ms
      (wlabWlocExact ∘ s.memory) s.memaddrs s.shMemaddrs ∧
    start = ofString "main" ∧
    PanSemStateFiniteExact.semanticsDecls s start pan_code ≠ HolBehaviour.fail →
    ∀ b, machineSemHOL mc ffi ms b →
      extendWithResourceLimitPrimeHOL
        (optionLt stack_max (some (readLimits mc.target.config c mc ms).1))
        (fun b' => b' = PanSemStateFiniteExact.semanticsDecls s start pan_code) b :=
  panToTargetCompileSemanticsStatement_proof c mc pan_code bytes bitmaps c' stack_max s ffi ms
    globals_size heap_len adj_ptr2 adj_ptr4 cbspace data_sp start

end Flapjack.Pancake.Proofs.PanToTarget
