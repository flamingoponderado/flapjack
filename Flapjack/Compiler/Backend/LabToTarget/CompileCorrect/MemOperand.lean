module

public import Flapjack.Compiler.Backend.LabToTarget.CompileCorrect.Control
public import Flapjack.Compiler.Backend.LabToTarget.CompileCorrect.Asm
public import Flapjack.Compiler.Backend.LabToTarget.MemOperandSim

@[expose] public section

/-! The cases of `compile_correct` for the instructions with an operand in memory, which HOL does not
have. `compileCorrect_ext` is like `compileCorrect_asmInst`, `compileCorrect_jumpCmpMem` like
`compileCorrect_jumpCmp`. -/
namespace Flapjack.Compiler.Backend.LabToTarget
open Flapjack Flapjack.Compiler.Encoders Flapjack.Compiler.Encoders.Asm
open Flapjack.Compiler.Encoders.AsmSem Flapjack.Compiler.Encoders.AsmProps
open Flapjack.Compiler.Backend.LabSem Flapjack.Compiler.Backend.Semantics.TargetProps
open Flapjack.Compiler.Backend.LabLang

theorem stateRel_memCtx {width : Nat} [NeZero width] {S Q F : Type}
    {mc : MachineConfig width S Q} {code2 : LabProgHOL width} {labs : Spt (Spt Nat)}
    {p : BitVec width} {s1 : LabSem.State width Config F} {t1 : AsmState width} {ms1 : S}
    (hrel : stateRel (mc, code2, labs, p) s1 t1 ms1) : MemCtx p labs s1 t1 := by
  obtain ⟨-, c2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    c29, c30, c31, -, -, -, -, -, -, -, ht1f, c40, -⟩ := hrel
  exact ⟨c2, c30, c29, c31, ht1f, c40⟩

theorem compileCorrect_ext {width : Nat} [NeZero width] {S Q F : Type}
    (s1 : LabSem.State width Config F) (e : AsmExt) (bytes : List (BitVec 8)) (n : Nat)
    (hclock : s1.clock ≠ 0) (hfetch : asmFetch s1 = some (.asm (.asmi (.ext e)) bytes n))
    (ih : ¬ (asmExt e s1).failed → CompileCorrectFor S Q (incPc (decClock (asmExt e s1)))) :
    CompileCorrectFor S Q s1 := by
  rintro res mc s2 code2 labs t1 ms1 p ⟨ht, hev, hres, hec, hrel⟩
  rw [evaluate] at hev
  simp only [hclock, ↓reduceIte, hfetch] at hev
  by_cases hf : (asmExt e s1).failed = true
  · simp only [hf, ↓reduceIte, Prod.mk.injEq] at hev; exact absurd hev.1.symm hres
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hev
    obtain ⟨bytes', len', hok, hmem, hpos, hdis⟩ :=
      fetchedAsmLine hrel hfetch (by intro op re a h; cases h)
    simp only [lineOk, cbwToAsmHOL] at hok
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      c29, c30, -, -, -, -, -, -, -, hs1f, ht1f, -, htpc, -⟩ := id hrel
    obtain ⟨htf, hout, hregrel, hfprel, hmemrel⟩ := asmExt_sim (stateRel_memCtx hrel) e hf
    have hupd := updPc_extUpd_eq e t1 (t1.pc + BitVec.ofNat width bytes'.length) ht1f htf
    obtain ⟨l, ms2, hl⟩ := stepNopOfLine s1.ffi hrel hec (.ext e) bytes' hmem hok.1 hok.2.2 hdis
      (by simpa [asmUpd, AsmSem.updPc] using htf)
      (fun a ha => by simpa [asmUpd, AsmSem.updPc] using hout a ha) (by intro x h; cases h)
    have htrel := (hl 0).2.2.1
    simp only [asmUpd, hupd] at htrel
    have hrel' := stateRel_shiftInterfer _ _ _ _ _ _ _ l
      (stateRel_frame hrel (asmExt e s1).regs (asmExt e s1).fpRegs (asmExt e s1).memory
        (s1.pc + 1) (s1.clock - 1) (extUpd e t1).regs (extUpd e t1).fpRegs (extUpd e t1).mem _
        htrel hregrel hfprel hmemrel hout
        (by rw [htpc, hpos, BitVec.add_assoc, ← BitVec.ofNat_add]))
    rw [incPc_decClock_asmExt_eq e s1 hs1f hf] at hev ih
    exact compileCorrect_step
      (s1' := { s1 with
          regs := (asmExt e s1).regs, fpRegs := (asmExt e s1).fpRegs
          memory := (asmExt e s1).memory, pc := s1.pc + 1, clock := s1.clock - 1 })
      ht hec hclock (fun k => ⟨(hl k).1, (hl k).2.1⟩) (hl 0).2.2.2
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hrel' hev hres (ih hf)

theorem compileCorrect_jumpCmpMem {width : Nat} [NeZero width] {S Q F : Type}
    (s1 : LabSem.State width Config F) (cmp : HolCmp) (operands : MemCompare)
    (jt : Lab) (w : BitVec width) (bytes : List (BitVec 8)) (n : Nat) (hclock : s1.clock ≠ 0)
    (hfetch : asmFetch s1 = some (.labAsm (.jumpCmpMem cmp operands jt) w bytes n))
    (ihFalse : memCompare cmp operands s1 = some false →
      CompileCorrectFor S Q (incPc (decClock s1)))
    (ihTrue : ∀ pc, memCompare cmp operands s1 = some true →
      getPcValue jt s1 = some pc → CompileCorrectFor S Q (updPc pc (decClock s1))) :
    CompileCorrectFor S Q s1 := by
  rintro res mc s2 code2 labs t1 ms1 p ⟨ht, hev, hres, hec, hrel⟩
  rw [evaluate] at hev
  simp only [hclock, ↓reduceIte, hfetch] at hev
  obtain ⟨w', bytes', len', hok, hmem, hpos, hdis⟩ := fetchedLabAsmLine hrel hfetch
  have hv := lineOk_labelTarget _ _ _ _ _ _ _ _
    (Or.inr (Or.inr (Or.inr ⟨cmp, operands, jt, rfl⟩))) hok
  simp only [getLabel, labInst] at hv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, c29, c30, c31, -, -, -, -, -, -, -, ht1f, -, htpc, -⟩ := id hrel
  cases hc : memCompare cmp operands s1 with
  | none => simp only [hc, Prod.mk.injEq] at hev; exact absurd hev.1.symm hres
  | some b =>
    have hokc : asmMemCompareOk cmp operands mc.target.config = true := by
      have := hv.2.2
      simp only [asmOkExact, Bool.and_eq_true] at this
      exact this.2
    obtain ⟨hnf, htc⟩ := memCompare_sim (stateRel_memCtx hrel) hokc hc
    -- the comparison changes nothing
    have hst : (memCompareValues operands t1).2 = t1 := by
      rw [memCompareValues_state, hnf, ← ht1f]
    have hupd : ∀ l pc, asmUpd (.jumpCmpMem cmp operands l) pc t1 =
        if b then jumpToOffset l t1 else AsmSem.updPc pc t1 := by
      intro l pc
      have h : asmUpd (.jumpCmpMem cmp operands l) pc t1 =
          if wordCmpHOL cmp (memCompareValues operands t1).1.1 (memCompareValues operands t1).1.2
          then jumpToOffset l (memCompareValues operands t1).2
          else AsmSem.updPc pc (memCompareValues operands t1).2 := rfl
      rw [h, hst, htc]
    cases b with
    | false =>
      simp only [hc] at hev
      simp only [Bool.false_eq_true, ↓reduceIte] at hupd
      obtain ⟨l, ms2, hl⟩ := stepNopOfLine s1.ffi hrel hec _ bytes' hmem hv.1 hv.2.2 hdis
        (by simp [hupd, AsmSem.updPc, ht1f]) (fun _ _ => by simp [hupd, AsmSem.updPc])
        (by intro x h; cases h)
      have htrel := (hl 0).2.2.1
      have hnewpc : t1.pc + BitVec.ofNat width bytes'.length =
          p + BitVec.ofNat width (posVal (s1.pc + 1) 0 code2) := by
        rw [htpc, hpos, BitVec.ofNat_add, BitVec.add_assoc]
      simp only [hupd, AsmSem.updPc, hnewpc] at htrel
      have hrel' := stateRel_shiftInterfer _ _ _ _ _ _ _ l
        (stateRel_frame hrel s1.regs s1.fpRegs s1.memory (s1.pc + 1) (s1.clock - 1) t1.regs
          t1.fpRegs t1.mem _ htrel c30 c29 (fun x hx => (c31 x hx).2.2) (fun _ _ => rfl) rfl)
      exact compileCorrect_step (s1' := incPc (decClock s1)) ht hec hclock
        (fun k => ⟨(hl k).1, (hl k).2.1⟩) (hl 0).2.2.2
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hrel' hev hres (ihFalse hc)
    | true =>
      simp only [hc] at hev
      simp only [↓reduceIte] at hupd
      cases hpc : getPcValue jt s1 with
      | none => simp only [hpc, Prod.mk.injEq] at hev; exact absurd hev.1.symm hres
      | some pc =>
        simp only [hpc] at hev
        obtain ⟨hfind, -⟩ := findPos_of_getPcValue hrel jt pc hpc
        simp only [hfind] at hv
        obtain ⟨l, ms2, hl⟩ := stepOfLine s1.ffi hrel hec _ bytes' hmem hv.1 hv.2.2 hdis
          (by simp [hupd, jumpToOffset, AsmSem.updPc, ht1f])
        have htrel := (hl 0).2.2.1
        have hnewpc : t1.pc + (BitVec.ofNat width (posVal pc 0 code2) -
            BitVec.ofNat width (posVal s1.pc 0 code2)) =
            p + BitVec.ofNat width (posVal pc 0 code2) := by
          rw [htpc]; ring
        simp only [hupd, jumpToOffset, AsmSem.updPc, hnewpc] at htrel
        have hrel' := stateRel_shiftInterfer _ _ _ _ _ _ _ l
          (stateRel_frame hrel s1.regs s1.fpRegs s1.memory pc (s1.clock - 1) t1.regs t1.fpRegs
            t1.mem _ htrel c30 c29 (fun x hx => (c31 x hx).2.2) (fun _ _ => rfl) rfl)
        exact compileCorrect_step (s1' := LabSem.updPc pc (decClock s1)) ht hec hclock
          (fun k => ⟨(hl k).1, (hl k).2.1⟩) (hl 0).2.2.2
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hrel' hev hres (ihTrue pc hc hpc)

end Flapjack.Compiler.Backend.LabToTarget
