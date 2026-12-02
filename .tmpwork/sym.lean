import Flapjack

namespace Flapjack.Compiler.Encoders.AsmProps

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Encoders.AsmSem

theorem symTargetStateRel {width : Nat} [NeZero width] {state projection : Type}
    (t : HolAsmTarget width state projection) (s : AsmState width) (ms : state) :
    targetStateRel t s ms ↔
      t.stateOk ms = true ∧ s.pc = t.getPc ms ∧
      (∀ a, s.memDomain a → s.mem a = t.getByte ms a) ∧
      (∀ i, i < t.config.regCount ∧ t.config.avoidRegs.contains i = false →
        s.regs i = t.getReg ms i) ∧
      (∀ i, i < t.config.fpRegCount → s.fpRegs i = t.getFpReg ms i) := by
  rw [targetStateRel]
  constructor
  · rintro ⟨hok, hpc, hmem, hreg, hfp⟩
    exact ⟨hok, hpc.symm, fun a ha => (hmem a ha).symm,
      fun i hi => (hreg i hi).symm, fun i hi => (hfp i hi).symm⟩
  · rintro ⟨hok, hpc, hmem, hreg, hfp⟩
    exact ⟨hok, hpc.symm, fun a ha => (hmem a ha).symm,
      fun i hi => (hreg i hi).symm, fun i hi => (hfp i hi).symm⟩

theorem asmStep_consts {width : Nat} [NeZero width] (c : AsmConfigExact width)
    (s1 s2 : AsmState width) (i : HolAsm width) (h : asmStep c s1 i s2) :
    s2.memDomain = s1.memDomain ∧ s2.lr = s1.lr ∧ s2.align = s1.align ∧ s2.be = s1.be := by
  obtain ⟨_, _, _, _, hupd, _, _⟩ := h
  rw [← hupd]
  obtain ⟨hb, hl, ha, hd⟩ := asm_consts i _ s1
  exact ⟨hd, hl, ha, hb⟩

theorem rtcAsmStep_consts {width : Nat} [NeZero width] (c : AsmConfigExact width) :
    ∀ (s1 s2 : AsmState width),
      Relation.ReflTransGen (fun a b => ∃ i, asmStep c a i b) s1 s2 →
      s2.memDomain = s1.memDomain ∧ s2.lr = s1.lr ∧ s2.align = s1.align ∧ s2.be = s1.be := by
  intro s1 s2 h
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl⟩
  | tail hab hbc ih =>
    rename_i mid s2
    obtain ⟨i, step⟩ := hbc
    obtain ⟨hd, hl, ha, hb⟩ := ih
    obtain ⟨sd, sl, sa, sb⟩ := asmStep_consts c mid s2 i step
    exact ⟨sd.trans hd, sl.trans hl, sa.trans ha, sb.trans hb⟩

theorem rtcAsmStepConsts {width : Nat} [NeZero width] (s1 s2 : AsmState width)
    (c : AsmConfigExact width)
    (h : Relation.ReflTransGen (fun a b => ∃ i, asmStep c a i b) s1 s2) :
    s2.memDomain = s1.memDomain ∧ s2.lr = s1.lr ∧ s2.align = s1.align ∧ s2.be = s1.be :=
  rtcAsmStep_consts c s1 s2 h

end Flapjack.Compiler.Encoders.AsmProps
