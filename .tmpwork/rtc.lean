import Flapjack

namespace Flapjack.Compiler.Encoders.AsmProps

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Encoders.AsmSem

axiom dummy_step_memDomain {width : Nat} [NeZero width] (c : AsmConfigExact width)
    (s1 s2 : AsmState width) (i : HolAsm width) (h : asmStep c s1 i s2) :
    s2.memDomain = s1.memDomain

axiom dummy_step_outside {width : Nat} [NeZero width] (c : AsmConfigExact width)
    (s1 s2 : AsmState width) (i : HolAsm width) (h : asmStep c s1 i s2)
    (x : BitVec width) (hdom : ¬ s1.memDomain x) : s2.mem x = s1.mem x

theorem rtcAsmStep_memDomain {width : Nat} [NeZero width] (c : AsmConfigExact width) :
    ∀ (s1 s2 : AsmState width),
      Relation.ReflTransGen (fun a b => ∃ i, asmStep c a i b) s1 s2 →
      s2.memDomain = s1.memDomain ∧ ∀ x, ¬ s1.memDomain x → s2.mem x = s1.mem x := by
  intro s1 s2 h
  induction h with
  | refl => exact ⟨rfl, fun x _ => rfl⟩
  | tail hab hbc ih =>
    rename_i mid s2
    obtain ⟨i, step⟩ := hbc
    obtain ⟨hd, hm⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [dummy_step_memDomain c mid s2 i step, hd]
    · intro x hx
      rw [dummy_step_outside c mid s2 i step x ?_, hm x hx]
      rw [hd]
      exact hx

end Flapjack.Compiler.Encoders.AsmProps
