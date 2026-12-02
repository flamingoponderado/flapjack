import Flapjack

namespace Flapjack.Compiler.Encoders.AsmSem

open Flapjack Flapjack.Compiler.Encoders.Asm

theorem asmStep_deterministic {width : Nat} [NeZero width] (c : AsmConfigExact width)
    (i : HolAsm width) (s1 s2 s3 : AsmState width)
    (h : asmStep c s1 i s2 ∧ asmStep c s1 i s3) :
    s2 = s3 := by
  obtain ⟨h2, h3⟩ := h
  exact h2.2.2.2.2.1.symm.trans h3.2.2.2.2.1

end Flapjack.Compiler.Encoders.AsmSem
