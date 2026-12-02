module

public import Flapjack.Compiler.Encoders.AsmSem.Step

@[expose] public section

/-! Determinism of the assembly step (`asmPropsScript.sml:12-16`). The
statement keeps HOL's binder order and its single conjunction premise as one
hypothesis; it inherits the IEEE real rendering of fpUpd through asmUpd
(reals_as_rational_cuts, SOUNDNESS item 8). -/
namespace Flapjack.Compiler.Encoders.AsmProps
open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Encoders.AsmSem

/-- Original `asm_deterministic` (`asmPropsScript.sml:12`): two successful
assembly steps from the same state with the same instruction agree. -/
@[hol "cakeml/compiler/encoders/asm/asmPropsScript.sml" "asm_deterministic"
  (words_as_type_indexed_bitvec)]
theorem asmStep_deterministic {width : Nat} [NeZero width] (c : AsmConfigExact width)
    (i : HolAsm width) (s1 s2 s3 : AsmState width)
    (h : asmStep c s1 i s2 ∧ asmStep c s1 i s3) :
    s2 = s3 := by
  obtain ⟨h2, h3⟩ := h
  exact h2.2.2.2.2.1.symm.trans h3.2.2.2.2.1

end Flapjack.Compiler.Encoders.AsmProps
