module

public import Flapjack.Compiler.Backend.ClosNumber.Proofs.ValueRelation

@[expose] public section

namespace Flapjack.Compiler.Backend.ClosNumber

theorem test_word64 (maxApp : Nat) (x : ClosSem.Value) (p : BitVec 64) :
    ValueRel maxApp x (.word64 p) ↔ x = .word64 p := by
  constructor
  · intro h
    cases h
  · intro h
    subst x
    exact .word64 p

theorem test_block (maxApp : Nat) (x : ClosSem.Value) (p : List ClosSem.Value) (n : Nat) :
    ValueRel maxApp x (.block n p) ↔ ∃ xs, x = .block n xs ∧ List.Forall₂ (ValueRel maxApp) xs p := by
  constructor
  · intro h
    cases h
    exact ⟨_, rfl, by assumption⟩
  · intro h
    obtain ⟨xs, rfl, rel⟩ := h
    exact .block n xs p rel

end Flapjack.Compiler.Backend.ClosNumber
