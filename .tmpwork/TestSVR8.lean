module

public import Flapjack.Compiler.Backend.ClosNumber.Proofs.ValueRelation
import Aesop

@[expose] public section

namespace Flapjack.Compiler.Backend.ClosNumber

theorem test_simpleValRel (maxApp : Nat) : ClosProps.simpleValRel (ValueRel maxApp) := by
  simp only [ClosProps.simpleValRel]
  aesop (add safe constructors ValueRel) (add unsafe cases ValueRel)
  all_goals cases ‹ValueRel _ _ _›
  all_goals simp [ClosProps.isClos]

end Flapjack.Compiler.Backend.ClosNumber
