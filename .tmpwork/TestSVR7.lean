module

public import Flapjack.Compiler.Backend.ClosNumber.Proofs.ValueRelation
import Aesop

@[expose] public section

namespace Flapjack.Compiler.Backend.ClosNumber

theorem test_simpleValRel (maxApp : Nat) : ClosProps.simpleValRel (ValueRel maxApp) := by
  simp only [ClosProps.simpleValRel]
  aesop (add safe constructors ValueRel) (add unsafe cases ValueRel)

end Flapjack.Compiler.Backend.ClosNumber
