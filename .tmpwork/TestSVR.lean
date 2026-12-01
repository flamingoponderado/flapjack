module

public import Flapjack.Compiler.Backend.ClosNumber.Proofs.ValueRelation

@[expose] public section

namespace Flapjack.Compiler.Backend.ClosNumber

theorem test_simpleValRel (maxApp : Nat) : ClosProps.simpleValRel (ValueRel maxApp) := by
  simp [ClosProps.simpleValRel, ValueRel]

end Flapjack.Compiler.Backend.ClosNumber
