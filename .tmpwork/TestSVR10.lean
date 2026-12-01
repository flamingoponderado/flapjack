module

public import Flapjack.Compiler.Backend.ClosNumber.Proofs.ValueRelation
import Aesop

@[expose] public section

namespace Flapjack.Compiler.Backend.ClosNumber

theorem test_simpleValRel (maxApp : Nat) : ClosProps.simpleValRel (ValueRel maxApp) := by
  simp only [ClosProps.simpleValRel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · aesop (add safe constructors ValueRel) (add unsafe cases ValueRel)
  · aesop (add safe constructors ValueRel) (add unsafe cases ValueRel)
  · aesop (add safe constructors ValueRel) (add unsafe cases ValueRel)
  · aesop (add safe constructors ValueRel) (add unsafe cases ValueRel)
  · aesop (add safe constructors ValueRel) (add unsafe cases ValueRel)
  · intro body arity env args loc x h
    cases h
    simp [ClosProps.isClos]
  · intro index funs env args loc x h
    cases h
    simp [ClosProps.isClos]

end Flapjack.Compiler.Backend.ClosNumber
