module

public import Flapjack.Compiler.Backend.ClosNumber.Proofs.ValueRelation
import Aesop

@[expose] public section

namespace Flapjack.Compiler.Backend.ClosNumber

theorem test_simpleValRel (maxApp : Nat) : ClosProps.simpleValRel (ValueRel maxApp) := by
  simp only [ClosProps.simpleValRel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · aesop (add safe constructors ValueRel)
  · aesop (add safe constructors ValueRel)
  · aesop (add safe constructors ValueRel)
  · aesop (add safe constructors ValueRel)
  · intro x p b
    cases b
    · aesop (add safe constructors ValueRel)
    · aesop (add safe constructors ValueRel)
  · intro body arity env args loc x h
    cases h
    trivial
  · intro index funs env args loc x h
    cases h
    trivial

end Flapjack.Compiler.Backend.ClosNumber
