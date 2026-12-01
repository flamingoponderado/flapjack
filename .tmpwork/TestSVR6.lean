module

public import Flapjack.Compiler.Backend.ClosNumber.Proofs.ValueRelation
import Aesop

@[expose] public section

namespace Flapjack.Compiler.Backend.ClosNumber

theorem test_w1 (maxApp : Nat) (x : ClosSem.Value) (p : BitVec 64) :
    ValueRel maxApp x (.word64 p) ↔ x = .word64 p := by
  aesop (add safe constructors ValueRel) (add unsafe cases ValueRel)

end Flapjack.Compiler.Backend.ClosNumber
