module

public import Flapjack.Compiler.Backend.ClosFvs.Proofs.Primitive
import Aesop

@[expose] public section

namespace Flapjack.Compiler.Backend.ClosFvs
open Flapjack.Compiler.Backend.ClosSem Flapjack.Compiler.Backend.ClosProps

example {C F : Type} :
    simpleStateRel ValueRel (StateRel : State C F → State C F → Prop) := by
  simp only [simpleStateRel]
  grind [StateRel, refLookup_update]

end Flapjack.Compiler.Backend.ClosFvs
