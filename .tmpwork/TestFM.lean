module

public import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSAMoveFrames
import Aesop

@[expose] public section

namespace Flapjack.Compiler.Backend.WordAllocProofs
open Flapjack.Misc.Sptree (Spt sptDomain sptLookup sptDomain_insert_cons_iff sptInter)

-- probe: can grind close the present-lookup branch given the same hypotheses?
example (y na' : Nat) (ys : List Nat) (l' r' ssaL ssaR : Spt Nat)
    (ly : Nat) (memL memR : Nat → Prop)
    (hsome : sptLookup y r' = some ly)
    (agree : ∀ x, x ∈ ys ∧ ¬ sptDomain (sptInter ssaL ssaR) x →
      sptLookup x l' = sptLookup x r') :
    True := by
  grind

end Flapjack.Compiler.Backend.WordAllocProofs
