module

public import Flapjack.Compiler.Backend.PatternExh.Proofs.Soundness
import Aesop

@[expose] public section

namespace Flapjack.Compiler.Backend.PatternExh
open Flapjack PatternCommon PatternSemantics PatternComp

example (constructor : Ctor) (original row : List Pat)
    (refs : HolFiniteMapExact Nat Term) (value : Term) (values fields : List Term)
    (premises : destVal refs value = some (constructor, fields) ∧ row ∈ specRow constructor original) :
    pmatchList refs row (fields ++ values) = pmatchList refs original (value :: values) := by
  obtain ⟨found, member⟩ := premises
  have lenEq := destVal_length refs value constructor fields found
  grind [specRow, pmatchList, pmatch, pand, destVal]

end Flapjack.Compiler.Backend.PatternExh
