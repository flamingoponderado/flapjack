module

public import Flapjack.Compiler.Backend.FlatPattern.Proofs.GlobalInvariants
import Aesop

@[expose] public section

namespace Flapjack.Compiler.Backend.FlatPattern
open Flapjack.Compiler.Backend.BackendCommon FlatLang PatternCommon PatternSemantics
open Flapjack.Compiler.Backend.FlatProps

example (trace : Tra) (todo : List (FlatLang.Pat × FlatLang.Exp))
    (safeMapped : ∀ exp ∈ todo.map Prod.snd, esgcFree exp) :
    esgcFree (naivePatternMatch trace todo) := by
  grind [naivePatternMatch]

end Flapjack.Compiler.Backend.FlatPattern
