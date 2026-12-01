module

public import Flapjack.Compiler.Backend.BvlHandle.Proofs.VarBound
import Aesop

@[expose] public section

namespace Flapjack.Compiler.Backend.BvlHandle.Proofs
open Flapjack.Compiler.Backend.BvlSem (expsWeight expWeight)
open Flapjack.Compiler.Backend.BvlProps (bVarBound)

example (n : Nat) (body : Bvl.Exp) (m : Nat) (bound : bVarBound n [Bvl.Exp.tick body]) (le : n ≤ m) :
    bVarBound m [Bvl.Exp.tick body] := by
  grind [bVarBound]

end Flapjack.Compiler.Backend.BvlHandle.Proofs
