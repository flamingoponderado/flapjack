module

public import Flapjack.Compiler.Backend.BvlHandle.Proofs.VarBound
import Aesop

@[expose] public section

namespace Flapjack.Compiler.Backend.BvlHandle.Proofs
open Flapjack.Compiler.Backend.BvlSem (expsWeight expWeight)
open Flapjack.Compiler.Backend.BvlProps (bVarBound)

theorem test_bVarBound_mono (n : Nat) (expressions : List Bvl.Exp) (m : Nat)
    (premises : bVarBound n expressions ∧ n ≤ m) : bVarBound m expressions := by
  grind [bVarBound]

end Flapjack.Compiler.Backend.BvlHandle.Proofs
