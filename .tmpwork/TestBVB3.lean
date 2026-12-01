module

public import Flapjack.Compiler.Backend.BvlHandle.Proofs.VarBound

@[expose] public section

namespace Flapjack.Compiler.Backend.BvlHandle.Proofs
open Flapjack.Compiler.Backend.BvlSem (expsWeight expWeight)
open Flapjack.Compiler.Backend.BvlProps (bVarBound)

example (n : Nat) (x : Bvl.Exp) (m : Nat) (bound : bVarBound n [x]) (le : n ≤ m) :
    bVarBound m [x] := by
  cases x with
  | var index => simp only [bVarBound] at bound ⊢
    omega
  | force location index => simp only [bVarBound] at bound ⊢
    omega
  | op operation args => simp only [bVarBound] at bound ⊢
    sorry
  | _ => sorry

end Flapjack.Compiler.Backend.BvlHandle.Proofs
