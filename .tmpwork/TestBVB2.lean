module

public import Flapjack.Compiler.Backend.BvlHandle.Proofs.VarBound
import Aesop

@[expose] public section

namespace Flapjack.Compiler.Backend.BvlHandle.Proofs
open Flapjack.Compiler.Backend.BvlSem (expsWeight expWeight)
open Flapjack.Compiler.Backend.BvlProps (bVarBound)

#check @bVarBound.induct

end Flapjack.Compiler.Backend.BvlHandle.Proofs
