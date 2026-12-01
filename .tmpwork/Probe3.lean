import Flapjack.Compiler.Backend.Semantics.ClosSem.State
import Flapjack.Misc.ShiftSeq

namespace Flapjack.Compiler.Backend.ClosSem

def probe4 (s : State Nat Nat) : State Nat Nat :=
  { s with clock := 1, compileOracle := holShiftSeq 1 s.compileOracle,
    maxApp := 2 }

end Flapjack.Compiler.Backend.ClosSem
