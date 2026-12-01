import Flapjack.Misc.Numposrep
import Flapjack.Basis.Pure.MlString

namespace Flapjack

open Basis.Pure.MlString

def numToHexDigit (n : Nat) : List HolChar :=
  if n < 10 then [BitVec.ofNat 8 (48 + n)]
  else if n < 16 then [BitVec.ofNat 8 (55 + n)]
  else []

def numToHex (n : Nat) : List HolChar :=
  (if n < 16 then [] else numToHex (n / 16)) ++ numToHexDigit (n % 16)
termination_by n
decreasing_by omega

#check @numToHex.eq_1
#check @numToHex.eq_def
#check @holN2l.eq_1
#check @holN2l.eq_def
#print numToHex.eq_1

end Flapjack
