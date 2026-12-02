import Flapjack.Misc.NumToHexString
import Flapjack.Misc.Numposrep
import Mathlib.Tactic
open Flapjack
open Flapjack.Basis.Pure.MlString

namespace Flapjack

theorem t (d1 d2 : HolChar) (h1 : holUnhex d1 < 16) (h2 : holUnhex d2 < 16) :
    holL2n 16 (List.map holUnhex ([] ++ [d2] ++ [d1])) < 256 := by
  simp only [List.map_cons, List.map_nil, List.map_append, List.nil_append,
    List.singleton_append]
  simp only [holL2n]
  omega

end Flapjack
