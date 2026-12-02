import Flapjack
open Flapjack.Compiler.Backend.ClosProps

namespace Flapjack.Compiler.Backend.ClosProps

example (tr : BackendCommon.Tra) (dest : Nat) (args : List ClosLang.Exp)
    (h : ¬none = some false)
    (ihrec : appCallDests none args = appCallDests (some false) args ∪ appCallDests (some true) args) :
    appCallDests none [ClosLang.Exp.call tr 0 dest args] =
      appCallDests (some false) [ClosLang.Exp.call tr 0 dest args] ∪
        appCallDests (some true) [ClosLang.Exp.call tr 0 dest args] := by
  rw [appCallDests, appCallDests, appCallDests]
  rw [if_neg h, if_pos rfl, if_neg (by simp), ihrec]
  simp only [Set.union_assoc, Set.union_left_comm, Set.union_comm, Set.insert_eq]

end Flapjack.Compiler.Backend.ClosProps
