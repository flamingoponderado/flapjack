import Flapjack
open Flapjack.Compiler.Backend.ClosProps

namespace Flapjack.Compiler.Backend.ClosProps

example (a : BackendCommon.Tra) (a1 : ClosLang.Op) (xs : List ClosLang.Exp)
    (ih : appCallDests none xs = appCallDests (some false) xs ∪ appCallDests (some true) xs) :
    appCallDests none [ClosLang.Exp.op a a1 xs] =
      appCallDests (some false) [ClosLang.Exp.op a a1 xs] ∪
        appCallDests (some true) [ClosLang.Exp.op a a1 xs] := by
  simp only [appCallDests]
  exact ih

example (x y : ClosLang.Exp) (xs : List ClosLang.Exp)
    (ih1 : appCallDests none [x] = appCallDests (some false) [x] ∪ appCallDests (some true) [x])
    (ih2 : appCallDests none (y :: xs) =
      appCallDests (some false) (y :: xs) ∪ appCallDests (some true) (y :: xs)) :
    appCallDests none (x :: y :: xs) =
      appCallDests (some false) (x :: y :: xs) ∪ appCallDests (some true) (x :: y :: xs) := by
  rw [appCallDests, appCallDests, appCallDests, ih1, ih2]
  simp only [Set.union_assoc, Set.union_left_comm, Set.union_comm]

end Flapjack.Compiler.Backend.ClosProps
