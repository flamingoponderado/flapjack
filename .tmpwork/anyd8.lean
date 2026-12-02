import Flapjack
open Flapjack.Compiler.Backend.ClosProps

namespace Flapjack.Compiler.Backend.ClosProps

example (tr : BackendCommon.Tra) (loc : Option Nat) (fn : ClosLang.Exp) (args : List ClosLang.Exp)
    (ih1 : appCallDests none [fn] = appCallDests (some false) [fn] ∪ appCallDests (some true) [fn])
    (ih2 : appCallDests none args = appCallDests (some false) args ∪ appCallDests (some true) args) :
    appCallDests none [ClosLang.Exp.app tr loc fn args] =
      appCallDests (some false) [ClosLang.Exp.app tr loc fn args] ∪
        appCallDests (some true) [ClosLang.Exp.app tr loc fn args] := by
  rw [appCallDests.eq_def]
  dsimp only
  trace_state
  sorry

end Flapjack.Compiler.Backend.ClosProps
