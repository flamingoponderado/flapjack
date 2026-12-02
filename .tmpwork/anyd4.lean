import Flapjack
open Flapjack.Compiler.Backend.ClosProps
open Flapjack.Compiler.Backend.ClosLang

namespace Flapjack.Compiler.Backend.ClosProps

example (a : BackendCommon.Tra) (body : ClosLang.Exp) :
    appCallDests none [Exp.raise a body] =
      appCallDests (some false) [Exp.raise a body] ∪ appCallDests (some true) [Exp.raise a body] := by
  rw [appCallDests]
  sorry

end Flapjack.Compiler.Backend.ClosProps
