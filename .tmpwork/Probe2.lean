import Flapjack.Compiler.Backend.Semantics.ClosProps.AppCallDests

namespace Flapjack.Compiler.Backend.ClosProps
open ClosLang

example (tr : BackendCommon.Tra) (loc : Option Nat) (fn : Exp) (args : List Exp) :
    appCallDests (some true) [Exp.app tr loc fn args] =
      appCallDests (some true) [fn] ∪ appCallDests (some true) args := by
  conv_lhs => unfold appCallDests
  simp

end Flapjack.Compiler.Backend.ClosProps
