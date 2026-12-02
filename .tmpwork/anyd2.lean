import Flapjack
open Flapjack.Compiler.Backend.ClosProps
open Flapjack.Compiler.Backend.ClosLang

namespace Flapjack.Compiler.Backend.ClosProps

example : True := by
  have h := appCallDests.induct none
    (fun xs => appCallDests none xs = appCallDests (some false) xs ∪ appCallDests (some true) xs)
  sorry
