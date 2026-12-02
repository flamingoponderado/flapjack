import Flapjack
open Flapjack.Compiler.Backend.ClosProps
open Flapjack.Compiler.Backend.ClosLang

namespace Flapjack.Compiler.Backend.ClosProps

theorem any_dests_call_dests_app_dests (xs : List ClosLang.Exp) :
    appCallDests none xs = appCallDests (some false) xs ∪ appCallDests (some true) xs := by
  induction xs using appCallDests.induct none with
  | case1 => simp [appCallDests]
  | case2 x y xs ih1 ih2 =>
    simp only [appCallDests]
    rw [ih1, ih2]
    sorry
  | case3 a a1 => simp [appCallDests]
  | case4 a a1 b c ih1 ih2 ih3 => sorry
  | case5 a xs body ih1 ih2 => sorry
  | case6 a body ih =>
    trace_state
    sorry
  | case7 a body ih => sorry
  | case8 a a1 xs ih => sorry
  | case9 a loc fn args ih1 ih2 => sorry
  | case10 a a1 a2 a3 body ih => sorry
  | case11 a a1 a2 functions body ih1 ih2 => sorry
  | case12 a a1 b ih1 ih2 => sorry
  | case13 ih =>
    trace_state
    sorry
  | case14 ih ihrec =>
    trace_state
    sorry

end Flapjack.Compiler.Backend.ClosProps
