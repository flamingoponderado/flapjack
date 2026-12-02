import Flapjack.Compiler.Backend.BviLet.SourceList

namespace Flapjack.Compiler.Backend.BviLet
open Bvi

theorem compile_length_scratch (env : List Nat) (d : Nat) (xs : List Exp) :
    (compile env d xs).length = xs.length := by
  fun_induction compile env d xs
  all_goals simp_all [compile]
  all_goals omega

theorem compile_HD_SING_scratch (n : List Nat) (d : Nat) (x : Exp) :
    [Flapjack.holHd (compile n d [x])] = compile n d [x] := by
  have h := compile_length_scratch n d [x]
  cases hc : compile n d [x] with
  | nil => simp [hc] at h
  | cons y ys =>
    have hlen : ys.length = 0 := by
      simp [hc] at h
      omega
    have hy : ys = [] := List.length_eq_zero_iff.mp hlen
    subst hy
    simp [Flapjack.holHd]

end Flapjack.Compiler.Backend.BviLet
