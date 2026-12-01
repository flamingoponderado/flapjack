import Flapjack.Misc.List
import Flapjack.Misc.ListEl
import Mathlib.Data.List.Basic

@[expose] public section

namespace Flapjack

def genlist {α : Type} (f : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => genlist f n ++ [f n]

theorem genlist_range {α : Type} (f : Nat → α) (n : Nat) :
    genlist f n = (List.range n).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [genlist, ih, List.range_succ_eq_map?]

end Flapjack
