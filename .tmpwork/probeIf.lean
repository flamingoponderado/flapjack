import Flapjack.HolRef

@[expose] public section

namespace Flapjack

example {α : Type} (b : Bool) (x y : α) (h : b = true) :
    (if b then x else y) = (if b then x else y) := by
  rw [if_pos h]

example {α : Type} (b : Bool) (x y z w : α) (h : b = true) :
    (if b then x else y) = (if b then z else w) := by
  rw [if_pos h]
  rw [if_pos h]

example {α : Type} (b : Bool) (x y : α) (h : b = true) :
    (if b then x else y) = x := by
  simp only [if_pos h]

example {α : Type} (b : Bool) (x y : α) (h : ¬ b = true) :
    (if b then x else y) = y := by
  rw [if_neg h]

end Flapjack
