import Flapjack.Misc.Itree
open Flapjack
namespace Flapjack
example {α : Type} (f : α → α) (m n : Nat) (x : α) :
    (f^[n]) ((f^[m]) x) = (f^[m + n]) x := by
  rw [Function.iterate_add_apply]
example {α : Type} (f : α → α) (m n : Nat) (x : α) :
    (f^[n]) ((f^[m]) x) = (f^[n + m]) x := by
  rw [Function.iterate_add_apply]
end Flapjack
