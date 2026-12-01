import Flapjack.Misc.Anub
open Flapjack
#check @List.mem_cons_self
example {α β : Type} (b : List α) (h : α × β) (y : List α) :
    {q | q ∈ b} ⊆ {q | q ∈ ((h.1) :: y)} := by
  intro q hq
  exact hq
