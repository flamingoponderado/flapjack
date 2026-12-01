import Flapjack.Pancake.Semantics.PanItree.Sem

open Flapjack

example {α β δ : Type} (rh : δ → HolItree α (δ ⊕ β) α)
    (r : α) (k : α → HolItree α (δ ⊕ β) α) :
    holMrec rh (holBind (ret r) k) = holMrec rh (k r) := by
  rw [holBind_ret]
