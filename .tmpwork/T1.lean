import Flapjack.Misc.Itree

open Flapjack

namespace Flapjack

@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_def" 175]
def holMrec {α β γ δ : Type} (rh : β → HolItree α (β ⊕ γ) α)
    (ht : HolItree α (β ⊕ γ) δ) : HolItree α γ δ :=
  holIter (fun t : HolItree α (β ⊕ γ) δ =>
    match holFirstStep t with
    | .ret r => ret (.inr r)
    | .tau u => ret (.inl u)
    | .vis (.inl d) k => ret (.inl (holBind (rh d) k))
    | .vis (.inr e) k => vis e (fun x => ret (.inl (k x)))) ht

example {α β δ : Type} (rh : δ → HolItree α (δ ⊕ β) α)
    (r : α) (k : α → HolItree α (δ ⊕ β) α) :
    holMrec rh (holBind (ret r) k) = holMrec rh (k r) ∧
    holBind (holMrec rh (ret r)) (fun x => holMrec rh (k x)) = holMrec rh (k r) := by
  refine ⟨?_, ?_⟩
  · rw [holBind_ret]
  · rw [holBind_ret]

end Flapjack
