module

public import Flapjack.Misc.Itree
public import Flapjack.Pancake.Semantics.PanItree.BState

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

@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_simps" 185]
theorem holMrec_simps {α β δ γ ε ζ : Type} :
    (∀ (rh : δ → HolItree α (δ ⊕ β) α) (r : γ),
      holMrec rh (ret r : HolItree α (δ ⊕ β) γ) = (ret r : HolItree α β γ)) ∧
    (∀ (rh : δ → HolItree α (δ ⊕ β) α) (u : HolItree α (δ ⊕ β) ε),
      holMrec rh (tau u) = tau (holMrec rh u)) ∧
    (∀ (rh : δ → HolItree α (δ ⊕ β) α) (seed : δ)
        (k : α → HolItree α (δ ⊕ β) ζ),
      holMrec rh (vis (.inl seed) k) = tau (holMrec rh (holBind (rh seed) k))) ∧
    (∀ (rh : δ → HolItree α (δ ⊕ β) α) (e : β) (k : α → HolItree α (δ ⊕ β) ζ),
      holMrec rh (vis (.inr e) k) = vis e (fun x => tau (holMrec rh (k x)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> sorry

example {α β δ : Type} (rh : δ → HolItree α (δ ⊕ β) α)
    (r : α) (k : α → HolItree α (δ ⊕ β) α) :
    holMrec (γ := β) rh (holBind (ret r) k) = holMrec (γ := β) rh (k r) ∧
    holBind (holMrec (γ := β) rh (ret r)) (fun x => holMrec (γ := β) rh (k x)) =
      holMrec (γ := β) rh (k r) := by
  refine ⟨?_, ?_⟩
  · rw [holMrec_simps.1, holBind_ret]
  · rw [holBind_ret]

end Flapjack
