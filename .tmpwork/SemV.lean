module

public import Flapjack.Misc.Itree
public import Flapjack.Pancake.Semantics.PanItree.BState

@[expose] public section

/-!
# `pan_itreeSem`: the generic interaction-tree combinators

HOL `pan_itreeSemScript.sml` defines its itree semantics with three generic
pieces on top of `itreeTau`: the monadic recursion combinator `mrec`
(`cakeml/pancake/semantics/pan_itreeSemScript.sml:175-183`), its computation
laws, and a `FUNPOW`/`Tau` commuting lemma for `itree_unfold`.  This module
ports those generic declarations over the reviewed `HolItree` path-function
carrier; the Pancake-specific handlers (`h_prog_*`) and the evaluator are
ported in the following modules.
-/

namespace Flapjack

/-- HOL `mrec_def` (`cakeml/pancake/semantics/pan_itreeSemScript.sml:175-183`):
    the monadic recursion combinator, defined through `itree_iter`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_def" 175]
def holMrec {α β γ δ : Type} (rh : β → HolItree α (β ⊕ γ) α)
    (ht : HolItree α (β ⊕ γ) δ) : HolItree α γ δ :=
  holIter (fun t : HolItree α (β ⊕ γ) δ =>
    match holFirstStep t with
    | .ret r => ret (.inr r)
    | .tau u => ret (.inl u)
    | .vis (.inl d) k => ret (.inl (holBind (rh d) k))
    | .vis (.inr e) k => vis e (fun x => ret (.inl (k x)))) ht

/-- Original `mrec_simps`: the four computation laws of `mrec`. -/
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro rh r
    rw [holMrec, holIter]
    simp only [holFirstStep_ret]
    rw [holUnfold_eq]
    simp only [holIterNext, holFirstStep_ret]
  · intro rh u
    rw [holMrec, holIter]
    simp only [holFirstStep_tau]
    rw [holUnfold_eq]
    simp only [holIterNext, holFirstStep_ret]
    rfl
  · intro rh seed k
    rw [holMrec, holIter]
    simp only [holFirstStep_vis]
    rw [holUnfold_eq]
    simp only [holIterNext, holFirstStep_ret]
    rfl
  · intro rh e k
    rw [holMrec, holIter]
    simp only [holFirstStep_vis]
    rw [holUnfold_eq]
    simp only [holIterNext, holFirstStep_vis]
    congr 1
    funext x
    rw [holUnfold_eq]
    simp only [holIterNext, holFirstStep_ret]
    rfl

/-- Original `itree_unfold_FUNPOW_Tau`: `Tau` iterations commute with an
    unfold whose step function is the identity on `Tau`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "itree_unfold_FUNPOW_Tau" 615]
theorem holUnfold_funpow_tau {α β γ δ ε ζ : Type}
    (f : HolItree α β γ → HolItreeNext δ ε ζ (HolItree α β γ)) (n : Nat)
    (t : HolItree α β γ) (h : ∀ u : HolItree α β γ, f (tau u) = .tau u) :
    holUnfold f ((tau^[n]) t) = (tau^[n]) (holUnfold f t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', holUnfold_eq, h]
    change tau (holUnfold f ((tau^[n]) t)) = (tau^[n + 1]) (holUnfold f t)
    rw [ih, Function.iterate_succ_apply']

/-! ### test -/

#check (∀ {α β δ : Type} (rh : δ → HolItree α (δ ⊕ β) α) (r : α)
    (k : α → HolItree α (δ ⊕ β) α),
    holBind (holMrec rh (ret r)) (fun x => holMrec rh (k x)) = holMrec rh (k r))

theorem t4 {α β δ : Type} (rh : δ → HolItree α (δ ⊕ β) α) (r : α)
    (k : α → HolItree α (δ ⊕ β) α) :
    holMrec (γ := β) rh (holBind (ret r) k) = holMrec (γ := β) rh (k r) ∧
    holBind (holMrec (γ := β) rh (ret r)) (fun x => holMrec (γ := β) rh (k x)) =
      holMrec (γ := β) rh (k r) := by
  constructor
  · rw [holBind_ret]
  · rw [holMrec_simps.1, holBind_ret]

theorem t3 {α β δ : Type} (rh : δ → HolItree α (δ ⊕ β) α) (r : α)
    (k : α → HolItree α (δ ⊕ β) α) :
    holBind (holMrec rh (ret r)) (fun x => holMrec rh (k x)) = holMrec rh (k r) := by
  rw [holMrec_simps.1, holBind_ret]

theorem t2 {α β δ : Type} (rh : δ → HolItree α (δ ⊕ β) α) (r : α)
    (k : α → HolItree α (δ ⊕ β) α) :
    holMrec rh (holBind (ret r) k) = holMrec rh (k r) ∧
    holBind (holMrec rh (ret r)) (fun x => holMrec rh (k x)) = holMrec rh (k r) := by
  constructor
  · rw [holBind_ret]
  · rw [holMrec_simps.1, holBind_ret]

end Flapjack
