module

public import Flapjack.Misc.BalancedMap.FromList
public import Flapjack.Misc.BalancedMap.FoldCorrect

@[expose] public section

/-!
# Balanced-map `map_keys` definition and key-set image lemma

Ports `map_keys_def`, `image_lem` and the key-set part of the extra balanced-map
lemmas from
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:3899-3976`.
-/

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison

/-- Exact HOL `map_keys_def`: map every stored key through `f` and rebuild by
`fromList` over the ascending association list. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "map_keys_def"]
def mapKeys {α β γ : Type} (cmp : α → α → Ordering) (f : β → α)
    (t : Map β γ) : Map α γ :=
  fromList cmp (List.map (fun p : β × γ => (f p.1, p.2)) (toAscList t))

/-- HOL `image_lem`: the image of a comparator key class under the key-class of
another comparator is the set comprehension with the reversed equality test
made equivalent by `good_cmp`. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "image_lem"]
theorem imageLem {α β γ : Type} (cmp1 : α → α → Ordering)
    (cmp2 : γ → β → Ordering) (f : α → γ) (k'' : α)
    (hgood : goodCmp cmp1) :
    Set.image (fun x : α => keySet cmp2 (f x)) (keySet cmp1 k'') =
      {q : Set β | ∃ x : α, q = keySet cmp2 (f x) ∧ cmp1 x k'' = .eq} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, rfl, hgood.2.1 k'' x hx⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨x, hgood.2.1 x k'' hx, rfl⟩

/-- HOL `in_lift_key`: for a sorted list of bindings under a compatible
comparator, membership of a key class in the lifted set agrees with association
lookup of the class-mapped list.
Length note: HOL is 21 lines (3903-3923), Lean is 58 lines (about 2.8x,
disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "in_lift_key"]
theorem inLiftKey {β α : Type} (cmp : β → β → Ordering) (k : Set β) (v : α) :
    ∀ l : List (β × α),
      goodCmp cmp ∧
        Flapjack.holSorted (fun (p q : β × α) => cmp p.1 q.1 = .lt) l ∧
        Flapjack.holTransitive (fun (p q : β × α) => cmp p.1 q.1 = .lt) →
      ((k, v) ∈ liftKey cmp {p : β × α | p ∈ l} ↔
        holALookup (List.map (fun p : β × α => (keySet cmp p.1, p.2)) l) k =
          some v) := by
  classical
  intro l h
  induction l with
  | nil =>
    simp [liftKey, holALookup]
  | cons head rest ih =>
    obtain ⟨hgood, hsorted, htrans⟩ := h
    have hcons := (Flapjack.holSortedEq
      (fun (p q : β × α) => cmp p.1 q.1 = .lt) rest head htrans).mp hsorted
    have hIH := ih ⟨hgood, hcons.1, htrans⟩
    have hmem : (k, v) ∈ liftKey cmp {p : β × α | p ∈ head :: rest} ↔
        (keySet cmp head.1 = k ∧ head.2 = v) ∨
          (k, v) ∈ liftKey cmp {p : β × α | p ∈ rest} := by
      simp only [liftKey, Set.mem_image, Set.mem_ofPred_eq, List.mem_cons]
      constructor
      · rintro ⟨p, hp, hpair⟩
        simp only [Prod.mk.injEq] at hpair
        rcases hp with rfl | hp
        · exact Or.inl hpair
        · refine Or.inr ⟨p, hp, ?_⟩
          simp only [Prod.mk.injEq]
          exact hpair
      · rintro (⟨hk, hv⟩ | ⟨p, hp, hpair⟩)
        · refine ⟨head, Or.inl rfl, ?_⟩
          simp only [Prod.mk.injEq]
          exact ⟨hk, hv⟩
        · refine ⟨p, Or.inr hp, ?_⟩
          simp only [Prod.mk.injEq] at hpair
          simp only [Prod.mk.injEq]
          exact hpair
    rw [hmem, List.map_cons]
    by_cases hk : k = keySet cmp head.1
    · have hnoRest : ∀ p ∈ rest, keySet cmp p.1 ≠ k := by
        intro p hp heq
        have hEqSet : keySet cmp p.1 = keySet cmp head.1 := heq.trans hk
        have hEq : cmp p.1 head.1 = .eq :=
          (keySetEq cmp p.1 head.1 hgood).mp hEqSet
        have hlt : cmp head.1 p.1 = .lt := hcons.2 p hp
        have hgt : cmp p.1 head.1 = .gt := (hgood.2.2.1 p.1 head.1).mpr hlt
        cases hEq.symm.trans hgt
      have hrestFalse : ¬ ((keySet cmp head.1, v) ∈
          liftKey cmp {p : β × α | p ∈ rest}) := by
        intro hm
        simp only [liftKey, Set.mem_image, Set.mem_ofPred_eq] at hm
        rcases hm with ⟨p, hp, hpair⟩
        simp only [Prod.mk.injEq] at hpair
        exact hnoRest p hp (hpair.1.trans hk.symm)
      simp [holALookup, hk, hrestFalse, Option.some.injEq]
    · have hk' : keySet cmp head.1 ≠ k := fun h => hk h.symm
      simp [holALookup, hk, hk', hIH]

end Flapjack.Misc.BalancedMap
