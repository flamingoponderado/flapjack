module

public import Flapjack.Misc.List
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Forall2

@[expose] public section

/-!
# List relation results over HOL's generated index lists

Counterparts of the `LIST_REL`/`GENLIST` facts from
`cakeml/misc/miscScript.sml`. The `Mathlib.Data.List.Forall2` import lives here
rather than in `Flapjack.Misc.List`: adding it to that widely imported module
changes the global simp set for `List.Forall₂` and breaks unrelated proofs.
-/

namespace Flapjack

/-- Original `LIST_REL_GENLIST_I`: relating the generated index list to a list
is the same as relating every index with the list element there. -/
@[hol "cakeml/misc/miscScript.sml" "LIST_REL_GENLIST_I"
  (total_function_inhabitants := [α])]
theorem listRelGenlistI {α : Type} [Nonempty α] (xs : List α) (P : Nat → α → Prop) :
    List.Forall₂ P (List.range xs.length) xs ↔ ∀ n, n < xs.length → P n (holEl n xs) := by
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨hlen, hall⟩ n hn
    rw [holEl_eq_getElem n xs hn]
    have h := hall n (by simpa using hn) hn
    rw [List.get_eq_getElem, List.getElem_range] at h
    exact h
  · intro hall
    refine ⟨by simp, ?_⟩
    intro i h1 h2
    have h := hall i h2
    rw [holEl_eq_getElem i xs h2] at h
    simpa only [List.get_eq_getElem, List.getElem_range] using h

/-- Flapjack infrastructure: on a nonempty list HOL's total `LAST` is the
last element. -/
private theorem holLast_eq_getLast {α : Type} [Nonempty α] {l : List α} (h : l ≠ []) :
    holLast l = l.getLast h := by
  induction l with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    cases xs with
    | nil => simp [holLast, List.getLast]
    | cons y ys =>
      simp only [holLast]
      exact ih (by simp)

/-- Flapjack infrastructure: relation on lists appended with one element. -/
private theorem forall₂_append_singleton {α β : Type} (A : α → β → Prop) :
    ∀ (l1 : List α) (l2 : List β) (x : α) (y : β),
      List.Forall₂ A (l1 ++ [x]) (l2 ++ [y]) ↔ List.Forall₂ A l1 l2 ∧ A x y
  | [], [], _, _ => by simp
  | [], _ :: _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | a :: l1, b :: l2, x, y => by
      simp only [List.cons_append, List.forall₂_cons]
      rw [forall₂_append_singleton A l1 l2 x y]
      simp only [and_assoc]

/-- Original `LIST_REL_FRONT_LAST`: two nonempty lists are related exactly when
their fronts are related and their last elements are related. -/
@[hol "cakeml/misc/miscScript.sml" "LIST_REL_FRONT_LAST"
  (total_function_inhabitants := [α, β])]
theorem listRelFrontLast {α β : Type} [Nonempty α] [Nonempty β] (l1 : List α) (l2 : List β)
    (A : α → β → Prop) (h : l1 ≠ [] ∧ l2 ≠ []) :
    List.Forall₂ A l1 l2 ↔
      List.Forall₂ A l1.dropLast l2.dropLast ∧ A (holLast l1) (holLast l2) := by
  obtain ⟨h1, h2⟩ := h
  conv_lhs => rw [← List.dropLast_append_getLast h1, ← List.dropLast_append_getLast h2]
  rw [forall₂_append_singleton, holLast_eq_getLast h1, holLast_eq_getLast h2]

/-- Original `LIST_REL_IMP_LAST`: related lists have related last elements. -/
@[hol "cakeml/misc/miscScript.sml" "LIST_REL_IMP_LAST"
  (total_function_inhabitants := [α, β])]
theorem listRelImpLast {α β : Type} [Nonempty α] [Nonempty β] (P : α → β → Prop)
    (xs : List α) (ys : List β)
    (h : List.Forall₂ P xs ys ∧ (xs ≠ [] ∨ ys ≠ [])) :
    P (holLast xs) (holLast ys) := by
  obtain ⟨hrel, hne⟩ := h
  rcases hne with hx | hy
  · have hy : ys ≠ [] := by
      intro h
      subst h
      cases hrel
      exact absurd rfl hx
    exact ((listRelFrontLast xs ys P ⟨hx, hy⟩).mp hrel).2
  · have hx : xs ≠ [] := by
      intro h
      subst h
      cases hrel
      exact absurd rfl hy
    exact ((listRelFrontLast xs ys P ⟨hx, hy⟩).mp hrel).2

/-- Flapjack infrastructure: filtering at a value the head maps to drops it. -/
private theorem filterConsEq {α β : Type} [DecidableEq β] (f : α → β) (z : β)
    (a : α) (l : List α) (h : f a = z) :
    (a :: l).filter (fun e => decide (f e ≠ z)) = l.filter (fun e => decide (f e ≠ z)) := by
  simp [h]

/-- Flapjack infrastructure: filtering at a value the head does not map to keeps
it. -/
private theorem filterConsNe {α β : Type} [DecidableEq β] (f : α → β) (z : β)
    (a : α) (l : List α) (h : f a ≠ z) :
    (a :: l).filter (fun e => decide (f e ≠ z)) =
      a :: l.filter (fun e => decide (f e ≠ z)) := by
  simp [h]

/-- Original `LIST_REL_MAP_FILTER_NEQ`: mapping a relation over two lists that
are filtered at the same element positions keeps them related. HOL states the
two premises as one conjunction; the Lean declaration keeps one hypothesis per
conjunct, and `LIST_REL` is `List.Forall₂`. HOL's Boolean `FILTER` predicate is
rendered with `decide`, so the two filtered element types carry their
`DecidableEq` instances (the codebase's rendering of HOL equality). -/
@[hol "cakeml/misc/miscScript.sml" "LIST_REL_MAP_FILTER_NEQ"]
theorem listRelMapFilterNeq {α β γ δ ε ζ : Type} [DecidableEq δ] [DecidableEq ζ]
    (P : α → β → Prop) (f1 : γ × δ → α) (f2 : ε × ζ → β) (z1 : δ) (z2 : ζ)
    (l1 : List (γ × δ)) (l2 : List (ε × ζ))
    (hrel : List.Forall₂ P (l1.map f1) (l2.map f2))
    (hzip : ∀ y1 y2, (y1, y2) ∈ l1.zip l2 →
      (y1.2 ≠ z1 ↔ y2.2 ≠ z2) ∧ P (f1 y1) (f2 y2)) :
    List.Forall₂ P ((l1.filter fun e => decide (e.2 ≠ z1)).map f1)
      ((l2.filter fun e => decide (e.2 ≠ z2)).map f2) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => simp
    | cons e2 rest2 => simp at hrel
  | cons e1 rest1 ih =>
    cases l2 with
    | nil => simp at hrel
    | cons e2 rest2 =>
      simp only [List.map_cons, List.forall₂_cons] at hrel
      have htailZip : ∀ y1 y2, (y1, y2) ∈ rest1.zip rest2 →
          (y1.2 ≠ z1 ↔ y2.2 ≠ z2) ∧ P (f1 y1) (f2 y2) := by
        intro y1 y2 hm
        refine hzip y1 y2 ?_
        rw [List.zip_cons_cons]
        exact List.mem_cons_of_mem _ hm
      have hhead := hzip e1 e2 (by
        rw [List.zip_cons_cons]
        exact List.mem_cons_self)
      by_cases hz1 : e1.2 = z1
      · have hz2 : e2.2 = z2 := by
          by_contra hne
          exact (hhead.1.mpr hne) hz1
        rw [filterConsEq Prod.snd z1 e1 rest1 hz1, filterConsEq Prod.snd z2 e2 rest2 hz2]
        exact ih rest2 hrel.2 htailZip
      · have hz2 : e2.2 ≠ z2 := hhead.1.mp hz1
        rw [filterConsNe Prod.snd z1 e1 rest1 hz1, filterConsNe Prod.snd z2 e2 rest2 hz2]
        simp only [List.map_cons, List.forall₂_cons]
        exact ⟨hhead.2, ih rest2 hrel.2 htailZip⟩

end Flapjack
