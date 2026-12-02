import Mathlib.Data.List.Defs
import Mathlib.Data.List.Zip

theorem listRelMapFilterNeq_test {α β γ δ ε ζ : Type} (P : ε → ζ → Prop)
    (f1 : α × β → ε) (f2 : γ × δ → ζ) (z1 : β) (z2 : δ)
    (l1 : List (α × β)) (l2 : List (γ × δ))
    (hrel : List.Forall₂ P (l1.map f1) (l2.map f2))
    (h : ∀ y1 y2, (y1, y2) ∈ List.zip l1 l2 →
      ((y1.2 ≠ z1) ↔ (y2.2 ≠ z2)) ∧ P (f1 y1) (f2 y2)) :
    List.Forall₂ P ((l1.filter (fun p => p.2 ≠ z1)).map f1)
      ((l2.filter (fun p => p.2 ≠ z2)).map f2) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => simp
    | cons _ _ => simp at hrel
  | cons y1 l1 ih =>
    cases l2 with
    | nil => simp at hrel
    | cons y2 l2 =>
      obtain ⟨a1, b1⟩ := y1
      obtain ⟨a2, b2⟩ := y2
      simp only [List.zip_cons_cons, List.map_cons, List.forall₂_cons] at hrel ⊢
      obtain ⟨hp, hrel'⟩ := hrel
      have hhead := h (a1, b1) (a2, b2) (by simp)
      have htail : ∀ y1 y2, (y1, y2) ∈ List.zip l1 l2 →
          ((y1.2 ≠ z1) ↔ (y2.2 ≠ z2)) ∧ P (f1 y1) (f2 y2) := by
        intro y1 y2 hm
        exact h y1 y2 (by simp [hm])
      have ih' := ih l2 hrel' htail
      by_cases hb : b1 = z1
      · have hb2 : b2 = z2 := by
          by_contra hne
          exact hb ((hhead.1).mpr hne)
        simp only [List.filter_cons, List.map_cons, hb, hb2, if_true, if_false,
          List.nil_append, List.cons_append] at ⊢
        exact ih'
      · have hb2 : b2 ≠ z2 := (hhead.1).mp hb
        simp only [List.filter_cons, List.map_cons, hb, hb2, if_true, if_false,
          List.nil_append, List.cons_append] at ⊢
        exact ⟨hhead.2, ih'⟩
