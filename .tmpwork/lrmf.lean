import Flapjack

namespace Flapjack

theorem LIST_REL_MAP_FILTER_NEQ {A B C D X Y : Type} (P : X → Y → Prop)
    (f1 : A × B → X) (f2 : C × D → Y) (z1 : B) (z2 : D)
    (l1 : List (A × B)) (l2 : List (C × D))
    (hrel : List.Forall₂ P (l1.map f1) (l2.map f2))
    (hzip : ∀ y1 y2, (y1, y2) ∈ List.zip l1 l2 →
      ((y1.2 ≠ z1 ↔ y2.2 ≠ z2) ∧ P (f1 y1) (f2 y2))) :
    List.Forall₂ P ((l1.filter (fun p => p.2 ≠ z1)).map f1)
      ((l2.filter (fun p => p.2 ≠ z2)).map f2) := by
  induction l1 generalizing l2 with
  | nil =>
    intro l2 hrel hzip
    cases l2 with
    | nil => simp
    | cons h2 t2 => simp at hrel
  | cons h1 t1 ih =>
    intro l2 hrel hzip
    cases l2 with
    | nil => simp at hrel
    | cons h2 t2 =>
      simp only [List.map_cons, List.forall₂_cons] at hrel
      obtain ⟨_, hrelt⟩ := hrel
      have hhead := hzip h1 h2 (by simp)
      obtain ⟨hne, _⟩ := hhead
      have htail : ∀ y1 y2, (y1, y2) ∈ List.zip t1 t2 →
          ((y1.2 ≠ z1 ↔ y2.2 ≠ z2) ∧ P (f1 y1) (f2 y2)) := by
        intro y1 y2 hm
        exact hzip y1 y2 (by simp [hm])
      by_cases hkeep : h1.2 ≠ z1
      · have hkeep2 : h2.2 ≠ z2 := hne.mp hkeep
        simp only [List.filter_cons, if_pos hkeep, if_pos hkeep2, List.map_cons,
          List.forall₂_cons]
        exact ⟨hhead.2, ih t2 hrelt htail⟩
      · have hkeep2 : ¬ (h2.2 ≠ z2) := by
          intro hc
          exact hkeep (hne.mpr hc)
        simp only [List.filter_cons, if_neg hkeep, if_neg hkeep2]
        exact ih t2 hrelt htail

end Flapjack
