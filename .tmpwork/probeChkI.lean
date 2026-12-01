import Mathlib.Data.Set.Card
example {α β : Type} (f : α → β) (s : Set α) (hfin : s.Finite)
    (hcard : (f '' s).ncard = s.ncard) : Set.InjOn f s := by
  exact Set.injOn_of_ncard_image_eq (hs := hfin) hcard
example {α : Type} (s t : Set α) (hsub : s ⊆ t) (hfin : t.Finite) (hle : t.ncard ≤ s.ncard) : s = t := by
  exact Set.eq_of_subset_of_ncard_le hsub hle (ht := hfin)
