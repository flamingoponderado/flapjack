import Flapjack.FiniteMap.AlistExact.Lookup
namespace Flapjack

theorem alookupMapFstInjSome {α β γ δ : Type} (ls : List (α × β)) (x : α) (y : β)
    (f : α → γ) (g : β → δ) :
    (holALookup ls x = some y ∧
      (∀ x', (holALookup ls x').isSome ∧ f x' = f x → x = x')) →
    holALookup (ls.map (Prod.map f g)) (f x) = some (g y) := by
  induction ls with
  | nil =>
    intro h
    simp [holALookup] at h
  | cons entry rest ih =>
    intro h
    obtain ⟨entryKey, value⟩ := entry
    by_cases hx : x = entryKey
    · subst hx
      simp only [holALookup] at h
      obtain ⟨hy, _⟩ := h
      simp at hy
      subst hy
      simp [holALookup]
    · have hne : ¬ (f x = f entryKey) := by
        intro hf
        have hsome : (holALookup ((entryKey, value) :: rest) entryKey).isSome := by
          simp [holALookup]
        exact hx (h.2 entryKey ⟨hsome, hf.symm⟩)
      simp only [holALookup, if_neg hx] at h
      have hinj : ∀ x', (holALookup rest x').isSome ∧ f x' = f x → x = x' := by
        intro x' hx'
        refine h.2 x' ⟨?_, hx'.2⟩
        by_cases he : x' = entryKey
        · simp [if_pos he]
        · simp [if_neg he, hx'.1]
      have hres := ih ⟨h.1, hinj⟩
      simp only [List.map_cons, holALookup, Prod.map]
      rw [if_neg hne]
      exact hres

end Flapjack
