import Flapjack.Misc.FmapLinv

namespace Flapjack

@[hol "cakeml/misc/miscScript.sml" "fmap_linv_unique"
  (fmap_as_finite_support_relation := [f, f1, f2])
  (total_function_inhabitants := [β])]
theorem fmapLinv_unique {α β : Type} [Nonempty β]
    (f : HolFiniteMapExact α β) (f1 f2 : HolFiniteMapExact β α)
    (h1 : fmapLinv f f1) (h2 : fmapLinv f f2) : f1 = f2 := by
  classical
  apply HolFiniteMapExact.ext_lookup
  intro k
  by_cases hk : k ∈ holFrange f
  · obtain ⟨x, hx, hfx⟩ := hk
    have e1 : f1.lookup k = some x := by
      rw [← hfx]
      exact h1.2 x hx
    have e2 : f2.lookup k = some x := by
      rw [← hfx]
      exact h2.2 x hx
    rw [e1, e2]
  · have d1 : f1.lookup k = none := by
      have hnot : k ∉ f1.domain := by rwa [h1.1]
      simpa [domain] using hnot
    have d2 : f2.lookup k = none := by
      have hnot : k ∉ f2.domain := by rwa [h2.1]
      simpa [domain] using hnot
    rw [d1, d2]

end Flapjack
