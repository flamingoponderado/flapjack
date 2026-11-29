module

public import Flapjack.FiniteMap.BroadCodec
public import Flapjack.FiniteMap.MapKeys
public import Flapjack.Misc.PredSet

@[expose] public section

/-!
# HOL `BIJ_FLOOKUP_MAP_KEYS`

Counterpart for `BIJ_FLOOKUP_MAP_KEYS` (`cakeml/misc/miscScript.sml`): a
bijection's left inverse renames the keys of a finite map back, so looking up
the renamed key `n` in `MAP_KEYS (LINV bij UNIV) f` gives `FLOOKUP f (bij n)`.
`MAP_KEYS` is the Hilbert-choice rendering in `Flapjack/FiniteMap/MapKeys.lean`,
`LINV` is `holLinv`, `BIJ` is `holBij` and `UNIV` is `fun _ => True`.
-/

namespace Flapjack

/-- Canonical map codec roundtrip for `BIJ_FLOOKUP_MAP_KEYS`. -/
theorem holFmapAsFiniteSupportParamWitness_bijFlookupMapKeys_f {β γ : Type}
    (f : HolFiniteMapExact β γ) (key : β) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).lookup key = f.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).finiteSupport = f.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f) = f := by
  cases f
  exact ⟨rfl, rfl, rfl⟩

/-- Original `BIJ_FLOOKUP_MAP_KEYS`: for a bijection `bij` on `UNIV`, the left
    inverse renames the keys of `MAP_KEYS` so that looking up `n` recovers the
    value stored at `bij n`.  The `[Nonempty α]` instance is `LINV`'s
    unspecified-value rendering (`holLinv`), recorded under
    `total_function_inhabitants`. -/
@[hol "cakeml/misc/miscScript.sml" "BIJ_FLOOKUP_MAP_KEYS"
  (fmap_as_finite_support_parameters := [f])
  (total_function_inhabitants := [α])]
theorem bijFlookupMapKeys {α β γ : Type} [Nonempty α]
    (bij : α → β) (f : HolFiniteMapExact β γ) (n : α)
    (h : holBij bij (fun _ => True) (fun _ => True)) :
    (HolFiniteMapExact.mapKeys (holLinv bij (fun _ => True)) f).lookup n = f.lookup (bij n) := by
  obtain ⟨hinj, hsurj⟩ := h
  obtain ⟨-, hsurj2⟩ := hsurj
  have hsurj' : Function.Surjective bij := by
    intro y
    obtain ⟨x, _, hxy⟩ := hsurj2 y trivial
    exact ⟨x, hxy⟩
  have hlinvInj : Function.Injective (holLinv bij (fun _ => True)) := by
    intro x y hxy
    have hx : bij (holLinv bij (fun _ => True) x) = x := apply_holLinv_of_surjective hsurj' x
    have hy : bij (holLinv bij (fun _ => True) y) = y := apply_holLinv_of_surjective hsurj' y
    rw [hxy] at hx
    exact hx.symm.trans hy
  have hstep := HolFiniteMapExact.lookup_mapKeys_of_injective hlinvInj f (bij n)
  rw [holLinvDef bij (fun _ => True) (fun _ => True) hinj n trivial] at hstep
  exact hstep

end Flapjack
