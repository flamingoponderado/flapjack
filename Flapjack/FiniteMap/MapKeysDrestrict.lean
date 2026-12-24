module

public import Flapjack.FiniteMap.DrestrictExact
public import Flapjack.FiniteMap.MapKeys
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Function.Basic

@[expose] public section

/-!
# `MAP_KEYS` commuting with domain removal and restriction

Counterparts of `DOMSUB_MAP_KEYS` (`finite_mapScript.sml:2707`) and
`DRESTRICT_MAP_KEYS_IMAGE` (`finite_mapScript.sml:2694`): under the bijection /
injection hypothesis that `MAP_KEYS` needs, renaming keys commutes with `\\`
(rendered by `eraseEq`, HOL equality) and with `DRESTRICT` (rendered by the
tagged `drestrict`, whose set argument is a Lean `Set`).

Both statements keep HOL's binder order `f`, `fm`, `s` and its exact
hypotheses. The typed capture `finite_map_empty_probe.out` records

* `domsub_map_keys_typed`: `BIJ (f :α -> β) 𝕌(:α) 𝕌(:β) ⇒
  MAP_KEYS f (fm :α |-> γ) \\ f (s :α) = MAP_KEYS f (fm \\ s)`, and
* `drestrict_map_keys_image_typed`: `INJ (f :α -> β) 𝕌(:α) 𝕌(:β) ⇒
  DRESTRICT (MAP_KEYS f (fm :α |-> γ)) (IMAGE f (s :α -> bool)) =
  MAP_KEYS f (DRESTRICT fm s)`.

`BIJ f UNIV UNIV` is `Function.Bijective f`, `INJ f UNIV UNIV` is
`Function.Injective f`, `IMAGE f s` is `f '' s`, and the `[DecidableEq]`
instances render HOL's total key equality. The map inputs are named
`HolFiniteMapExact` parameters, each with its canonical roundtrip witness.

The stack-names proofs also carry injective-only helper forms of these lemmas
(`mapKeys_eraseEq`, `mapKeys_restrictIn` in
`Flapjack/Compiler/Backend/StackNames/Proofs/CompCorrect.lean`) as Flapjack
infrastructure; they are untagged because HOL's hypotheses are stronger.
-/

namespace Flapjack.HolFiniteMapExact

/-- Canonical-map codec witness for the `DOMSUB_MAP_KEYS` input map. -/
theorem holFmapAsFiniteSupportParamWitness_mapKeys_eraseEqBij_fm {α γ : Type}
    (fm : HolFiniteMapExact α γ) :
    ofBroadlookup (toBroadlookup fm) fm.finiteSupport = fm := by
  cases fm
  rfl

/-- HOL `DOMSUB_MAP_KEYS`: for a bijection `f` on `UNIV`, removing the renamed
    key `f s` from the renamed map is the same as renaming after removing `s`. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "DOMSUB_MAP_KEYS" 2707
  (fmap_as_finite_support_parameters := [fm])]
theorem mapKeys_eraseEqBij {α β γ : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Bijective f) (fm : HolFiniteMapExact α γ) (s : α) :
    (mapKeys f fm).eraseEq (f s) = mapKeys f (fm.eraseEq s) := by
  apply ext_lookup
  intro j
  by_cases hj : ∃ x, j = f x
  · obtain ⟨x, rfl⟩ := hj
    rw [lookup_mapKeys_of_injective hf.1]
    simp only [eraseEq, FDOMSUB_HOL]
    by_cases hxs : x = s
    · subst hxs
      simp
    · rw [ite_eq_right hxs, ite_eq_right (fun h => hxs (hf.1 h)), lookup_mapKeys_of_injective hf.1]
  · have hj' : ∀ x, j ≠ f x := fun x h => hj ⟨x, h⟩
    simp only [eraseEq, FDOMSUB_HOL]
    rw [ite_eq_right (hj' s)]
    rw [show (mapKeys f fm).lookup j = none from lookup_mapKeys_of_not_range fm hj']
    exact (lookup_mapKeys_of_not_range _ hj').symm

/-- Canonical-map codec witness for the `DRESTRICT_MAP_KEYS_IMAGE` input map. -/
theorem holFmapAsFiniteSupportParamWitness_mapKeys_drestrictImage_fm {α γ : Type}
    (fm : HolFiniteMapExact α γ) :
    ofBroadlookup (toBroadlookup fm) fm.finiteSupport = fm := by
  cases fm
  rfl

/-- HOL `DRESTRICT_MAP_KEYS_IMAGE`: for an injective `f` on `UNIV`, restricting
    the renamed map to `IMAGE f s` is the same as renaming after restricting to
    `s`. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "DRESTRICT_MAP_KEYS_IMAGE" 2694
  (fmap_as_finite_support_parameters := [fm])]
theorem mapKeys_drestrictImage {α β γ : Type} {f : α → β} (hf : Function.Injective f)
    (fm : HolFiniteMapExact α γ) (s : Set α) :
    drestrict (mapKeys f fm) (f '' s) = mapKeys f (drestrict fm s) := by
  apply ext_lookup
  intro j
  by_cases hj : ∃ x, j = f x
  · obtain ⟨x, rfl⟩ := hj
    have hmem : f x ∈ f '' s ↔ x ∈ s := by
      constructor
      · rintro ⟨y, hy, hfy⟩
        simpa [hf hfy] using hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hR : (mapKeys f (drestrict fm s)).lookup (f x) = (drestrict fm s).lookup x :=
      lookup_mapKeys_of_injective hf _ x
    rw [flookupDrestrict]
    rw [hR]
    rw [lookup_mapKeys_of_injective hf]
    rw [flookupDrestrict, hmem]
  · have hj' : ∀ x, j ≠ f x := fun x h => hj ⟨x, h⟩
    have hnot : j ∉ f '' s := by
      rintro ⟨y, -, hfy⟩
      exact hj' y hfy.symm
    rw [flookupDrestrict, ite_eq_right hnot]
    exact (lookup_mapKeys_of_not_range (drestrict fm s) hj').symm

end Flapjack.HolFiniteMapExact
