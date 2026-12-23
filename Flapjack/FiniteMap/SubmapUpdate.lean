module

public import Flapjack.FiniteMap.SubmapExact
public import Flapjack.FiniteMap.DrestrictExact
public import Flapjack.FiniteMap.DomExact

@[expose] public section

/-! Submap preservation under list update on the canonical HOL finite-map
carrier: HOL `SUBMAP_mono_FUPDATE_LIST` (`miscScript.sml`).  Kept out of
`Flapjack/FiniteMap/SubmapExact.lean` so that module's reviewed header stays
exactly the one the inference-submap qualifier pins. -/
namespace Flapjack.HolFiniteMapExact

/-- `DRESTRICT` keeps exactly the bindings whose keys lie in the restricting
    set, matching HOL's `FLOOKUP_DRESTRICT`. -/
theorem drestrict_lookup_some {α β : Type} (map : HolFiniteMapExact α β) (r : Set α)
    (key : α) (value : β) :
    (drestrict map r).lookup key = some value ↔ map.lookup key = some value ∧ key ∈ r := by
  classical
  dsimp only [drestrict, drestrictRaw]
  split_ifs with h
  · exact ⟨fun hsome => ⟨hsome, h.2⟩, fun hsome => hsome.1⟩
  · constructor
    · intro hsome
      exact absurd hsome (by simp)
    · rintro ⟨hlook, hmem⟩
      exact absurd ⟨by simp [hlook], hmem⟩ h

/-- Canonical-map witness for the `SUBMAP_mono_FUPDATE_LIST` parameter `f`. -/
theorem holFmapAsFiniteSupportParamWitness_submap_mono_fupdateList_f {α β : Type}
    (f : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup f) f.finiteSupport = f := by
  cases f
  rfl

/-- Canonical-map witness for the `SUBMAP_mono_FUPDATE_LIST` parameter `g`. -/
theorem holFmapAsFiniteSupportParamWitness_submap_mono_fupdateList_g {α β : Type}
    (g : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup g) g.finiteSupport = g := by
  cases g
  rfl

/-- Original `SUBMAP_mono_FUPDATE_LIST` (`cakeml/misc/miscScript.sml`): updating a
    list of bindings preserves the submap relation when the maps already agree off
    the updated keys. -/
@[hol "cakeml/misc/miscScript.sml" "SUBMAP_mono_FUPDATE_LIST"
  (fmap_as_finite_support_parameters := [f, g])]
theorem submap_mono_fupdateList {α β : Type} [DecidableEq α] (entries : List (α × β))
    (f : HolFiniteMapExact α β) (g : HolFiniteMapExact α β)
    (agree : submap (drestrict f {key | key ∉ entries.map Prod.fst})
      (drestrict g {key | key ∉ entries.map Prod.fst})) :
    submap (f.updateListEq entries) (g.updateListEq entries) := by
  revert f g
  induction entries with
  | nil =>
    intro f g agree
    rw [show f.updateListEq ([] : List (α × β)) = f from rfl,
      show g.updateListEq ([] : List (α × β)) = g from rfl]
    intro key value hk
    have hmem : key ∈ {key | key ∉ ([] : List (α × β)).map Prod.fst} := by simp
    have hf : (drestrict f {key | key ∉ ([] : List (α × β)).map Prod.fst}).lookup key
        = some value := (drestrict_lookup_some f _ key value).mpr ⟨hk, hmem⟩
    have hg := agree key value hf
    exact (drestrict_lookup_some g _ key value).mp hg |>.1
  | cons entry entries ih =>
    obtain ⟨k, v⟩ := entry
    intro f g agree
    rw [updateListEq_cons, updateListEq_cons]
    apply ih
    intro key value hk
    obtain ⟨hlook, hmem⟩ :=
      (drestrict_lookup_some (f.updateEq (k, v)) _ key value).mp hk
    by_cases hkey : key = k
    · have hv : value = v := by
        simp only [HolFiniteMapExact.updateEq, FUPDATE_HOL, ite_eq_left hkey] at hlook
        exact (Option.some.inj hlook).symm
      rw [hv]
      refine (drestrict_lookup_some (g.updateEq (k, v)) _ key v).mpr ⟨?_, hmem⟩
      simp only [HolFiniteMapExact.updateEq, FUPDATE_HOL, ite_eq_left hkey]
    · have hfk : f.lookup key = some value := by
        simp only [HolFiniteMapExact.updateEq, FUPDATE_HOL, ite_eq_right hkey] at hlook
        exact hlook
      have hmem' : key ∈ {key | key ∉ ((k, v) :: entries).map Prod.fst} := by
        simp only [Set.mem_ofPred_eq, List.map_cons, List.mem_cons, not_or]
        exact ⟨hkey, hmem⟩
      have hg := agree key value ((drestrict_lookup_some f _ key value).mpr ⟨hfk, hmem'⟩)
      have hgk := (drestrict_lookup_some g _ key value).mp hg |>.1
      refine (drestrict_lookup_some (g.updateEq (k, v)) _ key value).mpr ⟨?_, hmem⟩
      simp only [HolFiniteMapExact.updateEq, FUPDATE_HOL, ite_eq_right hkey]
      exact hgk

end Flapjack.HolFiniteMapExact
