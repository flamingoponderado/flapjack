module

public import Flapjack.Misc.SetCoe
public import Flapjack.FiniteMap.BroadCodec
public import Flapjack.FiniteMap.DomainExact
public import Flapjack.Misc.FiniteMapApply
public import Flapjack.Misc.PredSet
public import Mathlib.Data.Set.Insert

@[expose] public section

/-!
# HOL `FRANGE` and the `FAPPLY`/`FUPDATE` laws

Counterparts for `FRANGE_DEF`, `IN_FRANGE` and `FAPPLY_FUPDATE_THM`
(`HOL/src/finite_maps/finite_mapScript.sml`) and `INJ_FAPPLY_FUPDATE`
(`cakeml/misc/miscScript.sml`).  HOL's `FRANGE f` is rendered as the set of
values of `f ' x` over `FDOM f`, i.e. the canonical carrier's `domain`; the
lookup form `{y | ∃ x, f.lookup x = some y}` is the same set, since
`f.lookup x = some y` holds exactly when `x ∈ domain` and `f ' x = y`.
`FUPDATE` is rendered by the HOL-equality form `updateEq`, matching HOL's `=`.

`holFapplyOutside` (the value of `f ' x` for `x ∉ FDOM f`) needs a
`[Nonempty β]` instance, so the declarations that mention `FAPPLY` record it
under `total_function_inhabitants`.
-/

namespace Flapjack

/-- Canonical map codec roundtrip for `FRANGE_DEF`. -/
theorem holFmapAsFiniteSupportParamWitness_holFrange_f {α β : Type}
    (f : HolFiniteMapExact α β) (key : α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).lookup key = f.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).finiteSupport = f.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f) = f := by
  cases f
  exact ⟨rfl, rfl, rfl⟩

/-- Original `FRANGE_DEF`: the range of a finite map is the set of values it
    assigns to its defined domain.  The `[Nonempty β]` instance renders HOL's
    `FAPPLY`, which is total; `FAPPLY` outside the domain is never inspected
    here because the set ranges over `FDOM f`. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FRANGE_DEF"
  (fmap_as_finite_support_parameters := [f])
  (total_function_inhabitants := [β])]
noncomputable def holFrange {α β : Type} [Nonempty β] (f : HolFiniteMapExact α β) : Set β :=
  {y | ∃ x, x ∈ f.domain ∧ holFapply f x = y}

/-- Canonical map codec roundtrip for `IN_FRANGE`. -/
theorem holFmapAsFiniteSupportParamWitness_inFrange_f {α β : Type}
    (f : HolFiniteMapExact α β) (key : α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).lookup key = f.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).finiteSupport = f.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f) = f := by
  cases f
  exact ⟨rfl, rfl, rfl⟩

/-- Original `IN_FRANGE`: membership in the range is having a defined key with
    that value, exactly as HOL's `FRANGE_DEF` unfolding states. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "IN_FRANGE"
  (fmap_as_finite_support_parameters := [f])
  (total_function_inhabitants := [β])]
theorem inFrange {α β : Type} [Nonempty β] (f : HolFiniteMapExact α β) (v : β) :
    v ∈ holFrange f ↔ ∃ k, k ∈ f.domain ∧ holFapply f k = v := Iff.rfl

/-- Canonical map codec roundtrip for the `IN_FRANGE_FLOOKUP` map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_inFrangeFlookup_f {α β : Type}
    (f : HolFiniteMapExact α β) (key : α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).lookup key = f.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).finiteSupport = f.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f) = f := by
  cases f
  exact ⟨rfl, rfl, rfl⟩

/-- Original `IN_FRANGE_FLOOKUP`: range membership is having a defined key that
    the lookup sends to that value.  The `[Nonempty β]` instance renders the
    total `FAPPLY` that `holFrange` (`FRANGE_DEF`) applies to each domain key. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "IN_FRANGE_FLOOKUP"
  (fmap_as_finite_support_parameters := [f])
  (total_function_inhabitants := [β])]
theorem inFrangeFlookup {α β : Type} [Nonempty β] (f : HolFiniteMapExact α β) (v : β) :
    v ∈ holFrange f ↔ ∃ k, f.lookup k = some v := by
  constructor
  · rintro ⟨k, hk, hkv⟩
    cases hl : f.lookup k with
    | none => exact absurd hl hk
    | some w =>
      have hwv : w = v := by
        rw [← hkv]
        exact (holFapply_of_lookup hl).symm
      exact ⟨k, by rw [hl, hwv]⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, holFapply_of_lookup hk⟩
    change f.lookup k ≠ none
    rw [hk]
    simp

/-- The lookup of an `updateEq` at the updated key and elsewhere. -/
@[simp] theorem lookup_updateEq [DecidableEq α] (map : HolFiniteMapExact α β)
    (k : α) (v : β) (x : α) :
    (map.updateEq (k, v)).lookup x = if x = k then some v else map.lookup x := rfl

/-- Canonical map codec roundtrip for `FAPPLY_FUPDATE_THM`. -/
theorem holFmapAsFiniteSupportParamWitness_holFapplyFupdate_f {α β : Type}
    (f : HolFiniteMapExact α β) (key : α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).lookup key = f.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).finiteSupport = f.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f) = f := by
  cases f
  exact ⟨rfl, rfl, rfl⟩

/-- Original `FAPPLY_FUPDATE_THM`: applying an updated map at a key gives the
    stored value at that key and the old map's value elsewhere. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FAPPLY_FUPDATE_THM"
  (fmap_as_finite_support_parameters := [f])
  (total_function_inhabitants := [β])]
theorem holFapplyFupdate {α β : Type} [DecidableEq α] [Nonempty β]
    (f : HolFiniteMapExact α β) (a : α) (b : β) (x : α) :
    holFapply (f.updateEq (a, b)) x = if x = a then b else holFapply f x := by
  by_cases h : x = a
  · simp [holFapply, HolFiniteMapExact.updateEq, FUPDATE_HOL, h]
  · simp [holFapply, HolFiniteMapExact.updateEq, FUPDATE_HOL, h]

/-- Canonical map codec roundtrip for `INJ_FAPPLY_FUPDATE`. -/
theorem holFmapAsFiniteSupportParamWitness_injFapplyFupdate_f {α β : Type}
    (f : HolFiniteMapExact α β) (key : α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).lookup key = f.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f)).finiteSupport = f.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad f) = f := by
  cases f
  exact ⟨rfl, rfl, rfl⟩

/-- Original `INJ_FAPPLY_FUPDATE`: updating an injective map at a fresh value
    keeps the extended map injective on the extended domain and range. -/
@[hol "cakeml/misc/miscScript.sml" "INJ_FAPPLY_FUPDATE"
  (fmap_as_finite_support_parameters := [f])
  (total_function_inhabitants := [β])]
theorem injFapplyFupdate {α β : Type} [DecidableEq α] [Nonempty β]
    (f : HolFiniteMapExact α β) (s : Set α) (k : α) (v : β) (t : Set β)
    (h : holInj (fun x => holFapply f x) f.domain (holFrange f) ∧
      s = insert k f.domain ∧ v ∉ holFrange f ∧ t = insert v (holFrange f)) :
    holInj (fun x => holFapply (f.updateEq (k, v)) x) s t := by
  obtain ⟨hinj, hs, hv, ht⟩ := h
  obtain ⟨-, hinj2⟩ := hinj
  subst hs
  subst ht
  constructor
  · intro x hx
    show holFapply (f.updateEq (k, v)) x ∈ insert v (holFrange f)
    by_cases hxk : x = k
    · subst hxk
      simp [holFapplyFupdate, Set.mem_insert_iff]
    · have hxd : x ∈ f.domain := by
        rcases Set.mem_insert_iff.mp hx with h | h
        · exact absurd h hxk
        · exact h
      rw [holFapplyFupdate, ite_eq_right hxk]
      rw [Set.mem_insert_iff]
      exact Or.inr ⟨x, hxd, rfl⟩
  · intro x y hxy heq
    obtain ⟨hx, hy⟩ := hxy
    by_cases hxk : x = k
    · by_cases hyk : y = k
      · exact hxk.trans hyk.symm
      · have hyd : y ∈ f.domain := by
          rcases Set.mem_insert_iff.mp hy with h | h
          · exact absurd h hyk
          · exact h
        simp only [holFapplyFupdate, ite_eq_left hxk, ite_eq_right hyk] at heq
        have hvmem : v ∈ holFrange f := by
          rw [heq]
          exact ⟨y, hyd, rfl⟩
        exact absurd hvmem hv
    · have hxd : x ∈ f.domain := by
        rcases Set.mem_insert_iff.mp hx with h | h
        · exact absurd h hxk
        · exact h
      by_cases hyk : y = k
      · simp only [holFapplyFupdate, ite_eq_right hxk, ite_eq_left hyk] at heq
        have hvmem : v ∈ holFrange f := by
          rw [← heq]
          exact ⟨x, hxd, rfl⟩
        exact absurd hvmem hv
      · have hyd : y ∈ f.domain := by
          rcases Set.mem_insert_iff.mp hy with h | h
          · exact absurd h hyk
          · exact h
        simp only [holFapplyFupdate, ite_eq_right hxk, ite_eq_right hyk] at heq
        exact hinj2 x y ⟨hxd, hyd⟩ heq

end Flapjack
