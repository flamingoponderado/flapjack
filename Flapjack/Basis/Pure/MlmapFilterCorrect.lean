module

public import Flapjack.Basis.Pure.MlmapCorrect
public import Flapjack.Basis.Pure.MlmapProofs
public import Flapjack.Basis.Pure.MlmapFmapThm
public import Flapjack.Misc.BalancedMap.FilterWithKeyCorrect
public import Flapjack.FiniteMap.FmergeWithKey
public import Flapjack.FiniteMap.DiffExact
public import Mathlib.Data.Set.Lattice.Bounded

@[expose] public section

/-!
# `mlmap` filter theorems and `FDIFF_MAP_KEYS`

Ports of `FDIFF_MAP_KEYS`, `filterWithKey_thm`, `filter_thm` and
`filterWithKey_all` from `cakeml/basis/pure/mlmapScript.sml`.  The `mlmap`
statements do not mention `CHOICE`; the proofs use the untagged balanced-map
theorems that render it by `holChoice`.
-/

namespace Flapjack.Basis.Pure.Mlmap

open Flapjack.HolFiniteMapExact
open Flapjack.Misc.BalancedMap
open Flapjack.Basis.Pure.MlmapFmap

private def balancedRemovedSet {κ ν : Type} [Nonempty κ] (f : κ → ν → Bool)
    (m : HolFiniteMapExact (Set κ) ν) : Set (Set κ) :=
  {q | ∃ v : ν, m.lookup q = some v ∧ f (holChoice q) v = false}

private def rawRemovedSet {α β : Type} (f : α → β → Bool)
    (m : HolFiniteMapExact α β) : Set α :=
  {k | ∃ v : β, m.lookup k = some v ∧ f k v = false}

private theorem holChoice_singleton {α : Type} [Nonempty α] (k : α) :
    holChoice ({k} : Set α) = k := by
  have hmem := holChoice_mem ({k} : Set α) ⟨k, by simp⟩
  simpa using hmem

/-- HOL `FDIFF_MAP_KEYS` (`mlmapScript.sml:483-499`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "FDIFF_MAP_KEYS"
  (fmap_as_finite_support_parameters := [m])]
theorem FDIFF_MAP_KEYS {α β : Type}
    (ks : Set (Set α)) (m : HolFiniteMapExact α β)
    (hks : ∀ x : Set α, x ∈ ks → ∃ a : α, x = ({a} : Set α)) :
    fdiff (mapKeys (fun x => ({x} : Set α)) m) ks =
      mapKeys (fun x => ({x} : Set α)) (fdiff m (Set.sUnion ks)) := by
  classical
  apply HolFiniteMapExact.ext_lookup
  intro q
  by_cases hq : ∃ a : α, q = ({a} : Set α)
  · obtain ⟨a, rfl⟩ := hq
    have hmemiff : ({a} : Set α) ∈ ks ↔ a ∈ Set.sUnion ks := by
      constructor
      · intro h
        exact Set.mem_sUnion.mpr ⟨{a}, h, by simp⟩
      · intro h
        rcases Set.mem_sUnion.mp h with ⟨s, hsks, has⟩
        rcases hks s hsks with ⟨b, rfl⟩
        have hab : a = b := by simpa using has
        subst hab
        exact hsks
    rw [lookup_fdiff, lookup_mapKeys_of_injective singletonSet_injective m a,
      lookup_mapKeys_of_injective singletonSet_injective _ a, lookup_fdiff]
    by_cases h : ({a} : Set α) ∈ ks
    · have h' : a ∈ Set.sUnion ks := hmemiff.mp h
      simp [h, h']
    · have h' : a ∉ Set.sUnion ks := fun hm => h (hmemiff.mpr hm)
      simp [h, h']
  · have hnot : ∀ a : α, q ≠ ({a} : Set α) := fun a h => hq ⟨a, h⟩
    rw [lookup_fdiff, lookup_mapKeys_of_not_range m hnot,
      lookup_mapKeys_of_not_range _ hnot]
    by_cases h : q ∈ ks
    · simp [h]
    · simp [h]

/-- Canonical-map witness for the `FDIFF_MAP_KEYS` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_FDIFF_MAP_KEYS_m
    {α β : Type} (m : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m) m.finiteSupport = m := by
  cases m
  rfl

/-- HOL `filterWithKey_thm` (`mlmapScript.sml:501-560`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "filterWithKey_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Basis.Pure.MlmapFmap.toFmap])
  (total_function_inhabitants := [α, β])]
theorem filterWithKey_thm {α β : Type} [DecidableEq α] [Nonempty α] [Nonempty β]
    (t : Mlmap α β) (f : α → β → Bool) (h : mapOk t) :
    mapOk (Mlmap.filterWithKey f t) ∧
      Flapjack.Basis.Pure.MlmapFmap.toFmap (Mlmap.filterWithKey f t) =
        fdiff (Flapjack.Basis.Pure.MlmapFmap.toFmap t)
          {k : α | ∃ v : β,
            (Flapjack.Basis.Pure.MlmapFmap.toFmap t).lookup k = some v ∧
              f k v = false} := by
  classical
  obtain ⟨cmp, tree⟩ := t
  obtain ⟨hinv, htot⟩ := h
  have hgood := Flapjack.FiniteMap.Comparison.totOrderImpGoodCmp cmp htot
  have hresp : ∀ k1 k2 x, cmp k1 k2 = .eq → f k1 x = f k2 x := by
    intro k1 k2 x hk
    have heq : k1 = k2 := (htot.1 k1 k2).mp hk
    subst heq
    rfl
  have hbal := Flapjack.Misc.BalancedMap.filterWithKeyThm f tree cmp
    ⟨hgood, hinv, hresp⟩
  let M : HolFiniteMapExact α β := MlmapFmap.toFmap (.mk cmp tree)
  have hTb : Flapjack.Misc.BalancedMap.toFmap cmp tree =
      mapKeys (fun x => ({x} : Set α)) M := by
    simpa only [M] using
      MlmapFmapThm.toFmapThm (tree := tree) cmp htot
  have hmapB : Flapjack.Misc.BalancedMap.toFmap cmp
      (Flapjack.Misc.BalancedMap.filterWithKey f tree) =
      fdiff (mapKeys (fun x => ({x} : Set α)) M)
        (balancedRemovedSet f (mapKeys (fun x => ({x} : Set α)) M)) := by
    have h1 : Flapjack.Misc.BalancedMap.toFmap cmp
        (Flapjack.Misc.BalancedMap.filterWithKey f tree) =
        fdiff (Flapjack.Misc.BalancedMap.toFmap cmp tree)
          (balancedRemovedSet f (Flapjack.Misc.BalancedMap.toFmap cmp tree)) := by
      simpa [balancedRemovedSet] using hbal.2
    rw [h1, hTb]
  constructor
  · exact ⟨hbal.1, htot⟩
  · change MlmapFmap.toFmap (Mlmap.filterWithKey f (.mk cmp tree)) =
      fdiff M (rawRemovedSet f M)
    rw [← MlmapFmap.mapKeysSingletonInj]
    simp only [Mlmap.filterWithKey]
    rw [← MlmapFmapThm.toFmapThm
      (tree := Flapjack.Misc.BalancedMap.filterWithKey f tree) cmp htot]
    rw [hmapB]
    have hSBsing : ∀ q : Set α,
        q ∈ balancedRemovedSet f (mapKeys (fun x => ({x} : Set α)) M) →
          ∃ a : α, q = ({a} : Set α) := by
      intro q hq
      rcases hq with ⟨v, hv, _hfv⟩
      have hdom : (mapKeys (fun x => ({x} : Set α)) M).lookup q ≠ none := by
        rw [hv]
        simp
      have hspec := (HolFiniteMapExact.mapKeys_spec
        (α := α) (β := β) (γ := Set α)
        (f := fun x : α => ({x} : Set α)) M).1 q
      obtain ⟨a, _ha, hqa⟩ := hspec.mp hdom
      exact ⟨a, hqa⟩
    have hUnion : Set.sUnion
        (balancedRemovedSet f (mapKeys (fun x => ({x} : Set α)) M)) =
        rawRemovedSet f M := by
      ext a
      constructor
      · intro ha
        rw [Set.mem_sUnion] at ha
        rcases ha with ⟨s, hs, has⟩
        rcases hSBsing s hs with ⟨b, rfl⟩
        rcases hs with ⟨v, hv, hfv⟩
        have hMb : M.lookup b = some v := by
          simpa [lookup_mapKeys_of_injective singletonSet_injective M b] using hv
        rw [holChoice_singleton] at hfv
        have hab : a = b := by simpa using has
        subst hab
        exact ⟨v, hMb, hfv⟩
      · intro ha
        change ∃ w : β, M.lookup a = some w ∧ f a w = false at ha
        rcases ha with ⟨v, hv, hfv⟩
        have hmem : ({a} : Set α) ∈
            balancedRemovedSet f (mapKeys (fun x => ({x} : Set α)) M) := by
          refine ⟨v, ?_, ?_⟩
          · simpa [lookup_mapKeys_of_injective singletonSet_injective M a] using hv
          · rwa [holChoice_singleton]
        exact Set.mem_sUnion.mpr ⟨{a}, hmem, by simp⟩
    have hfdiff := FDIFF_MAP_KEYS
      (balancedRemovedSet f (mapKeys (fun x => ({x} : Set α)) M)) M hSBsing
    rw [hfdiff, hUnion]

/-- HOL `filter_thm` (`mlmapScript.sml:570-577`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "filter_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Basis.Pure.MlmapFmap.toFmap])
  (total_function_inhabitants := [α, β])]
theorem filter_thm {α β : Type} [DecidableEq α] [Nonempty α] [Nonempty β]
    (t : Mlmap α β) (f : β → Bool) (h : mapOk t) :
    mapOk (Mlmap.filter f t) ∧
      Flapjack.Basis.Pure.MlmapFmap.toFmap (Mlmap.filter f t) =
        fdiff (Flapjack.Basis.Pure.MlmapFmap.toFmap t)
          {k : α | ∃ v : β,
            (Flapjack.Basis.Pure.MlmapFmap.toFmap t).lookup k = some v ∧
              f v = false} := by
  have h' := filterWithKey_thm t (fun _ (x : β) => f x) h
  have hfilter : Mlmap.filter f t =
      Mlmap.filterWithKey (fun _ (x : β) => f x) t := rfl
  rw [hfilter]
  simpa [rawRemovedSet] using h'

/-- HOL `filterWithKey_all` (`mlmapScript.sml:597-603`).  Length note: HOL is
    7 lines (597-603); Lean is 23 lines (about 3.3x, disclosed over 2x). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "filterWithKey_all"
  (total_function_inhabitants := [α, β])]
theorem filterWithKey_all {α β : Type} [Nonempty α] [Nonempty β]
    (t : Mlmap α β) (f : α → β → Bool) (h : mapOk t) :
    Mlmap.all f (Mlmap.filterWithKey f t) = true := by
  classical
  obtain ⟨cmp, tree⟩ := t
  obtain ⟨hinv, htot⟩ := h
  have hfilt := filterWithKey_thm (.mk cmp tree) f ⟨hinv, htot⟩
  rw [all_thm (Mlmap.filterWithKey f (.mk cmp tree)) f hfilt.1]
  intro k v hlook
  have hlook' : Mlmap.lookup (Mlmap.filterWithKey f (.mk cmp tree)) k = some v := hlook
  rw [MlmapFmapThm.lookup_thm _ k hfilt.1, hfilt.2,
    lookup_fdiff] at hlook'
  by_cases hmem : k ∈ {q : α | ∃ w : β,
      (MlmapFmap.toFmap (.mk cmp tree)).lookup q = some w ∧ f q w = false}
  · simp [hmem] at hlook'
  · have hlookT : (MlmapFmap.toFmap (.mk cmp tree)).lookup k = some v := by
      simpa [hmem] using hlook'
    cases hfv : f k v with
    | true => rfl
    | false =>
        exact (hmem ⟨v, hlookT, hfv⟩).elim

end Flapjack.Basis.Pure.Mlmap
