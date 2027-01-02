module

public import Flapjack.Basis.Pure.MlmapCorrect
public import Flapjack.Misc.BalancedMap.UnionWithKeyCorrect
public import Flapjack.FiniteMap.FmergeWithKey

@[expose] public section

/-!
# `mlmap` union theorems and `FMERGE_WITH_KEY_MAP_KEYS`

Ports of `FMERGE_WITH_KEY_MAP_KEYS`, `unionWithKey_thm` and `unionWith_thm`
from `cakeml/basis/pure/mlmapScript.sml`.  The `mlmap` statements do not
mention `CHOICE`; the proofs use the untagged balanced-map theorems that
render it by `holChoice`.
-/

namespace Flapjack.Basis.Pure.Mlmap

open Flapjack.Misc.BalancedMap Flapjack.HolFiniteMapExact
open Flapjack.Basis.Pure.MlmapFmap

private theorem fmergeMapKeys_lookup {α β : Type} (g : Set α → β → β → β)
    (m1 m2 : HolFiniteMapExact α β) (q : Set α) :
    (fmergeWithKey g (mapKeys (fun x => ({x} : Set α)) m1)
        (mapKeys (fun x => ({x} : Set α)) m2)).lookup q =
      (mapKeys (fun x => ({x} : Set α))
        (fmergeWithKey (fun k x y => g ({k} : Set α) x y) m1 m2)).lookup q := by
  classical
  by_cases hq : ∃ a : α, q = ({a} : Set α)
  · obtain ⟨a, rfl⟩ := hq
    rw [flookupFmergeWithKey]
    rw [lookup_mapKeys_of_injective singletonSet_injective m1 a,
      lookup_mapKeys_of_injective singletonSet_injective m2 a]
    rw [lookup_mapKeys_of_injective singletonSet_injective _ a]
    rw [flookupFmergeWithKey]
  · have hnot : ∀ a : α, q ≠ ({a} : Set α) := fun a h => hq ⟨a, h⟩
    rw [flookupFmergeWithKey]
    rw [lookup_mapKeys_of_not_range m1 hnot,
      lookup_mapKeys_of_not_range m2 hnot]
    rw [lookup_mapKeys_of_not_range _ hnot]

/-- HOL `FMERGE_WITH_KEY_MAP_KEYS` (`mlmapScript.sml:391-413`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "FMERGE_WITH_KEY_MAP_KEYS"
  (fmap_as_finite_support_parameters := [m1, m2])]
theorem FMERGE_WITH_KEY_MAP_KEYS {α β : Type}
    (g : Set α → β → β → β) (m1 : HolFiniteMapExact α β)
    (m2 : HolFiniteMapExact α β) :
    fmergeWithKey g (mapKeys (fun x => ({x} : Set α)) m1)
        (mapKeys (fun x => ({x} : Set α)) m2) =
      mapKeys (fun x => ({x} : Set α))
        (fmergeWithKey (fun k x y => g ({k} : Set α) x y) m1 m2) := by
  apply HolFiniteMapExact.ext_lookup
  intro q
  exact fmergeMapKeys_lookup g m1 m2 q

/-- Canonical-map witness for the first `FMERGE_WITH_KEY_MAP_KEYS` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_FMERGE_WITH_KEY_MAP_KEYS_m1
    {α β : Type} (m1 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m1) m1.finiteSupport = m1 := by
  cases m1
  rfl

/-- Canonical-map witness for the second `FMERGE_WITH_KEY_MAP_KEYS` parameter. -/
theorem holFmapAsFiniteSupportParamWitness_FMERGE_WITH_KEY_MAP_KEYS_m2
    {α β : Type} (m2 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m2) m2.finiteSupport = m2 := by
  cases m2
  rfl

private theorem holChoice_singleton {α : Type} [Nonempty α] (k : α) :
    holChoice ({k} : Set α) = k := by
  have hmem := holChoice_mem ({k} : Set α) ⟨k, by simp⟩
  simpa using hmem

/-- HOL `unionWithKey_thm` (`mlmapScript.sml:415-441`).  Length note: HOL is
    27 lines (415-441); Lean is 59 lines plus the shared holChoice_singleton
    helper (4 lines), 63 lines total (about 2.3x, disclosed over 2x). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "unionWithKey_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Basis.Pure.MlmapFmap.toFmap])]
theorem unionWithKey_thm {α β : Type} [DecidableEq α]
    (t1 t2 : Mlmap α β) (f : α → β → β → β)
    (premise : mapOk t1 ∧ mapOk t2 ∧ cmpOf t1 = cmpOf t2) :
    mapOk (Mlmap.unionWithKey f t1 t2) ∧
      cmpOf (Mlmap.unionWithKey f t1 t2) = cmpOf t1 ∧
      Flapjack.Basis.Pure.MlmapFmap.toFmap (Mlmap.unionWithKey f t1 t2) =
        fmergeWithKey f (Flapjack.Basis.Pure.MlmapFmap.toFmap t1)
          (Flapjack.Basis.Pure.MlmapFmap.toFmap t2) := by
  obtain ⟨cmp1, tree1⟩ := t1
  obtain ⟨cmp2, tree2⟩ := t2
  simp only [mapOk, cmpOf] at premise ⊢
  rcases premise with ⟨⟨hinv1, htot1⟩, ⟨hinv2, htot2⟩, hcmp⟩
  cases hcmp
  by_cases hne : Nonempty α
  · have hnonempty : Nonempty α := hne
    have hgood := Flapjack.FiniteMap.Comparison.totOrderImpGoodCmp cmp1 htot1
    have hresp : ∀ k1 k2 x y, cmp1 k1 k2 = .eq → f k1 x y = f k2 x y := by
      intro k1 k2 x y hk
      have heq : k1 = k2 := (htot1.1 k1 k2).mp hk
      subst heq
      rfl
    obtain ⟨hinvU, hmapU⟩ :=
      Flapjack.Misc.BalancedMap.unionWithKey_thm cmp1 f tree1 tree2
        ⟨hgood, hinv1, hinv2, hresp⟩
    refine ⟨⟨hinvU, htot1⟩, rfl, ?_⟩
    let F : Set α → β → β → β := fun ks a b => f (holChoice ks) a b
    have hcb : (fun (k : α) (a b : β) => F ({k} : Set α) a b) = f := by
      funext k a b
      simp only [F]
      rw [holChoice_singleton]
    rw [← Flapjack.Basis.Pure.MlmapFmap.mapKeysSingletonInj]
    simp only [Mlmap.unionWithKey]
    rw [← Flapjack.Basis.Pure.MlmapFmapThm.toFmapThm
      (tree := Flapjack.Misc.BalancedMap.unionWithKey cmp1 f tree1 tree2)
      cmp1 htot1]
    rw [show toFmap cmp1 (Flapjack.Misc.BalancedMap.unionWithKey cmp1 f tree1 tree2) =
        fmergeWithKey F (toFmap cmp1 tree1) (toFmap cmp1 tree2) from hmapU]
    rw [Flapjack.Basis.Pure.MlmapFmapThm.toFmapThm (tree := tree1) cmp1 htot1,
      Flapjack.Basis.Pure.MlmapFmapThm.toFmapThm (tree := tree2) cmp1 htot1]
    rw [FMERGE_WITH_KEY_MAP_KEYS (g := F)]
    congr 1
    rw [hcb]
  · have hne' : ¬ Nonempty α := hne
    have htip1 : tree1 = .tip := by
      cases tree1 with
      | tip => rfl
      | bin _ k _ _ _ => exact (hne' ⟨k⟩).elim
    have htip2 : tree2 = .tip := by
      cases tree2 with
      | tip => rfl
      | bin _ k _ _ _ => exact (hne' ⟨k⟩).elim
    subst htip1
    subst htip2
    refine ⟨⟨hinv1, htot1⟩, rfl, ?_⟩
    apply HolFiniteMapExact.ext_lookup
    intro q
    simp [Mlmap.unionWithKey, Flapjack.Misc.BalancedMap.unionWithKey,
      MlmapFmap.toFmap, MlmapFmap.toFmapAux,
      HolFiniteMapExact.lookup_empty, HolFiniteMapExact.flookupFmergeWithKey]

/-- HOL `unionWith_thm` (`mlmapScript.sml:451-459`). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "unionWith_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Basis.Pure.MlmapFmap.toFmap])]
theorem unionWith_thm {α β : Type} [DecidableEq α]
    (t1 t2 : Mlmap α β) (f : β → β → β)
    (premise : mapOk t1 ∧ mapOk t2 ∧ cmpOf t1 = cmpOf t2) :
    mapOk (Mlmap.unionWith f t1 t2) ∧
      cmpOf (Mlmap.unionWith f t1 t2) = cmpOf t1 ∧
      Flapjack.Basis.Pure.MlmapFmap.toFmap (Mlmap.unionWith f t1 t2) =
        fmergeWithKey (fun _ a b => f a b)
          (Flapjack.Basis.Pure.MlmapFmap.toFmap t1)
          (Flapjack.Basis.Pure.MlmapFmap.toFmap t2) := by
  have h := unionWithKey_thm t1 t2 (fun _ a b => f a b) premise
  simpa [Mlmap.unionWith, Mlmap.unionWithKey,
    Flapjack.Misc.BalancedMap.unionWith] using h

end Flapjack.Basis.Pure.Mlmap
