module

public import Flapjack.Basis.Pure.MlmapFmap
public import Flapjack.Misc.BalancedMap.CardinalityCorrect
public import Flapjack.Misc.BalancedMap.Semantics

@[expose] public section

/-!
`mlmap$to_fmap_thm`: the balanced-map finite map and the mlmap finite map are
related by the `x ↦ {x}` rename.

This lives beside `MlmapFmap` rather than in it because the observation
qualifier requires each producer to resolve to an *imported* tagged
declaration, and `MlmapFmap` declares one of the two producers itself.
-/

namespace Flapjack.Basis.Pure.MlmapFmapThm

open Flapjack.Basis.Pure.Mlmap Flapjack.Misc.BalancedMap Flapjack.HolFiniteMapExact

/-- Exact port of HOL `to_fmap_thm` (`mlmapScript.sml:211-241`): under a total
    order, the balanced-map finite map (keyed by comparator-equivalence sets)
    is the mlmap finite map renamed by `x ↦ {x}`.  Both sides are observations
    of the reviewed canonical map producers `BalancedMap.toFmap` and
    `MlmapFmap.toFmap`; `DecidableEq α` renders HOL's total `=` used by the
    finite-map update inside those producers. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "to_fmap_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap, Flapjack.Basis.Pure.MlmapFmap.toFmap])]
theorem toFmapThm {α β : Type} [DecidableEq α] (tree : Map α β)
    (cmp : α → α → Ordering) (h : Flapjack.FiniteMap.Toto.totOrd cmp) :
    Flapjack.Misc.BalancedMap.toFmap cmp tree =
      mapKeys (fun x => ({x} : Set α)) (Flapjack.Basis.Pure.MlmapFmap.toFmap (.mk cmp tree)) := by
  classical
  induction tree with
  | tip => exact Flapjack.Basis.Pure.MlmapFmap.mapKeysSingleton_empty.symm
  | bin n k v l r ihl ihr =>
    simp only [Flapjack.Misc.BalancedMap.toFmap, Flapjack.Basis.Pure.MlmapFmap.toFmap,
      Flapjack.Basis.Pure.MlmapFmap.toFmapAux] at ihl ihr ⊢
    rw [← Flapjack.Basis.Pure.MlmapFmap.mapKeysSingletonUpdate,
      ← Flapjack.Basis.Pure.MlmapFmap.mapKeysSingletonUnion, ← ihl, ← ihr,
      Flapjack.Basis.Pure.MlmapFmap.totOrd_keySet cmp k h]

/-- Exact port of HOL `insert_thm` (`mlmapScript.sml:328-343`): inserting keeps
    the map well formed and updates its finite map at the raw key. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "insert_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Basis.Pure.MlmapFmap.toFmap])]
theorem insert_thm {α β : Type} [DecidableEq α] (m : Mlmap α β) (k : α) (v : β)
    (h : mapOk m) :
    mapOk (Mlmap.insert m k v) ∧
      Flapjack.Basis.Pure.MlmapFmap.toFmap (Mlmap.insert m k v) =
        (Flapjack.Basis.Pure.MlmapFmap.toFmap m).updateEq (k, v) := by
  classical
  obtain ⟨cmp, tree⟩ := m
  obtain ⟨hinv, htot⟩ := h
  have hgood : Flapjack.FiniteMap.Comparison.goodCmp cmp :=
    Flapjack.FiniteMap.Comparison.totOrderImpGoodCmp cmp htot
  have hins := insertThm cmp k v tree ⟨hgood, hinv⟩
  have hkey : keySet cmp k = ({k} : Set α) :=
    Flapjack.Basis.Pure.MlmapFmap.totOrd_keySet cmp k htot
  constructor
  · exact ⟨hins.1, htot⟩
  · rw [← Flapjack.Basis.Pure.MlmapFmap.mapKeysSingletonInj]
    simp only [Flapjack.Basis.Pure.Mlmap.insert]
    rw [← toFmapThm (tree := Flapjack.Misc.BalancedMap.insert cmp k v tree) cmp htot,
      hins.2, toFmapThm (tree := tree) cmp htot,
      ← Flapjack.Basis.Pure.MlmapFmap.mapKeysSingletonUpdate, hkey]

/-- Exact port of HOL `lookup_thm` (`mlmapScript.sml:589-604`): under
    `map_ok`, the tree lookup equals the finite map's lookup at the raw key. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "lookup_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Basis.Pure.MlmapFmap.toFmap])]
theorem lookup_thm {α β : Type} [DecidableEq α] (m : Mlmap α β) (k : α) (h : mapOk m) :
    Mlmap.lookup m k = (Flapjack.Basis.Pure.MlmapFmap.toFmap m).lookup k := by
  classical
  obtain ⟨cmp, tree⟩ := m
  obtain ⟨hinv, htot⟩ := h
  have hgood : Flapjack.FiniteMap.Comparison.goodCmp cmp :=
    Flapjack.FiniteMap.Comparison.totOrderImpGoodCmp cmp htot
  have hkey : keySet cmp k = ({k} : Set α) :=
    Flapjack.Basis.Pure.MlmapFmap.totOrd_keySet cmp k htot
  have hlook := lookupThm cmp k tree ⟨hgood, hinv⟩
  have hfmap := toFmapThm (tree := tree) cmp htot
  simp only [Flapjack.Basis.Pure.Mlmap.lookup]
  rw [hlook, hkey, hfmap]
  exact Flapjack.HolFiniteMapExact.lookup_mapKeys_of_injective
    Flapjack.Basis.Pure.MlmapFmap.singletonSet_injective _ k

/-- Exact port of HOL `size_thm` (`mlmapScript.sml:250-264`): under `map_ok`,
    the tree size is the cardinality of the finite map's domain. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "size_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Basis.Pure.MlmapFmap.toFmap])]
theorem size_thm {α β : Type} [DecidableEq α] (m : Mlmap α β) (h : mapOk m) :
    Mlmap.size m = (Flapjack.Basis.Pure.MlmapFmap.toFmap m).card := by
  classical
  obtain ⟨cmp, tree⟩ := m
  obtain ⟨hinv, htot⟩ := h
  have hgood : Flapjack.FiniteMap.Comparison.goodCmp cmp :=
    Flapjack.FiniteMap.Comparison.totOrderImpGoodCmp cmp htot
  have hsize := sizeThm cmp tree ⟨hgood, hinv⟩
  have hfmap := toFmapThm (tree := tree) cmp htot
  simp only [Flapjack.Basis.Pure.Mlmap.size]
  rw [hsize, hfmap]
  exact Flapjack.Basis.Pure.MlmapFmap.card_mapKeys_of_injective
    Flapjack.Basis.Pure.MlmapFmap.singletonSet_injective _

end Flapjack.Basis.Pure.MlmapFmapThm
