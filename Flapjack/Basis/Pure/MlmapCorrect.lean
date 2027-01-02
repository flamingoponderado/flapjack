module

public import Flapjack.Basis.Pure.MlmapFmap
public import Flapjack.Basis.Pure.MlmapFmapThm
public import Flapjack.Misc.BalancedMap.DeleteCorrect
public import Flapjack.Misc.BalancedMap.UnionCorrect
public import Flapjack.Misc.BalancedMap.FoldCorrect
public import Flapjack.Misc.Sorting

@[expose] public section

/-!
# Correctness theorems of CakeML's `mlmap`

Ports of the remaining `mlmapScript.sml` theorems that build on the reviewed
balanced-map correctness results: `lookup_delete`, `delete_thm`, `union_thm`,
`MAP_FST_toAscList` and `MEM_toAscList`.
-/

namespace Flapjack.Basis.Pure.Mlmap

open Flapjack.Misc.BalancedMap
open Flapjack.HolFiniteMapExact
open Flapjack.Basis.Pure.MlmapFmap
open Flapjack.FiniteMap.Comparison

/-- Exact port of HOL `lookup_delete` (`mlmapScript.sml:147-175`): under
    `map_ok`, deleting `k1` clears its lookup and leaves every other key
    unchanged.  `DecidableEq α` renders HOL's total `=` in the key test; the
    two `Nonempty` instances come only through `delete`'s reviewed transitive
    `total_function_inhabitants` rendering. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "lookup_delete"
  (total_function_inhabitants := [α, β])]
theorem lookup_delete {α β : Type} [DecidableEq α] [Nonempty α] [Nonempty β]
    (m : Mlmap α β) (k1 k2 : α) (h : mapOk m) :
    Mlmap.lookup (Mlmap.delete m k1) k2 =
      if k1 = k2 then none else Mlmap.lookup m k2 := by
  obtain ⟨cmp, tree⟩ := m
  obtain ⟨hinv, htot⟩ := h
  have hgood := totOrderImpGoodCmp cmp htot
  have hdel := Flapjack.Misc.BalancedMap.lookupDelete cmp tree k2 k1 ⟨hgood, hinv⟩
  simp only [Mlmap.lookup, Mlmap.delete]
  rw [hdel]
  by_cases hk : k1 = k2
  · have heq : cmp k2 k1 = .eq := (htot.1 k2 k1).mpr hk.symm
    rw [ite_eq_left heq, ite_eq_left hk]
  · have hne : cmp k2 k1 ≠ .eq := fun hc => hk ((htot.1 k2 k1).mp hc).symm
    rw [ite_eq_right hne, ite_eq_right hk]

/-- Exact port of HOL `delete_thm` (`mlmapScript.sml:347-365`): deleting a key
    keeps the map well formed and domain-subtracts the raw key from the finite
    map.  `DecidableEq α` renders HOL's total `=` in `to_fmap` and the domain
    subtraction; the two `Nonempty` instances come only through `delete`'s
    reviewed transitive `total_function_inhabitants` rendering. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "delete_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Basis.Pure.MlmapFmap.toFmap])
  (total_function_inhabitants := [α, β])]
theorem delete_thm {α β : Type} [DecidableEq α] [Nonempty α] [Nonempty β]
    (m : Mlmap α β) (k : α) (h : mapOk m) :
    mapOk (Mlmap.delete m k) ∧
      Flapjack.Basis.Pure.MlmapFmap.toFmap (Mlmap.delete m k) =
        (Flapjack.Basis.Pure.MlmapFmap.toFmap m).eraseEq k := by
  obtain ⟨cmp, tree⟩ := m
  obtain ⟨hinv, htot⟩ := h
  have hgood := totOrderImpGoodCmp cmp htot
  have hdel := Flapjack.Misc.BalancedMap.deleteThm tree cmp k ⟨hgood, hinv⟩
  have hdelOk : mapOk (.mk cmp (Flapjack.Misc.BalancedMap.delete cmp k tree) :
      Mlmap α β) := ⟨hdel.1, htot⟩
  constructor
  · exact hdelOk
  · rw [← MlmapFmap.mapKeysSingletonInj]
    simp only [Mlmap.delete]
    rw [← MlmapFmapThm.toFmapThm
      (tree := Flapjack.Misc.BalancedMap.delete cmp k tree) cmp htot]
    rw [hdel.2]
    rw [← MlmapFmap.mapKeysSingletonErase]
    rw [← MlmapFmapThm.toFmapThm (tree := tree) cmp htot]
    rw [← MlmapFmap.totOrd_keySet cmp k htot]
    apply HolFiniteMapExact.ext_lookup
    intro query
    rw [Flapjack.Misc.BalancedMap.drestrict_domain_erase_lookup]
    simp [HolFiniteMapExact.eraseEq, Flapjack.FDOMSUB_HOL]

/-- Exact port of HOL `union_thm` (`mlmapScript.sml:367-389`): left-biased
    union keeps the first map's comparator, preserves well-formedness under two
    well-formed maps with equal comparators, and unions the finite maps with
    the second map's bindings shadowed.  `DecidableEq α` renders HOL's total
    `=` used by `to_fmap`. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "union_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Basis.Pure.MlmapFmap.toFmap])]
theorem union_thm {α β : Type} [DecidableEq α] (t1 t2 : Mlmap α β)
    (h : mapOk t1 ∧ mapOk t2 ∧ cmpOf t1 = cmpOf t2) :
    mapOk (Mlmap.union t1 t2) ∧
      cmpOf (Mlmap.union t1 t2) = cmpOf t1 ∧
      Flapjack.Basis.Pure.MlmapFmap.toFmap (Mlmap.union t1 t2) =
        (Flapjack.Basis.Pure.MlmapFmap.toFmap t1).union
          (Flapjack.Basis.Pure.MlmapFmap.toFmap t2) := by
  obtain ⟨cmp1, tree1⟩ := t1
  obtain ⟨cmp2, tree2⟩ := t2
  simp only [mapOk, cmpOf] at h ⊢
  rcases h with ⟨⟨hinv1, htot1⟩, ⟨hinv2, htot2⟩, hcmp⟩
  cases hcmp
  have hgood := totOrderImpGoodCmp cmp1 htot1
  have hu := Flapjack.Misc.BalancedMap.unionThm cmp1 tree1 tree2
    ⟨hgood, hinv1, hinv2⟩
  refine ⟨⟨hu.1, htot1⟩, rfl, ?_⟩
  rw [← MlmapFmap.mapKeysSingletonInj]
  simp only [Mlmap.union]
  rw [← MlmapFmapThm.toFmapThm
    (tree := Flapjack.Misc.BalancedMap.union cmp1 tree1 tree2) cmp1 htot1]
  rw [hu.2]
  rw [← MlmapFmap.mapKeysSingletonUnion]
  rw [← MlmapFmapThm.toFmapThm (tree := tree1) cmp1 htot1]
  rw [← MlmapFmapThm.toFmapThm (tree := tree2) cmp1 htot1]

/-- Exact port of HOL `MAP_FST_toAscList` (`mlmapScript.sml:605-623`): under
    `map_ok`, the ascending key projection is sorted by the stored comparator,
    has distinct keys, and has exactly the finite map's domain as its element
    set.  `DecidableEq α` renders HOL's total `=` used by `to_fmap`.  Length
    note: HOL is 19 lines (605-623); Lean is 59 lines (about 3.1x, disclosed
    over 2x). -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "MAP_FST_toAscList"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Basis.Pure.MlmapFmap.toFmap])]
theorem MAP_FST_toAscList {α β : Type} [DecidableEq α] (t : Mlmap α β)
    (h : mapOk t) :
    Flapjack.holSorted (fun x y : α => cmpOf t x y = .lt)
        (List.map Prod.fst (Mlmap.toAscList t)) ∧
      (List.map Prod.fst (Mlmap.toAscList t)).Nodup ∧
      (Flapjack.Basis.Pure.MlmapFmap.toFmap t).domain =
        {x : α | x ∈ List.map Prod.fst (Mlmap.toAscList t)} := by
  obtain ⟨cmp, tree⟩ := t
  obtain ⟨hinv, htot⟩ := h
  have hgood := totOrderImpGoodCmp cmp htot
  have hbal := Flapjack.Misc.BalancedMap.map_fst_toAscList cmp tree ⟨hgood, hinv⟩
  have hfmap := MlmapFmapThm.toFmapThm (tree := tree) cmp htot
  have hsorted : Flapjack.holSorted (fun x y : α => cmp x y = .lt)
      (List.map Prod.fst (Mlmap.toAscList (.mk cmp tree))) := by
    simpa only [Mlmap.toAscList] using hbal.1
  refine ⟨hsorted, ?_, ?_⟩
  · apply Flapjack.holSorted_all_distinct _ (fun x y : α => cmp x y = .lt)
    · constructor
      · intro x hx
        have heq : cmp x x = .eq := (htot.1 x x).mpr rfl
        cases heq.symm.trans hx
      · intro x y z hxy
        exact htot.2.2 x y z hxy
    · exact hsorted
  · ext q
    constructor
    · intro hq
      have hqBal : ({q} : Set α) ∈
          (Flapjack.Misc.BalancedMap.toFmap cmp tree).domain := by
        rw [hfmap]
        change (mapKeys (fun x => ({x} : Set α))
          (MlmapFmap.toFmap (.mk cmp tree))).lookup ({q} : Set α) ≠ none
        rw [HolFiniteMapExact.lookup_mapKeys_of_injective
          MlmapFmap.singletonSet_injective _ q]
        exact hq
      have hdomBal := hbal.2
      rw [hdomBal] at hqBal
      rcases hqBal with ⟨x, hx, hxq⟩
      simp only [Set.mem_ofPred_eq] at hx
      have hxkey := MlmapFmap.totOrd_keySet cmp x htot
      rw [hxkey] at hxq
      have hxeq : x = q := by
        have hmem := congrArg (fun s : Set α => x ∈ s) hxq
        simpa using hmem
      subst hxeq
      exact hx
    · intro hq
      have himg : keySet cmp q ∈
          (Flapjack.Misc.BalancedMap.toFmap cmp tree).domain := by
        have hdomBal := hbal.2
        rw [hdomBal]
        exact ⟨q, hq, rfl⟩
      rw [hfmap] at himg
      rw [MlmapFmap.totOrd_keySet cmp q htot] at himg
      change (mapKeys (fun x => ({x} : Set α))
        (MlmapFmap.toFmap (.mk cmp tree))).lookup ({q} : Set α) ≠ none at himg
      rw [HolFiniteMapExact.lookup_mapKeys_of_injective
        MlmapFmap.singletonSet_injective _ q] at himg
      exact himg

/-- Exact port of HOL `MEM_toAscList` (`mlmapScript.sml:625-641`): every
    binding of the ascending traversal is a defined binding of the finite map.
    `DecidableEq α` renders HOL's total `=` used by `to_fmap`. -/
@[hol "cakeml/basis/pure/mlmapScript.sml" "MEM_toAscList"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Basis.Pure.MlmapFmap.toFmap])]
theorem MEM_toAscList {α β : Type} [DecidableEq α] (m : Mlmap α β)
    (k : α) (v : β) (h : mapOk m ∧ (k, v) ∈ Mlmap.toAscList m) :
    (Flapjack.Basis.Pure.MlmapFmap.toFmap m).lookup k = some v := by
  obtain ⟨cmp, tree⟩ := m
  obtain ⟨hinv, htot⟩ := h.1
  have hgood := totOrderImpGoodCmp cmp htot
  have hmem : (k, v) ∈ Flapjack.Misc.BalancedMap.toAscList tree := h.2
  have hbal := Flapjack.Misc.BalancedMap.mem_toAscList cmp tree k v
    ⟨hgood, hinv, hmem⟩
  have hfmap := MlmapFmapThm.toFmapThm (tree := tree) cmp htot
  rw [hfmap] at hbal
  rw [MlmapFmap.totOrd_keySet cmp k htot] at hbal
  rw [HolFiniteMapExact.lookup_mapKeys_of_injective
    MlmapFmap.singletonSet_injective _ k] at hbal
  exact hbal

end Flapjack.Basis.Pure.Mlmap
