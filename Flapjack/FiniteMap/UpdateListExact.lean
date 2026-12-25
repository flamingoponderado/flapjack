module

public import Flapjack.Pancake.Semantics.CrepSem.HOLState
public import Flapjack.FiniteMap.MapKeys
public import Flapjack.Misc.Disjoint

@[expose] public section

/-! HOL list updates in the canonical finite-support representation. -/
namespace Flapjack.HolFiniteMapExact

/-- Update a finite map from left to right using HOL logical equality. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FUPDATE_LIST" (fmap_as_finite_support_result)]
noncomputable def holUpdateList {K V : Type} (map : HolFiniteMapExact K V)
    (entries : List (K × V)) : HolFiniteMapExact K V := by
  classical
  exact map.updateListEq entries

/-- Lookup agrees with the independently defined HOL-shaped update fold. -/
theorem holFmapAsFiniteSupportResultWitness_holUpdateList {K V : Type}
    (map : HolFiniteMapExact K V) (entries : List (K × V)) (key : K) :
    (holUpdateList map entries).lookup key = @FUPDATE_LIST_HOL K V (Classical.typeDecidableEq K) map.lookup entries key := by
  classical
  rfl

/-- Canonical standalone-map witness for the `FUPDATE_LIST_APPEND_COMMUTES`
    map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_updateListEq_append_commutes_fm
    {α β : Type} (fm : HolFiniteMapExact α β) :
    ofBroadlookup (toBroadlookup fm) fm.finiteSupport = fm := by
  cases fm
  rfl

/-- Original `FUPDATE_LIST_APPEND_COMMUTES`
    (`HOL/src/finite_maps/finite_mapScript.sml:2960`): updates with key-disjoint
    association lists commute. The typed capture `source_theorem_typed` in
    `fupdate_list_append_commutes_probe.out` gives
    `∀(l1 :(α # β) list) (l2 :(α # β) list) (fm :α |-> β).
    DISJOINT (set (MAP FST l1)) (set (MAP FST l2)) ⇒
    fm |++ l1 |++ l2 = fm |++ l2 |++ l1`. The Lean statement keeps the binder
    order l1, l2, fm and the single disjointness premise as one hypothesis,
    renders `|++` as `updateListEq`, `DISJOINT (set (MAP FST _))` with the
    tagged `holDisjoint` over the key-set predicates, and uses the reviewed
    canonical `HolFiniteMapExact` carrier for `fm`; the proof reuses the raw
    `FUPDATE_LIST_APPEND_COMMUTES_HOL` lemma at the carrier's lookup. -/
@[hol "HOL/src/finite_maps/finite_mapScript.sml" "FUPDATE_LIST_APPEND_COMMUTES"
  (fmap_as_finite_support_parameters := [fm])]
theorem updateListEq_append_commutes {α β : Type} [DecidableEq α]
    (l1 l2 : List (α × β)) (fm : HolFiniteMapExact α β)
    (h : holDisjoint { key | key ∈ l1.map Prod.fst }
      { key | key ∈ l2.map Prod.fst }) :
    (fm.updateListEq l1).updateListEq l2 =
      (fm.updateListEq l2).updateListEq l1 := by
  have h' : ∀ key, key ∈ l1.map Prod.fst → key ∉ l2.map Prod.fst := by
    intro key h1 h2
    exact (inDisjoint _ _).mp h ⟨key, h1, h2⟩
  apply ext_lookup
  intro key
  exact congrFun (FUPDATE_LIST_APPEND_COMMUTES_HOL l1 l2 fm.lookup h') key

end Flapjack.HolFiniteMapExact
