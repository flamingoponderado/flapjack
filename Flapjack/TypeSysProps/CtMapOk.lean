module

public import Flapjack.TypeSoundInvariants.CtorMap
public import Flapjack.FiniteMap.UnionExact
public import Flapjack.Misc.Disjoint
public import Flapjack.Misc.FiniteMapRange
public import Flapjack.Misc.FmapComp

@[expose] public section

/-!
# Constructor-map union

Counterpart of `ctMap_ok_merge_imp`
(`cakeml/semantics/proofs/typeSysPropsScript.sml`): the union of two
well-formed constructor maps stays well-formed when their projected type
identifiers are disjoint.  HOL writes the projection as `SND o SND` over the
right-nested entry `mlstring list # t list # num`; Lean renders it as
`fun p => p.2.2` and `o_f` as the tagged `composeFun`.  `ctMapOk`'s first conjunct is
already in `FEVERY_ALL_FLOOKUP` lookup form, so the union case analysis uses
`lookup_union` directly rather than `fevery_funion`.
-/

namespace Flapjack.TypeSysProps
open Flapjack Flapjack.TypeSoundInvariants Flapjack.TypeSystemHOL Flapjack.Basis.Pure.MlString
open Flapjack.SemanticPrimitivesHOL Flapjack.HolFiniteMapExact

/-- A projected type identifier defined in both maps contradicts the
    disjointness premise over the two projected ranges. -/
private theorem ctMapRanges_disjoint_contradiction
    (ctMap1 ctMap2 : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (hdisj : holDisjoint
      (holFrange (composeFun
        (fun p : List MlString × List SemanticT × TypeIdent => p.2.2) ctMap1))
      (holFrange (composeFun
        (fun p : List MlString × List SemanticT × TypeIdent => p.2.2) ctMap2)))
    {stamp1 : Stamp} {tvs1 : List MlString} {ts1 : List SemanticT} {ti : TypeIdent}
    {stamp2 : Stamp} {tvs2 : List MlString} {ts2 : List SemanticT}
    (hleft : ctMap1.lookup stamp1 = some (tvs1, ts1, ti))
    (hright : ctMap2.lookup stamp2 = some (tvs2, ts2, ti)) : False := by
  have mem1 : ti ∈ holFrange (composeFun
      (fun p : List MlString × List SemanticT × TypeIdent => p.2.2) ctMap1) := by
    rw [inFrangeFlookup]
    exact ⟨stamp1, by simp [holFmapComp_lookup, hleft]⟩
  have mem2 : ti ∈ holFrange (composeFun
      (fun p : List MlString × List SemanticT × TypeIdent => p.2.2) ctMap2) := by
    rw [inFrangeFlookup]
    exact ⟨stamp2, by simp [holFmapComp_lookup, hright]⟩
  have hmem : ti ∈ (holFrange (composeFun
      (fun p : List MlString × List SemanticT × TypeIdent => p.2.2) ctMap1) ∩
      holFrange (composeFun
      (fun p : List MlString × List SemanticT × TypeIdent => p.2.2) ctMap2)) :=
    ⟨mem1, mem2⟩
  rw [hdisj] at hmem
  exact Set.notMem_empty ti hmem

/-- Original `ctMap_ok_merge_imp`: the disjointness of the projected type
    identifiers keeps the shared-identifier clause, and the other three
    clauses follow from the operands' well-formedness by left-biased lookup. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "ctMap_ok_merge_imp"
  (fmap_as_finite_support_relation := [ctMap1, ctMap2])]
theorem ctMapOk_merge_imp
    (ctMap1 : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (ctMap2 : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (h : holDisjoint
          (holFrange (composeFun
            (fun p : List MlString × List SemanticT × TypeIdent => p.2.2) ctMap1))
          (holFrange (composeFun
            (fun p : List MlString × List SemanticT × TypeIdent => p.2.2) ctMap2)) ∧
        ctMapOk ctMap1 ∧ ctMapOk ctMap2) :
    ctMapOk (ctMap1.union ctMap2) := by
  obtain ⟨hdisj, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro stamp tvs ts ti hlook t ht
    cases hl : ctMap1.lookup stamp with
    | some value =>
      rw [HolFiniteMapExact.lookup_union, hl] at hlook
      simp only [Option.some.injEq] at hlook
      exact h1.1 stamp tvs ts ti (by rw [hl, hlook]) t ht
    | none =>
      rw [HolFiniteMapExact.lookup_union, hl] at hlook
      exact h2.1 stamp tvs ts ti hlook t ht
  · intro ex tvs ts ti hlook
    cases hl : ctMap1.lookup (.exnStamp ex) with
    | some value =>
      rw [HolFiniteMapExact.lookup_union, hl] at hlook
      simp only [Option.some.injEq] at hlook
      exact h1.2.1 ex tvs ts ti (by rw [hl, hlook])
    | none =>
      rw [HolFiniteMapExact.lookup_union, hl] at hlook
      exact h2.2.1 ex tvs ts ti hlook
  · intro cn id tvs ts ti hlook
    cases hl : ctMap1.lookup (.typeStamp cn id) with
    | some value =>
      rw [HolFiniteMapExact.lookup_union, hl] at hlook
      simp only [Option.some.injEq] at hlook
      exact h1.2.2.1 cn id tvs ts ti (by rw [hl, hlook])
    | none =>
      rw [HolFiniteMapExact.lookup_union, hl] at hlook
      exact h2.2.2.1 cn id tvs ts ti hlook
  · intro stamp1 tvs1 ts1 ti stamp2 tvs2 ts2 hpair
    obtain ⟨hlook1, hlook2⟩ := hpair
    cases hl1 : ctMap1.lookup stamp1 with
    | some value1 =>
      rw [HolFiniteMapExact.lookup_union, hl1] at hlook1
      simp only [Option.some.injEq] at hlook1
      have hleft1 : ctMap1.lookup stamp1 = some (tvs1, ts1, ti) := by rw [hl1, hlook1]
      cases hl2 : ctMap1.lookup stamp2 with
      | some value2 =>
        rw [HolFiniteMapExact.lookup_union, hl2] at hlook2
        simp only [Option.some.injEq] at hlook2
        exact h1.2.2.2 stamp1 tvs1 ts1 ti stamp2 tvs2 ts2
          ⟨hleft1, by rw [hl2, hlook2]⟩
      | none =>
        rw [HolFiniteMapExact.lookup_union, hl2] at hlook2
        exact (ctMapRanges_disjoint_contradiction ctMap1 ctMap2 hdisj hleft1 hlook2).elim
    | none =>
      rw [HolFiniteMapExact.lookup_union, hl1] at hlook1
      have hright1 : ctMap2.lookup stamp1 = some (tvs1, ts1, ti) := hlook1
      cases hl2 : ctMap1.lookup stamp2 with
      | some value2 =>
        rw [HolFiniteMapExact.lookup_union, hl2] at hlook2
        simp only [Option.some.injEq] at hlook2
        exact (ctMapRanges_disjoint_contradiction ctMap1 ctMap2 hdisj
          (by rw [hl2, hlook2]) hright1).elim
      | none =>
        rw [HolFiniteMapExact.lookup_union, hl2] at hlook2
        exact h2.2.2.2 stamp1 tvs1 ts1 ti stamp2 tvs2 ts2 ⟨hright1, hlook2⟩

end Flapjack.TypeSysProps
