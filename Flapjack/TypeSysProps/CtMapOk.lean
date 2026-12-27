module

public import Flapjack.TypeSoundInvariants.CtorMap
public import Flapjack.FiniteMap.UnionExact
public import Flapjack.FiniteMap.AlistExact.Union
public import Flapjack.Misc.Disjoint
public import Flapjack.Misc.FiniteMapRange
public import Flapjack.Misc.FmapComp
public import Flapjack.TypeSysProps.CtMap
public import Flapjack.TypeSysProps.Constructor
public import Flapjack.TypeSysProps.Abbrev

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
open Flapjack.SemanticPrimitivesHOL Flapjack.HolFiniteMapExact Flapjack.AstHOL

/-- Canonical-map parameter witness for the `fupdate2_union` map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_fupdate2_union_m {α β : Type}
    (m : HolFiniteMapExact α β) (key : α) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad m)).lookup key = m.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad m)).finiteSupport = m.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad m) = m := by
  cases m
  exact ⟨rfl, rfl, rfl⟩

/-- Original `fupdate2_union` (`typeSysPropsScript.sml:1807`, local): two
successive update-list folds equal a left-biased union of the second fold from
the empty map with the first fold. HOL's `|++` is `updateListEq`, `⊌` is
`union` and `FEMPTY` is `HolFiniteMapExact.empty`. HOL's proof is 2 lines; this
port is 30 lines (about 15.0x) because it cases on the reverse association-list
lookup and the two update-list lookup lemmas. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "fupdate2_union"
  (fmap_as_finite_support_parameters := [m])]
theorem fupdate2_union {α β : Type} [DecidableEq α]
    (m : HolFiniteMapExact α β) (a1 a2 : List (α × β)) :
    (m.updateListEq a1).updateListEq a2 =
      (HolFiniteMapExact.empty.updateListEq a2).union (m.updateListEq a1) := by
  apply HolFiniteMapExact.ext_lookup
  intro key
  simp only [HolFiniteMapExact.lookup_union]
  cases hrev : holALookup a2.reverse key with
  | some value =>
    have hleft : ((m.updateListEq a1).updateListEq a2).lookup key = some value :=
      (HolFiniteMapExact.lookup_updateListEq_some key (m.updateListEq a1) a2 value).2
        (Or.inl hrev)
    have hright :
        (HolFiniteMapExact.empty.updateListEq a2).lookup key = some value :=
      (HolFiniteMapExact.lookup_updateListEq_some key
        (HolFiniteMapExact.empty : HolFiniteMapExact α β) a2 value).2 (Or.inl hrev)
    rw [hleft, hright]
  | none =>
    have hnone : holALookup a2 key = none := (holALookup_reverse_none a2 key).mp hrev
    have hempty :
        (HolFiniteMapExact.empty.updateListEq a2).lookup key = none :=
      (HolFiniteMapExact.lookup_updateListEq_none key
        (HolFiniteMapExact.empty : HolFiniteMapExact α β) a2).2 ⟨rfl, hnone⟩
    cases h1 : (m.updateListEq a1).lookup key with
    | none =>
      have hleft : ((m.updateListEq a1).updateListEq a2).lookup key = none :=
        (HolFiniteMapExact.lookup_updateListEq_none key (m.updateListEq a1) a2).2
          ⟨h1, hnone⟩
      rw [hleft, hempty]
    | some value =>
      have hleft : ((m.updateListEq a1).updateListEq a2).lookup key = some value :=
        (HolFiniteMapExact.lookup_updateListEq_some key (m.updateListEq a1) a2 value).2
          (Or.inr ⟨hnone, h1⟩)
      rw [hleft, hempty]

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

private theorem updateListEq_empty_mem {α β : Type} [DecidableEq α]
    {entries : List (α × β)} {key : α} {value : β}
    (h : ((HolFiniteMapExact.empty : HolFiniteMapExact α β).updateListEq entries).lookup key =
      some value) :
    (key, value) ∈ entries := by
  have h' := (HolFiniteMapExact.lookup_updateListEq_some key
    (HolFiniteMapExact.empty : HolFiniteMapExact α β) entries value).mp h
  rcases h' with hrev | ⟨_, hempty⟩
  · exact List.mem_reverse.mp (holALookup_member entries.reverse key value hrev)
  · simp [HolFiniteMapExact.empty] at hempty

private theorem updateListEq_empty_holALookup {α β : Type} [DecidableEq α]
    {entries : List (α × β)} {key : α} {value : β}
    (h : ((HolFiniteMapExact.empty : HolFiniteMapExact α β).updateListEq entries).lookup key =
      some value) :
    holALookup entries.reverse key = some value := by
  have h' := (HolFiniteMapExact.lookup_updateListEq_some key
    (HolFiniteMapExact.empty : HolFiniteMapExact α β) entries value).mp h
  rcases h' with hrev | ⟨_, hempty⟩
  · exact hrev
  · simp [HolFiniteMapExact.empty] at hempty

private theorem typeDefToCtMap_holALookup_id_mem (tenvT : TenvAbbrev) (next : Nat)
    (tds : TypeDef) (ids : List TypeIdent) (stamp : Stamp)
    (x : List MlString × List SemanticT × TypeIdent) :
    holALookup (typeDefToCtMap tenvT next tds ids) stamp = some x →
      tds.length = ids.length → x.2.2 ∈ ids := by
  intro lookup length
  have member := holALookup_member (typeDefToCtMap tenvT next tds ids) stamp x lookup
  clear lookup
  revert length
  revert member
  revert stamp x
  refine typeDefToCtMap.induct (motive := fun next tds ids =>
    ∀ (stamp : Stamp) (x : List MlString × List SemanticT × TypeIdent),
      (stamp, x) ∈ typeDefToCtMap tenvT next tds ids →
      tds.length = ids.length → x.2.2 ∈ ids) ?_ ?_ ?_ next tds ids
  · intro next stamp x member length
    unfold typeDefToCtMap at member
    cases member
  · intro next tvs fst ctors tds id ids ih stamp x member length
    unfold typeDefToCtMap at member
    have lengths : tds.length = ids.length := by simpa using length
    rcases List.mem_append.mp member with earlier | later
    · exact List.mem_cons_of_mem id (ih stamp x earlier lengths)
    · obtain ⟨entry, _, hpair⟩ := List.mem_map.mp (List.mem_reverse.mp later)
      obtain ⟨cn, ts⟩ := entry
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨_, rfl⟩ := hpair
      simp
  · intro t next ids hnil hcons stamp x member length
    cases t with
    | nil =>
      cases ids with
      | nil => exact (hnil rfl rfl).elim
      | cons id ids => simp at length
    | cons entry rest =>
      obtain ⟨tvs, fst, ctors⟩ := entry
      cases ids with
      | nil => simp at length
      | cons id ids => exact (hcons tvs fst ctors rest id ids rfl rfl).elim

/-- Canonical constant-empty-carrier witness for `ctMap_ok_type_defs`. -/
theorem holFmapAsFiniteSupportEmptyWitness_ctMapOk_typeDefs :
    (HolFiniteMapExact.empty :
        HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)).lookup =
      (fun _ => (none : Option (List MlString × List SemanticT × TypeIdent))) := by
  funext key
  rfl

/-- Original `ctMap_ok_type_defs` (`typeSysPropsScript.sml:1814`): the
constructor map assembled from the type definitions by `type_def_to_ctMap` is
well-formed when the type identifiers are distinct, avoid the primitive type
numbers, match the definitions' length, and the constructor/abbreviation
environments are valid. HOL's `ALL_DISTINCT` is `Nodup`; `DISJOINT (set tids)
(set prim_type_nums)` is the predicate-set disjointness over memberships;
`FEMPTY |++` is the reviewed constant `HolFiniteMapExact.empty` with
`updateListEq`; `REVERSE` is `List.reverse`. The proof follows HOL's
`type_def_to_ctMap_ind` recursion with the merge lemma `ctMapOk_merge_imp`.
Proof length: HOL's proof is 64 lines; this port is 186 lines including the
private helpers counted by proof-length.py (about 2.9x). -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "ctMap_ok_type_defs"
  (fmap_as_finite_support_empty)]
theorem ctMapOk_typeDefs (tenvT : TenvAbbrev) (next : Nat) (tds : TypeDef)
    (tids : List TypeIdent) :
    tids.Nodup ∧ holDisjoint {x | x ∈ tids} {x | x ∈ primTypeNums} ∧
      tds.length = tids.length ∧ checkCtorTenv tenvT tds ∧ tenvAbbrevOk tenvT →
    ctMapOk (HolFiniteMapExact.empty.updateListEq
      (typeDefToCtMap tenvT next tds tids).reverse) := by
  refine typeDefToCtMap.induct (motive := fun next tds tids =>
    tids.Nodup ∧ holDisjoint {x | x ∈ tids} {x | x ∈ primTypeNums} ∧
      tds.length = tids.length ∧ checkCtorTenv tenvT tds ∧ tenvAbbrevOk tenvT →
    ctMapOk (HolFiniteMapExact.empty.updateListEq
      (typeDefToCtMap tenvT next tds tids).reverse)) ?_ ?_ ?_
    next tds tids
  · intro x hprem
    have hempty : ctMapOk
        (HolFiniteMapExact.empty :
          HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) := by
      simp [ctMapOk]
    simpa [typeDefToCtMap, HolFiniteMapExact.updateListEq_nil] using hempty
  · intro next tvs fst ctors tds id ids ih hprem
    obtain ⟨hnodup, hdisj, hlen, hvalid, habbrev⟩ := hprem
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    obtain ⟨hidNotMem, hidsNodup⟩ := List.nodup_cons.mp hnodup
    have hidNotPrim : id ∉ primTypeNums := by
      intro hmem
      exact ((inDisjoint _ _).mp hdisj) ⟨id, by simp, hmem⟩
    have hdisjTail : holDisjoint {x | x ∈ ids} {x | x ∈ primTypeNums} := by
      rw [inDisjoint]
      intro ⟨x, hxids, hxprim⟩
      change x ∈ ids at hxids
      exact ((inDisjoint _ _).mp hdisj) ⟨x, by simp [hxids], hxprim⟩
    simp only [checkCtorTenv] at hvalid
    obtain ⟨_hdup, _htvNodup, hfields, _hnameNot, hvalidTail⟩ := hvalid
    let R := typeDefToCtMap tenvT (next + 1) tds ids
    let entries : List (Stamp × (List MlString × List SemanticT × TypeIdent)) :=
      ctors.map fun ctor =>
        (Stamp.typeStamp ctor.1 next, (tvs, ctor.2.map (typeNameSubst tenvT), id))
    have hdef : typeDefToCtMap tenvT next ((tvs, fst, ctors) :: tds) (id :: ids) =
        R ++ entries.reverse := rfl
    rw [hdef, List.reverse_append, List.reverse_reverse]
    rw [HolFiniteMapExact.updateListEq_append]
    rw [fupdate2_union]
    have hrest : ctMapOk
        (HolFiniteMapExact.empty.updateListEq R.reverse) :=
      ih ⟨hidsNodup, hdisjTail, hlen, hvalidTail, habbrev⟩
    have hcur : ctMapOk (HolFiniteMapExact.empty.updateListEq entries) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro stamp tvs0 ts0 ti0 hlook tv htv
        have hmem := updateListEq_empty_mem hlook
        simp only [entries, List.mem_map] at hmem
        obtain ⟨ctor, hctorMem, hpair⟩ := hmem
        rcases ctor with ⟨cn, args⟩
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨_, htvEq, htsEq, htiEq⟩ := hpair
        subst tvs0
        subst ts0
        subst ti0
        simp only [List.mem_map] at htv
        obtain ⟨source, hsourceMem, rfl⟩ := htv
        exact checkFreevarsTypeNameSubst tvs source 0 tenvT
          ⟨habbrev, (hfields (cn, args) hctorMem source hsourceMem).2,
            (hfields (cn, args) hctorMem source hsourceMem).1⟩
      · intro ex tvs0 ts0 ti0 hlook
        have hmem := updateListEq_empty_mem hlook
        simp only [entries, List.mem_map] at hmem
        obtain ⟨ctor, _, hpair⟩ := hmem
        rcases ctor with ⟨cn, args⟩
        simp only [Prod.mk.injEq] at hpair
        cases hpair.1
      · intro cn id0 tvs0 ts0 ti0 hlook
        have hmem := updateListEq_empty_mem hlook
        simp only [entries, List.mem_map] at hmem
        obtain ⟨ctor, _, hpair⟩ := hmem
        rcases ctor with ⟨cn', args⟩
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨_, _, _, hti⟩ := hpair
        rw [← hti]
        exact hidNotPrim
      · intro stamp1 tvs1 ts1 ti stamp2 tvs2 ts2 hpair
        obtain ⟨hlook1, hlook2⟩ := hpair
        have hmem1 := updateListEq_empty_mem hlook1
        have hmem2 := updateListEq_empty_mem hlook2
        simp only [entries, List.mem_map] at hmem1 hmem2
        obtain ⟨ctor1, _, hp1⟩ := hmem1
        obtain ⟨ctor2, _, hp2⟩ := hmem2
        rcases ctor1 with ⟨cn1, a1⟩
        rcases ctor2 with ⟨cn2, a2⟩
        simp only [Prod.mk.injEq] at hp1 hp2
        rw [← hp1.1, ← hp2.1]
        simp [sameType]
    have hdisjMaps : holDisjoint
        (holFrange (composeFun
          (fun p : List MlString × List SemanticT × TypeIdent => p.2.2)
          (HolFiniteMapExact.empty.updateListEq R.reverse)))
        (holFrange (composeFun
          (fun p : List MlString × List SemanticT × TypeIdent => p.2.2)
          (HolFiniteMapExact.empty.updateListEq entries))) := by
      rw [holDisjoint, Set.eq_empty_iff_forall_notMem]
      intro ti hti
      obtain ⟨hRestMem, hCurMem⟩ := hti
      rw [inFrangeFlookup] at hRestMem hCurMem
      obtain ⟨stampR, hlookR⟩ := hRestMem
      obtain ⟨stampC, hlookC⟩ := hCurMem
      rw [holFmapComp_lookup] at hlookR hlookC
      have htiIds : ti ∈ ids := by
        cases hvalR : (HolFiniteMapExact.empty.updateListEq R.reverse).lookup stampR with
        | none =>
          rw [hvalR] at hlookR
          simp at hlookR
        | some valueR =>
          rw [hvalR] at hlookR
          simp only [Option.map_some, Option.some.injEq] at hlookR
          have hrev := updateListEq_empty_holALookup hvalR
          rw [List.reverse_reverse] at hrev
          have hmem := typeDefToCtMap_holALookup_id_mem tenvT (next + 1) tds ids
            stampR valueR hrev hlen
          rwa [hlookR] at hmem
      have htiId : ti = id := by
        cases hvalC : (HolFiniteMapExact.empty.updateListEq entries).lookup stampC with
        | none =>
          rw [hvalC] at hlookC
          simp at hlookC
        | some valueC =>
          rw [hvalC] at hlookC
          simp only [Option.map_some, Option.some.injEq] at hlookC
          have hmemC := updateListEq_empty_mem hvalC
          simp only [entries, List.mem_map] at hmemC
          obtain ⟨ctor, _, hp⟩ := hmemC
          have hvalEq := congrArg Prod.snd hp
          have hidVal : id = valueC.2.2 := by
            cases ctor with
            | mk cn args =>
              exact congrArg
                (fun p : List MlString × List SemanticT × TypeIdent => p.2.2) hvalEq
          exact (hidVal.trans hlookC).symm
      rw [htiId] at htiIds
      exact hidNotMem htiIds
    exact ctMapOk_merge_imp _ _ ⟨hdisjMaps, hrest, hcur⟩
  · intro t next ids hnil hcons hprem
    cases t with
    | nil =>
      cases ids with
      | nil => exact (hnil rfl rfl).elim
      | cons id ids => simp at hprem
    | cons entry rest =>
      obtain ⟨tvs, fst, ctors⟩ := entry
      cases ids with
      | nil => simp at hprem
      | cons id ids => exact (hcons tvs fst ctors rest id ids rfl rfl).elim

end Flapjack.TypeSysProps
