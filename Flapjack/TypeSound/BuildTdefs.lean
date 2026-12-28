module

public import Flapjack.TypeSound.Basic
public import Flapjack.TypeSysProps.CtMap
public import Flapjack.TypeSysProps.CtMapOk
public import Flapjack.NamespaceProps.AlistAll2
public import Flapjack.NamespaceProps.Empty
public import Flapjack.FiniteMap.AlistExact.Lookup
public import Mathlib.Data.List.Nodup

@[expose] public section

/-! Constructor-environment construction from type definitions preserves the
source typing relation. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants

private theorem lookup_typeDefToCtMap_cur (tenvT : TenvAbbrev) (next : Nat)
    (tvs : List MlString) (tn : MlString) (ctors : List (ConN × List AstT))
    (rest : TypeDef) (id : TypeIdent) (ids : List TypeIdent)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (hnodup : (ctors.map Prod.fst).Nodup)
    {cn : ConN} {ts : List AstT} (hmem : (cn, ts) ∈ ctors)
    (hlen : rest.length = ids.length) :
    (ctMap.updateListEq
      (typeDefToCtMap tenvT next ((tvs, tn, ctors) :: rest) (id :: ids)).reverse).lookup
        (.typeStamp cn next) =
      some (tvs, ts.map (typeNameSubst tenvT), id) := by
  let entries : List (Stamp × (List MlString × List SemanticT × TypeIdent)) :=
    ctors.map fun ctor =>
      (.typeStamp ctor.1 next, (tvs, ctor.2.map (typeNameSubst tenvT), id))
  let restMap := typeDefToCtMap tenvT (next + 1) rest ids
  let target : List MlString × List SemanticT × TypeIdent :=
    (tvs, ts.map (typeNameSubst tenvT), id)
  have hdef : typeDefToCtMap tenvT next ((tvs, tn, ctors) :: rest) (id :: ids) =
      restMap ++ entries.reverse := rfl
  have hrev : (restMap ++ entries.reverse).reverse = entries ++ restMap.reverse := by
    simp [List.reverse_append]
  rw [hdef, hrev, HolFiniteMapExact.updateListEq_append]
  rw [HolFiniteMapExact.lookup_updateListEq_some]
  have hEntriesKeys : (entries.map Prod.fst).Nodup := by
    have hmap : entries.map Prod.fst =
        (ctors.map Prod.fst).map (fun cn => Stamp.typeStamp cn next) := by
      simp [entries, List.map_map, Function.comp_def]
    rw [hmap]
    exact List.Nodup.map (f := fun cn => Stamp.typeStamp cn next)
      (fun _ _ h => by injection h) hnodup
  have hmemRev : (.typeStamp cn next, target) ∈ entries.reverse := by
    rw [List.mem_reverse]
    refine List.mem_map.mpr ⟨(cn, ts), hmem, ?_⟩
    simp [target]
  have hlookEntries : holALookup entries.reverse (.typeStamp cn next) = some target :=
    holALookup_of_distinct_member entries.reverse (.typeStamp cn next) target
      ⟨by simpa [List.map_reverse] using (List.nodup_reverse.mpr hEntriesKeys), hmemRev⟩
  have hlookCur : (ctMap.updateListEq entries).lookup (.typeStamp cn next) = some target := by
    rw [HolFiniteMapExact.lookup_updateListEq_some]
    exact Or.inl hlookEntries
  have hNoRest : holALookup restMap (.typeStamp cn next) = none := by
    cases h : holALookup restMap (.typeStamp cn next) with
    | none => rfl
    | some value =>
      have hmemRest := holALookup_member restMap (.typeStamp cn next) value h
      obtain ⟨cn', i, hstamp, hge, _⟩ :=
        mem_typeDefToCtMap tenvT (next + 1) rest ids (.typeStamp cn next) value
          hmemRest hlen
      have hi : next = i := by injection hstamp
      omega
  have hNoRestRev : holALookup restMap.reverse (.typeStamp cn next) = none :=
    (holALookup_reverse_none restMap (.typeStamp cn next)).mpr hNoRest
  exact Or.inr ⟨hNoRestRev, hlookCur⟩

private theorem forall₂_buildConstrs_of_lookup (tenvT : TenvAbbrev) (next : Nat)
    (tvs : List MlString) (id : TypeIdent) (ctors : List (ConN × List AstT))
    (finalMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (hlook : ∀ ctor ∈ ctors,
      finalMap.lookup (.typeStamp ctor.1 next) =
        some (tvs, ctor.2.map (typeNameSubst tenvT), id)) :
    List.Forall₂
      (fun p q => p.1 = q.1 ∧
        typeCtor (Name := NamespaceHOL.Ident MlString MlString) finalMap
          (.short p.1) p.2 q.2)
      (buildConstrs next ctors).reverse
      ((ctors.map fun ctor =>
        (ctor.1, (tvs, ctor.2.map (typeNameSubst tenvT), id))).reverse) := by
  rw [List.forall₂_reverse_iff]
  induction ctors with
  | nil => exact .nil
  | cons ctor restCtors ih =>
    obtain ⟨cn, ts⟩ := ctor
    have hheadLook := hlook (cn, ts) (by simp)
    have htailLook : ∀ ctor ∈ restCtors,
        finalMap.lookup (.typeStamp ctor.1 next) =
          some (tvs, ctor.2.map (typeNameSubst tenvT), id) := by
      intro ctor hc
      exact hlook ctor (by simp [hc])
    have htail := ih htailLook
    have hheadType : typeCtor (Name := NamespaceHOL.Ident MlString MlString) finalMap
        (.short cn) (ts.length, Stamp.typeStamp cn next)
        (tvs, ts.map (typeNameSubst tenvT), id) := by
      rw [typeCtor]
      exact ⟨hheadLook, List.length_map ..⟩
    exact List.Forall₂.cons ⟨rfl, hheadType⟩ htail

/-- Canonical-map witness for `build_tdefs_build_tenv`'s constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_buildTdefs_buildTenv_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Original `build_tdefs_build_tenv` (`typeSoundScript.sml:1969`, `[local]`):
    the constructor namespace built from type definitions is two-way related to
    the declarative constructor environment under the updated constructor map.
    HOL's `EVERY` over constructor-distinctness is rendered as a bounded
    universal over `Nodup`; the conjunction premise stays one hypothesis. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "build_tdefs_build_tenv"
  (fmap_as_finite_support_parameters := [ctMap])]
theorem buildTdefs_buildTenv (tenvT : TenvAbbrev) (tds : TypeDef)
    (tids : List TypeIdent) (next : Nat)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (h : (∀ entry ∈ tds, (entry.2.2.map Prod.fst).Nodup) ∧
      tds.length = tids.length) :
    nsAll2
      (typeCtor (ctMap.updateListEq
        (typeDefToCtMap tenvT next tds tids).reverse))
      (buildTdefs next tds) (buildCtorTenv tenvT tds tids) := by
  induction tds generalizing tids next ctMap with
  | nil =>
    cases tids with
    | nil =>
      simpa [buildTdefs, buildCtorTenv, typeDefToCtMap, alistToNs, nsEmpty,
        HolFiniteMapExact.updateListEq_nil] using
        (nsAll2_nsEmpty (r := typeCtor
          (Name := NamespaceHOL.Ident MlString MlString) ctMap))
    | cons id ids => simp at h
  | cons entry rest ih =>
    obtain ⟨tvs, tn, ctors⟩ := entry
    cases tids with
    | nil => simp at h
    | cons id ids =>
      obtain ⟨hdistinct, hlen⟩ := h
      have hheadDistinct : (ctors.map Prod.fst).Nodup :=
        hdistinct (tvs, tn, ctors) (by simp)
      have hrestDistinct : ∀ e ∈ rest, (e.2.2.map Prod.fst).Nodup := by
        intro e he
        exact hdistinct e (by simp [he])
      have hlenRest : rest.length = ids.length := by simpa using hlen
      let entries : List (Stamp × (List MlString × List SemanticT × TypeIdent)) :=
        ctors.map fun ctor =>
          (.typeStamp ctor.1 next, (tvs, ctor.2.map (typeNameSubst tenvT), id))
      let restMap := typeDefToCtMap tenvT (next + 1) rest ids
      have hdef : typeDefToCtMap tenvT next ((tvs, tn, ctors) :: rest) (id :: ids) =
          restMap ++ entries.reverse := rfl
      have hrev : (restMap ++ entries.reverse).reverse = entries ++ restMap.reverse := by
        simp [List.reverse_append]
      simp only [buildTdefs, buildCtorTenv]
      rw [hdef, hrev, HolFiniteMapExact.updateListEq_append]
      let R : NamespaceHOL.Ident MlString MlString →
          (Nat × Stamp) → (List MlString × List SemanticT × TypeIdent) → Prop :=
        typeCtor (Name := NamespaceHOL.Ident MlString MlString)
          ((ctMap.updateListEq entries).updateListEq restMap.reverse)
      refine nsAll2NsAppendStd R
        (buildTdefs (next + 1) rest)
        (alistToNs (List.reverse (buildConstrs next ctors)))
        (buildCtorTenv tenvT rest ids)
        (alistToNs ((ctors.map fun ctor =>
          (ctor.1, (tvs, ctor.2.map (typeNameSubst tenvT), id))).reverse)) ⟨?_, ?_⟩
      · exact ih ids (next + 1) (ctMap.updateListEq entries) ⟨hrestDistinct, hlenRest⟩
      · refine nsAll2_alistToNs R _ _ ?_
        refine forall₂_buildConstrs_of_lookup tenvT next tvs id ctors
          ((ctMap.updateListEq entries).updateListEq restMap.reverse) ?_
        intro ctor hctor
        have hlook := lookup_typeDefToCtMap_cur tenvT next tvs tn ctors rest id ids ctMap
          hheadDistinct hctor hlenRest
        rw [hdef, hrev, HolFiniteMapExact.updateListEq_append] at hlook
        exact hlook

end Flapjack.TypeSound
