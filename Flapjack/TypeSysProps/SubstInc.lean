module

public import Flapjack.FiniteMap.MapKeys
public import Flapjack.FiniteMap.AlistExact
public import Flapjack.FiniteMap.AlistExact.LookupAgreement
public import Flapjack.TypeSystemHOL.TypeNames
public import Flapjack.TypeSystemHOL.Environments

@[expose] public section

/-!
# Type substitution and de Bruijn increment

Counterparts of `typeSysPropsScript.sml`'s `type_subst_deBruijn_inc_single`
(a `[local]` helper) and its exported consequence
`type_subst_deBruijn_inc_list`: incrementing a substituted type is substituting
the incremented type. The mutual helper `typeSubst_deBruijnInc_aux` proves the
type and list forms together by `typeSubst.mutual_induct`.
-/

namespace Flapjack.TypeSysProps
open Flapjack Flapjack.TypeSystemHOL Flapjack.Basis.Pure.MlString

/-- Flapjack infrastructure: the reviewed `alistToFmap` rendering and the
cluster's `typeSubstMap` fold build the same map; they differ only in the
`DecidableEq` instance argument, and `DecidableEq` instances are subsingleton. -/
theorem alistToFmap_eq_typeSubstMap (entries : List (MlString × SemanticT)) :
    HolFiniteMapExact.alistToFmap entries = typeSubstMap entries := by
  unfold HolFiniteMapExact.alistToFmap typeSubstMap
  congr 1
  exact Subsingleton.elim _ _

/-- Flapjack mutual helper for `type_subst_deBruijn_inc_single` and
`type_subst_deBruijn_inc_list`: incrementing a substituted type is substituting
the incremented type, for a substitution map built from zipped name/value lists. -/
theorem typeSubst_deBruijnInc_aux (s : HolFiniteMapExact MlString SemanticT)
    (ts : List SemanticT) (tvs : List MlString) (inc sk : Nat)
    (hlen : tvs.length = ts.length)
    (hs : s = typeSubstMap (tvs.zip ts)) :
    (∀ t, checkFreevars 0 tvs t = true →
        deBruijnInc sk inc (typeSubst s t) =
          typeSubst (typeSubstMap (tvs.zip (ts.map (deBruijnInc sk inc)))) t)
    ∧ (∀ args, checkFreevarsList 0 tvs args = true →
        deBruijnIncList sk inc (typeSubstList s args) =
          typeSubstList (typeSubstMap (tvs.zip (ts.map (deBruijnInc sk inc)))) args) := by
  apply typeSubst.mutual_induct
  · intro tv _
    have hs1 : s.lookup tv = List.lookup tv (tvs.zip ts) := by
      rw [hs]
      exact lookupTypeSubstMap (tvs.zip ts) tv
    have hs2 : (typeSubstMap (tvs.zip (ts.map (deBruijnInc sk inc)))).lookup tv
        = List.lookup tv (tvs.zip (ts.map (deBruijnInc sk inc))) :=
      lookupTypeSubstMap (tvs.zip (ts.map (deBruijnInc sk inc))) tv
    have hmap : List.lookup tv (tvs.zip (ts.map (deBruijnInc sk inc)))
        = (List.lookup tv (tvs.zip ts)).map (deBruijnInc sk inc) := by
      rw [← holALookup_eq_lookup, ← holALookup_eq_lookup]
      rw [holALookup_zip_map_snd (α := MlString) (β := SemanticT) (γ := Unit) (δ := SemanticT)
        tvs ts () (deBruijnInc sk inc) hlen]
    simp only [typeSubst]
    rw [hs1, hs2, hmap]
    cases h : List.lookup tv (tvs.zip ts) with
    | none => simp [deBruijnInc]
    | some t' => simp
  · intro n hck
    simp only [checkFreevars, decide_eq_true_eq] at hck
    omega
  · intro args id ih hck
    have h2 : checkFreevarsList 0 tvs args = true := by simpa [checkFreevars] using hck
    simp only [typeSubst, deBruijnInc]
    rw [ih h2]
  · intro _
    simp only [typeSubstList, deBruijnIncList]
  · intro t args ih1 ih2 hck
    simp only [checkFreevarsList, Bool.and_eq_true] at hck
    obtain ⟨h1, h2⟩ := hck
    simp only [typeSubstList, deBruijnIncList]
    rw [ih1 h1, ih2 h2]

/-- Original `type_subst_deBruijn_inc_single` (`[local]`): incrementing a
substituted type is substituting the incremented type.  The HOL conjunction
premise is kept as one hypothesis per conjunct, and the substitution map is
built with the reviewed `alist_to_fmap` rendering. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_subst_deBruijn_inc_single"]
theorem typeSubst_deBruijnInc_single (s : HolFiniteMapExact MlString SemanticT)
    (t : SemanticT) (ts : List SemanticT) (tvs : List MlString) (inc sk : Nat)
    (h : tvs.length = ts.length ∧ s = HolFiniteMapExact.alistToFmap (tvs.zip ts) ∧
      checkFreevars 0 tvs t = true) :
    deBruijnInc sk inc (typeSubst s t) =
      typeSubst (HolFiniteMapExact.alistToFmap (tvs.zip (ts.map (deBruijnInc sk inc)))) t := by
  obtain ⟨hlen, hs, hchk⟩ := h
  rw [alistToFmap_eq_typeSubstMap]
  exact (typeSubst_deBruijnInc_aux s ts tvs inc sk hlen
    (by rw [hs, alistToFmap_eq_typeSubstMap])).1 t hchk

/-- Original `type_subst_deBruijn_inc_list`: incrementing each substituted type
in a list is substituting each incremented type. HOL's single conjunction
premise `LENGTH tvs = LENGTH ts ∧ EVERY (check_freevars 0 tvs) ts'` is kept as
one hypothesis. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_subst_deBruijn_inc_list"]
theorem typeSubst_deBruijnInc_list (ts' : List SemanticT) (ts : List SemanticT)
    (tvs : List MlString) (inc sk : Nat)
    (h : tvs.length = ts.length ∧ ts'.all (checkFreevars 0 tvs) = true) :
    (ts'.map (typeSubst (HolFiniteMapExact.alistToFmap (tvs.zip ts)))).map (deBruijnInc sk inc) =
      ts'.map (typeSubst
        (HolFiniteMapExact.alistToFmap (tvs.zip (ts.map (deBruijnInc sk inc))))) := by
  obtain ⟨hlen, hevery⟩ := h
  induction ts' with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hevery ⊢
    obtain ⟨h1, h2⟩ := hevery
    rw [typeSubst_deBruijnInc_single (HolFiniteMapExact.alistToFmap (tvs.zip ts)) t ts tvs
      inc sk ⟨hlen, rfl, h1⟩, ih h2]

/-- Flapjack mutual helper for `type_subst_deBruijn_subst_single` and
`type_subst_deBruijn_subst_list`: de Bruijn substituting a substituted type is
substituting the substituted type, for a substitution map built from zipped
name/value lists. -/
theorem typeSubst_deBruijnSubst_aux (s : HolFiniteMapExact MlString SemanticT)
    (ts : List SemanticT) (tvs : List MlString) (ts' : List SemanticT) (inc : Nat)
    (hlen : tvs.length = ts.length)
    (hs : s = typeSubstMap (tvs.zip ts)) :
    (∀ t, checkFreevars 0 tvs t = true →
        deBruijnSubst inc ts' (typeSubst s t) =
          typeSubst (typeSubstMap (tvs.zip (ts.map (deBruijnSubst inc ts')))) t)
    ∧ (∀ args, checkFreevarsList 0 tvs args = true →
        deBruijnSubstList inc ts' (typeSubstList s args) =
          typeSubstList (typeSubstMap (tvs.zip (ts.map (deBruijnSubst inc ts')))) args) := by
  apply typeSubst.mutual_induct
  · intro tv _
    have hs1 : s.lookup tv = List.lookup tv (tvs.zip ts) := by
      rw [hs]
      exact lookupTypeSubstMap (tvs.zip ts) tv
    have hs2 : (typeSubstMap (tvs.zip (ts.map (deBruijnSubst inc ts')))).lookup tv
        = List.lookup tv (tvs.zip (ts.map (deBruijnSubst inc ts'))) :=
      lookupTypeSubstMap (tvs.zip (ts.map (deBruijnSubst inc ts'))) tv
    have hmap : List.lookup tv (tvs.zip (ts.map (deBruijnSubst inc ts')))
        = (List.lookup tv (tvs.zip ts)).map (deBruijnSubst inc ts') := by
      rw [← holALookup_eq_lookup, ← holALookup_eq_lookup]
      rw [holALookup_zip_map_snd (α := MlString) (β := SemanticT) (γ := Unit) (δ := SemanticT)
        tvs ts () (deBruijnSubst inc ts') hlen]
    simp only [typeSubst]
    rw [hs1, hs2, hmap]
    cases h : List.lookup tv (tvs.zip ts) with
    | none => simp [deBruijnSubst]
    | some t' => simp
  · intro n hck
    simp only [checkFreevars, decide_eq_true_eq] at hck
    omega
  · intro args id ih hck
    have h2 : checkFreevarsList 0 tvs args = true := by simpa [checkFreevars] using hck
    simp only [typeSubst, deBruijnSubst]
    rw [ih h2]
  · intro _
    simp only [typeSubstList, deBruijnSubstList]
  · intro t args ih1 ih2 hck
    simp only [checkFreevarsList, Bool.and_eq_true] at hck
    obtain ⟨h1, h2⟩ := hck
    simp only [typeSubstList, deBruijnSubstList]
    rw [ih1 h1, ih2 h2]

/-- Original `type_subst_deBruijn_subst_single` (`[local]`): de Bruijn
substituting a substituted type is substituting the substituted type.  HOL's
binders are kept in source order, including the vacuous `tvs' : α`; the
conjunction premise is one hypothesis per conjunct. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_subst_deBruijn_subst_single"]
theorem typeSubst_deBruijnSubst_single {α : Type} (s : HolFiniteMapExact MlString SemanticT)
    (t : SemanticT) (tvs : List MlString) (_tvs' : α) (ts : List SemanticT)
    (ts' : List SemanticT) (inc : Nat)
    (h : tvs.length = ts.length ∧ checkFreevars 0 tvs t = true ∧
      s = HolFiniteMapExact.alistToFmap (tvs.zip ts)) :
    deBruijnSubst inc ts' (typeSubst s t) =
      typeSubst (HolFiniteMapExact.alistToFmap (tvs.zip (ts.map (deBruijnSubst inc ts')))) t := by
  obtain ⟨hlen, hchk, hs⟩ := h
  rw [alistToFmap_eq_typeSubstMap]
  exact (typeSubst_deBruijnSubst_aux s ts tvs ts' inc hlen
    (by rw [hs, alistToFmap_eq_typeSubstMap])).1 t hchk

/-- Original `type_subst_deBruijn_subst_list`: de Bruijn substituting each
substituted type in a list is substituting each substituted type. HOL's single
conjunction premise `LENGTH tvs = LENGTH ts ∧ EVERY (check_freevars 0 tvs) ts''`
is kept as one hypothesis; the vacuous HOL binders `t : α` and `tvs' : β` are
retained at their independent types. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_subst_deBruijn_subst_list"]
theorem typeSubst_deBruijnSubst_list {α β : Type} (_t : α) (tvs : List MlString) (_tvs' : β)
    (ts : List SemanticT) (ts' : List SemanticT) (ts'' : List SemanticT) (inc : Nat)
    (h : tvs.length = ts.length ∧ ts''.all (checkFreevars 0 tvs) = true) :
    (ts''.map (typeSubst (HolFiniteMapExact.alistToFmap (tvs.zip ts)))).map
        (deBruijnSubst inc ts') =
      ts''.map (typeSubst
        (HolFiniteMapExact.alistToFmap (tvs.zip (ts.map (deBruijnSubst inc ts'))))) := by
  obtain ⟨hlen, hevery⟩ := h
  induction ts'' with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hevery ⊢
    obtain ⟨h1, h2⟩ := hevery
    rw [typeSubst_deBruijnSubst_single (HolFiniteMapExact.alistToFmap (tvs.zip ts)) t tvs () ts
      ts' inc ⟨hlen, h1, rfl⟩, ih h2]

end Flapjack.TypeSysProps
