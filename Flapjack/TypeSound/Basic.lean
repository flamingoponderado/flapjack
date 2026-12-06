module

public import Flapjack.SemanticPrimitivesHOL.Operations
public import Flapjack.SemanticPrimitivesHOL.Control
public import Flapjack.TypeSystemHOL.Environments
public import Flapjack.AstHOL
public import Flapjack.TypeSoundInvariants.ValueTyping
public import Flapjack.NamespaceProps.AppendStandard
public import Flapjack.Pancake.Semantics.PanCommonProps.FiniteMapExact
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Lattice

@[expose] public section

/-! Basic lemmas of `cakeml/semantics/proofs/typeSoundScript.sml`. -/
namespace Flapjack.TypeSound

open Flapjack Flapjack.SemanticPrimitivesHOL Flapjack.TypeSystemHOL Flapjack.AstHOL
  Flapjack.Basis.Pure.MlString Flapjack.TypeSoundInvariants Flapjack.HolFiniteMapExact

/-- Flapjack infrastructure: `LIST_REL` (Lean `List.Forall₂`) is closed under
    list append. HOL's `EVERY2_APPEND_suff` is not ported separately. -/
private theorem forall₂_append {α β : Type} {R : α → β → Prop} {l1 m1 : List α}
    {l2 m2 : List β} (h1 : List.Forall₂ R l1 l2) (h2 : List.Forall₂ R m1 m2) :
    List.Forall₂ R (l1 ++ m1) (l2 ++ m2) := by
  induction h1 with
  | nil => simpa using h2
  | cons hc _ ih => exact List.Forall₂.cons hc ih

/-- Original `list_rel_flat` (`typeSoundScript.sml:34`): a relation holds
    pointwise between two lists of lists exactly when it holds between their
    flattened lists. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "list_rel_flat"]
theorem listRelFlat {α β : Type} (R : α → β → Prop) :
    ∀ (l1 : List (List α)) (l2 : List (List β)),
      List.Forall₂ (List.Forall₂ R) l1 l2 →
      List.Forall₂ R l1.flatten l2.flatten := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 h
    cases h
    simp
  | cons x xs ih =>
    intro l2 h
    cases h with
    | cons hx hxs =>
      simp only [List.flatten_cons]
      exact forall₂_append hx (ih _ hxs)

/-- Original `disjoint_image` (`typeSoundScript.sml:52`): images under the same
    function being disjoint implies the sources are disjoint. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "disjoint_image"]
theorem disjointImage {α β : Type} (s1 s2 : Set α) (f : α → β) :
    Disjoint (f '' s1) (f '' s2) → Disjoint s1 s2 := by
  intro h
  rw [Set.disjoint_left] at h ⊢
  intro x hx1 hx2
  exact h ⟨x, hx1, rfl⟩ ⟨x, hx2, rfl⟩

/-- Original `v_unchanged` (`typeSoundScript.sml:75`): updating the value
    environment to itself leaves the declarative environment unchanged. HOL's
    unused `!x` binder is kept as `_x`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "v_unchanged"]
theorem v_unchanged {α : Type} (tenv : TypeEnv) (_x : α) :
    { tenv with v := tenv.v } = tenv := rfl

/-- Original `check_dup_ctors_thm` (`typeSoundScript.sml:81`): a type definition
    passes the duplicate-constructor check exactly when its constructor names
    are distinct. HOL's `ALL_DISTINCT` is Bool-valued, so Lean writes
    `decide (…).Nodup`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "check_dup_ctors_thm"]
theorem checkDupCtors_thm (tvs : List MlString) (tn : MlString)
    (condefs : List (MlString × List AstT)) :
    checkDupCtors (tvs, tn, condefs) = decide (condefs.map Prod.fst).Nodup := rfl

/-- Original `do_eq_Boolv` (`typeSoundScript.sml:673`): comparing two boolean
    values yields their equality. HOL's `Eq_val (b = b')` has a Bool-valued
    `=`, rendered as `decide (b = b')`. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "do_eq_Boolv"]
theorem doEq_Boolv (b b' : Bool) :
    doEq (boolValue b) (boolValue b') = .val (decide (b = b')) := by
  cases b with
  | true =>
    cases b' with
    | true => simp [doEq, doEqList, boolValue]
    | false =>
      simp [doEq, boolValue, ofString]
      decide
  | false =>
    cases b' with
    | true =>
      simp [doEq, boolValue, ofString]
      decide
    | false => simp [doEq, doEqList, boolValue]

/-- HOL's `EVERY_REPLICATE` (`typeSoundScript.sml:1309`), left untagged: HOL states
    a Bool equality between `EVERY` over `vs` and `EVERY` over the `ZIP` with
    `REPLICATE (LENGTH vs) t'`. Lean's `TypeV` is an inductive `Prop` with no
    `Decidable` instance, so the Bool-valued form cannot be rendered as
    `decide`; the faithful statement is the propositional equivalence of the two
    `List.Forall`s (see question Q26). -/
theorem everyReplicate (tvs : Nat) (ctMap : CtorTypes) (tenv : StoreTypes)
    (t' : SemanticT) (vs : List Value) :
    List.Forall (fun x => TypeV tvs ctMap tenv x t') vs ↔
      List.Forall (fun p => TypeV tvs ctMap tenv p.1 p.2)
        (List.zip vs (List.replicate vs.length t')) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.length_cons]
    rw [List.replicate_succ, List.zip_cons_cons]
    simp [ih]

/-- HOL's `EVERY_LIST_REL` (`typeSoundScript.sml:1316`), left untagged for the same
    reason as `everyReplicate`: HOL equates the Bool-valued `EVERY` with the
    Bool-valued `LIST_REL`, and the undecidable `TypeV` forces the propositional
    form (`List.Forall` versus `List.Forall₂`, matching the existing
    `TypeVList ↔ List.Forall₂ (TypeV …)`). -/
theorem everyListRel (n : Nat) (ctMap : CtorTypes) (tenvS : StoreTypes)
    (t : SemanticT) (vs : List Value) :
    List.Forall (fun v => TypeV n ctMap tenvS v t) vs ↔
      List.Forall₂ (TypeV n ctMap tenvS) vs (List.replicate vs.length t) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.length_cons]
    rw [List.replicate_succ]
    simp [ih]

/-- Original `same_ctor_and_same_tid` (`typeSoundScript.sml:1112`): two stamps with
    the same constructor and the same type are equal. HOL states the two premises
    as one conjunction; Lean keeps one hypothesis per conjunct. `same_ctor` is
    `stamp1 = stamp2` in HOL, so the `same_type` conjunct is vacuous: it is kept
    as `_h2` and documented rather than dropped. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "same_ctor_and_same_tid"]
theorem sameCtor_and_sameTid (stamp1 stamp2 : Stamp)
    (h1 : sameCtor stamp1 stamp2 = true) (_h2 : sameType stamp1 stamp2 = true) :
    stamp1 = stamp2 := by
  exact of_decide_eq_true h1

/-- Flapjack proof infrastructure for `type_v_list_to_v`: a value that decodes to
    the list `xs` is exactly the re-encoding of `xs`. Not a separate HOL
    declaration. -/
private theorem eq_listToValue_of_valueToList (x : Value) (xs : List Value)
    (h : valueToList x = some xs) : x = listToValue xs := by
  induction xs generalizing x with
  | nil =>
    rw [valueToList.eq_def] at h
    split at h
    · split at h
      · rename_i hst
        rw [hst]
        rfl
      · cases h
    · rename_i stamp head tail
      split at h
      · rename_i hst
        cases hz : valueToList tail with
        | none =>
          simp only [hz] at h
          simp at h
        | some zs =>
          simp only [hz, Option.map_some] at h
          simp at h
      · cases h
    · cases h
  | cons y ys ih =>
    rw [valueToList.eq_def] at h
    split at h
    · split at h
      · rename_i hst
        simp at h
      · cases h
    · rename_i stamp head tail
      split at h
      · rename_i hst
        cases hz : valueToList tail with
        | none =>
          simp only [hz] at h
          simp at h
        | some zs =>
          simp only [hz, Option.map_some, Option.some.injEq, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [hst, ih tail hz]
          rfl
      · cases h
    · cases h

/-- Canonical-map witness for the `type_v_list_to_v` constructor-map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeV_listToValue_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `type_v_list_to_v` store-typing parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeV_listToValue_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `type_v_list_to_v` (`typeSoundScript.sml:634`): a value typed at `t`
    that decodes to the list `xs` makes the re-encoded list typed at `t`. HOL
    states the two premises as one conjunction; Lean keeps one hypothesis per
    conjunct. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "type_v_list_to_v"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem typeV_listToValue (n : Nat)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT)
    (x : Value) (xs : List Value) (t : SemanticT)
    (h1 : TypeV n ctMap tenvS x t) (h2 : valueToList x = some xs) :
    TypeV n ctMap tenvS (listToValue xs) t := by
  rw [← eq_listToValue_of_valueToList x xs h2]
  exact h1

/-! Flapjack proof infrastructure for `type_v_list_to_v_APPEND`: substituting the
    single type variable `'a` by `t` in the list-constructor argument types. These
    are not separate HOL declarations. -/

private theorem typeSubst_var_singleton (name : MlString) (t : SemanticT) :
    typeSubst (typeSubstMap [(name, t)]) (.var name) = t := by
  simp only [typeSubst.eq_def, List.lookup, lookupTypeSubstMap]
  simp

private theorem typeSubstList_one (s : HolFiniteMapExact MlString SemanticT) (u : SemanticT) :
    typeSubstList s [u] = [typeSubst s u] := by
  rw [typeSubstList.eq_def]
  simp only []
  rw [typeSubstList.eq_def]

private theorem typeSubst_app_one (s : HolFiniteMapExact MlString SemanticT) (u : SemanticT)
    (id : TypeIdent) : typeSubst s (.app [u] id) = .app [typeSubst s u] id := by
  rw [typeSubst.eq_def]
  simp only []
  rw [typeSubstList_one]

private theorem typeSubstMap_singleton_list (name : MlString) (t : SemanticT) :
    typeSubst (typeSubstMap [(name, t)]) (Tlist (.var name)) = Tlist t := by
  show typeSubst (typeSubstMap [(name, t)]) (.app [.var name] TlistNum) = .app [t] TlistNum
  rw [typeSubst_app_one, typeSubst_var_singleton]

/-- Canonical-map witness for the `type_v_list_to_v_APPEND` constructor-map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeV_listToValue_append_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for the `type_v_list_to_v_APPEND` store-typing parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeV_listToValue_append_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `type_v_list_to_v_APPEND` (`typeSoundScript.sml:641`): appending two
    lists whose encodings are both typed at the same element type yields an
    encoding typed at that element type. HOL states the three premises as one
    conjunction; Lean keeps one hypothesis per conjunct. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "type_v_list_to_v_APPEND"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem typeV_listToValue_append
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) :
    ∀ (xs ys : List Value) (t : SemanticT),
      ctMapHasLists ctMap →
      TypeV 0 ctMap tenvS (listToValue xs) (Tlist t) →
      TypeV 0 ctMap tenvS (listToValue ys) (Tlist t) →
      TypeV 0 ctMap tenvS (listToValue (xs ++ ys)) (Tlist t) := by
  intro xs
  induction xs with
  | nil =>
    intro ys t hcl hx hy
    simpa [listToValue] using hy
  | cons x xs ih =>
    intro ys t hcl hx hy
    obtain ⟨hcl1, hcl2, hcl3⟩ := hcl
    simp only [listToValue, List.cons_append] at hx ⊢
    cases hx with
    | constructor _ _ _ _ params _ _ types _ free arity values lookup =>
      rw [hcl2] at lookup
      simp only [Option.some.injEq, Prod.mk.injEq] at lookup
      obtain ⟨hp, ht, _⟩ := lookup
      rw [← hp, ← ht] at values
      rw [← hp] at arity
      have hmap : List.map (typeSubst (typeSubstMap ([ofString "'a"].zip [t])))
          [.var (ofString "'a"), Tlist (.var (ofString "'a"))] = [t, Tlist t] := by
        simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil]
        rw [typeSubst_var_singleton, typeSubstMap_singleton_list]
      rw [hmap] at values
      cases values
      rename_i hxt htail
      cases htail
      rename_i hxs' _hnil
      have hxs'' := ih ys t ⟨hcl1, hcl2, hcl3⟩ hxs' hy
      have hvals : TypeVList 0 ctMap tenvS [x, listToValue (xs ++ ys)]
          (List.map (typeSubst (typeSubstMap ([ofString "'a"].zip [t])))
            [.var (ofString "'a"), Tlist (.var (ofString "'a"))]) := by
        rw [hmap]
        exact TypeVList.cons 0 ctMap tenvS x t [listToValue (xs ++ ys)] [Tlist t]
          hxt (TypeVList.cons 0 ctMap tenvS (listToValue (xs ++ ys)) (Tlist t) [] []
            hxs'' (TypeVList.nil 0 ctMap tenvS))
      exact TypeV.constructor 0 ctMap tenvS [x, listToValue (xs ++ ys)] [ofString "'a"]
        (.typeStamp (ofString "::") listTypeNum) [t]
        [.var (ofString "'a"), Tlist (.var (ofString "'a"))] TlistNum
        free arity hvals hcl2

/-- Canonical-map witness for the `type_all_env_extend` constructor-map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeAllEnv_extend_ctors
    (ctors : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctors) ctors.finiteSupport = ctors := by
  cases ctors
  rfl

/-- Canonical-map witness for the `type_all_env_extend` store-typing parameter. -/
theorem holFmapAsFiniteSupportParamWitness_typeAllEnv_extend_store
    (store : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup store) store.finiteSupport = store := by
  cases store
  rfl

/-- Original `type_all_env_extend` (`typeSoundScript.sml:2059`): extending both
    the semantic and the declarative environment preserves the constructor and
    value namespace agreement. HOL states the two premises as one conjunction;
    Lean keeps one hypothesis per conjunct. `nsAll2NsAppendStd` is the copy of
    `nsAll2_nsAppend` carrying the standard `DecidableEq` instances that
    `typeAllEnv` was elaborated with. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "type_all_env_extend"
  (fmap_as_finite_support_parameters := [ctors, store])]
theorem typeAllEnv_extend
    (ctors : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (store : HolFiniteMapExact Nat StoreT)
    (env1 : SemEnv Value) (tenv1 : TypeEnv) (env2 : SemEnv Value) (tenv2 : TypeEnv)
    (h1 : typeAllEnv ctors store env1 tenv1) (h2 : typeAllEnv ctors store env2 tenv2) :
    typeAllEnv ctors store (extendDecEnv env1 env2) (extendDecTenv tenv1 tenv2) := by
  obtain ⟨hc1, hv1⟩ := h1
  obtain ⟨hc2, hv2⟩ := h2
  refine ⟨?_, ?_⟩
  · exact NamespaceHOL.nsAll2NsAppendStd (typeCtor ctors)
      env1.c env2.c tenv1.c tenv2.c ⟨hc1, hc2⟩
  · exact NamespaceHOL.nsAll2NsAppendStd
      (fun x v entry => TypeV entry.1 ctors store v entry.2)
      env1.v env2.v tenv1.v tenv2.v ⟨hv1, hv2⟩

end Flapjack.TypeSound
