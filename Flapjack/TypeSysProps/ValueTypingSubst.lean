module

public import Flapjack.TypeSysProps.ValueTypingFreevars
public import Flapjack.TypeSysProps.ExpressionSubst
public import Flapjack.TypeSysProps.SubstInc
public import Flapjack.TypeSysProps.DbSubst
public import Flapjack.TypeSysProps.TenvValExp
public import Flapjack.TypeSysProps.Environment
public import Flapjack.TypeSysProps.TypingLists
public import Flapjack.Pancake.Semantics.PanCommonProps.FiniteMapExact

@[expose] public section

/-!
# Value typing under de Bruijn substitution

Counterpart of `cakeml/semantics/proofs/typeSysPropsScript.sml`'s `type_subst`:
substituting well-formed type arguments preserves source value typing.
-/
namespace Flapjack.TypeSysProps
open Flapjack Flapjack.TypeSystemHOL Flapjack.AstHOL Flapjack.Basis.Pure.MlString
  Flapjack.NamespaceHOL Flapjack.TypeSoundInvariants Flapjack.SemanticPrimitivesHOL

private theorem typeSubst_deBruijnSubst_list_map (types : List SemanticT)
    (params : List MlString) (args targs' : List SemanticT) (inc : Nat)
    (hlen : params.length = args.length)
    (hfree : types.all (checkFreevars 0 params) = true) :
    (types.map (typeSubst (typeSubstMap (params.zip args)))).map
        (deBruijnSubst inc targs') =
      types.map (typeSubst (typeSubstMap
        (params.zip (args.map (deBruijnSubst inc targs'))))) := by
  have hmap := typeSubst_deBruijnSubst_list (α := Unit) (β := Unit) () params ()
    args targs' types inc ⟨hlen, hfree⟩
  simpa [alistToFmapEqTypeSubstMap] using hmap

private theorem lookup_map_snd_some {α β γ : Type} [BEq α] [LawfulBEq α]
    (name : α) (bindings : List (α × β)) (f : β → γ) (t : β)
    (h : bindings.lookup name = some t) :
    (bindings.map fun p => (p.1, f p.2)).lookup name = some (f t) := by
  induction bindings with
  | nil => simp at h
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    cases hbeq : (name == k) with
    | true =>
      simp only [List.lookup_cons, hbeq, Option.some.injEq] at h
      simp only [List.map_cons, List.lookup_cons, hbeq, Option.some.injEq]
      rw [h]
    | false =>
      simp only [List.lookup_cons, hbeq] at h
      simp only [List.map_cons, List.lookup_cons, hbeq]
      exact ih h

private theorem forall₂_all {α β : Type} (R : α → β → Prop) (P : β → Bool)
    (hhead : ∀ a b, R a b → P b = true) :
    ∀ (vs : List α) (ts : List β), List.Forall₂ R vs ts → ts.all P = true := by
  intro vs
  induction vs with
  | nil =>
    intro ts h
    cases h with
    | nil => simp
  | cons v vs ih =>
    intro ts h
    cases h with
    | cons head tail =>
      rw [List.all_cons, Bool.and_eq_true]
      exact ⟨hhead v _ head, ih _ tail⟩

private theorem typeVList_free (tvs : Nat) (ctors : CtorTypes) (store : StoreTypes)
    (vs : List Value) (ts : List SemanticT) (h : TypeVList tvs ctors store vs ts) :
    ts.all (checkFreevars tvs []) = true := by
  have hrel := (typeVList_iff tvs ctors store vs ts).mp h
  exact forall₂_all (TypeV tvs ctors store) (fun t => checkFreevars tvs [] t)
    (fun _ _ hv => typeVFreevars tvs ctors store _ _ hv) vs ts hrel

private theorem typeV_subst_lem :
    ∀ (tvs : Nat) (ctors : CtorTypes) (store : StoreTypes) (v : Value)
      (t : SemanticT),
      TypeV tvs ctors store v t →
      ∀ (targs : List SemanticT) (tvs' : Nat),
        tvs = targs.length → ctMapOk ctors →
        targs.all (checkFreevars tvs' []) = true →
        checkFreevars targs.length [] t = true →
        TypeV tvs' ctors store v (deBruijnSubst 0 targs t) := by
  intro tvs ctors store v t typed
  let P := fun (tvs : Nat) (ctors : CtorTypes) (store : StoreTypes) (v : Value)
      (t : SemanticT) (_ : TypeV tvs ctors store v t) =>
      ∀ (targs : List SemanticT) (tvs' : Nat),
        tvs = targs.length → ctMapOk ctors →
        targs.all (checkFreevars tvs' []) = true →
        checkFreevars targs.length [] t = true →
        TypeV tvs' ctors store v (deBruijnSubst 0 targs t)
  let Ps := fun (tvs : Nat) (ctors : CtorTypes) (store : StoreTypes) (vs : List Value)
      (ts : List SemanticT) (_ : TypeVList tvs ctors store vs ts) =>
      ∀ (targs : List SemanticT) (tvs' : Nat),
        tvs = targs.length → ctMapOk ctors →
        targs.all (checkFreevars tvs' []) = true →
        ts.all (checkFreevars targs.length []) = true →
        TypeVList tvs' ctors store vs (ts.map (deBruijnSubst 0 targs))
  let Pe := fun (ctors : CtorTypes) (store : StoreTypes)
      (values : Namespace MlString MlString Value)
      (types : Namespace MlString MlString (Nat × SemanticT))
      (_ : TypeVEnv ctors store values types) => True
  refine TypeV.rec (motive_1 := P) (motive_2 := Ps) (motive_3 := Pe)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typed
  all_goals dsimp only [P, Ps, Pe]
  case refine_1 =>
    intro tvs ctors store n targs tvs' hlen hok htargs hfree
    have hbase : deBruijnSubst 0 targs Tint = Tint := by
      simp [Tint, deBruijnSubst, deBruijnSubstList_eq_map]
    rw [hbase]
    exact .intLit tvs' ctors store n
  case refine_2 =>
    intro tvs ctors store c targs tvs' hlen hok htargs hfree
    have hbase : deBruijnSubst 0 targs Tchar = Tchar := by
      simp [Tchar, deBruijnSubst, deBruijnSubstList_eq_map]
    rw [hbase]
    exact .charLit tvs' ctors store c
  case refine_3 =>
    intro tvs ctors store s targs tvs' hlen hok htargs hfree
    have hbase : deBruijnSubst 0 targs Tstring = Tstring := by
      simp [Tstring, deBruijnSubst, deBruijnSubstList_eq_map]
    rw [hbase]
    exact .stringLit tvs' ctors store s
  case refine_4 =>
    intro tvs ctors store w targs tvs' hlen hok htargs hfree
    have hbase : deBruijnSubst 0 targs Tword8 = Tword8 := by
      simp [Tword8, deBruijnSubst, deBruijnSubstList_eq_map]
    rw [hbase]
    exact .word8Lit tvs' ctors store w
  case refine_5 =>
    intro tvs ctors store w targs tvs' hlen hok htargs hfree
    have hbase : deBruijnSubst 0 targs Tword64 = Tword64 := by
      simp [Tword64, deBruijnSubst, deBruijnSubstList_eq_map]
    rw [hbase]
    exact .word64Lit tvs' ctors store w
  case refine_6 =>
    intro tvs ctors store w targs tvs' hlen hok htargs hfree
    have hbase : deBruijnSubst 0 targs Tdouble = Tdouble := by
      simp [Tdouble, deBruijnSubst, deBruijnSubstList_eq_map]
    rw [hbase]
    exact .float64Lit tvs' ctors store w
  case refine_7 =>
    intro tvs ctors store vs params stamp args types id free arity values lookup ih
      targs tvs' hlen hok htargs hfree
    have htvseq : tvs = targs.length := hlen
    have hctorFree : types.all (checkFreevars 0 params) = true :=
      ctMapOk_lookup ctors stamp params types id stamp ⟨hok, lookup⟩
    have harity' : params.length = (args.map (deBruijnSubst 0 targs)).length := by
      rw [List.length_map]
      exact arity
    have hfree' : (args.map (deBruijnSubst 0 targs)).all
        (checkFreevars tvs' []) = true := by
      rw [List.all_eq_true]
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      have hfa : checkFreevars targs.length [] a = true := by
        have h := (List.all_eq_true.mp free) a ha
        simpa [htvseq] using h
      exact type_subst_lem1 tvs' targs a hfa htargs
    have halls : (types.map (typeSubst (typeSubstMap (params.zip args)))).all
        (checkFreevars targs.length []) = true := by
      have hlistfree := typeVList_free tvs ctors store vs
        (types.map (typeSubst (typeSubstMap (params.zip args)))) values
      simpa [htvseq] using hlistfree
    have hvalues := ih targs tvs' hlen hok htargs halls
    have hlistEq := typeSubst_deBruijnSubst_list_map types params args targs 0
      arity hctorFree
    rw [hlistEq] at hvalues
    have hbuilt := TypeV.constructor tvs' ctors store vs params stamp
      (args.map (deBruijnSubst 0 targs)) types id hfree' harity' hvalues lookup
    simpa [deBruijnSubst, deBruijnSubstList_eq_map] using hbuilt
  case refine_8 =>
    intro tvs ctors store vs types values ih targs tvs' hlen hok htargs hfree
    have halls : types.all (checkFreevars targs.length []) = true := by
      have hlistfree := typeVList_free tvs ctors store vs types values
      simpa [hlen] using hlistfree
    have hvalues := ih targs tvs' hlen hok htargs halls
    have hbuilt := TypeV.tuple tvs' ctors store vs
      (types.map (deBruijnSubst 0 targs)) hvalues
    simpa [Ttup, deBruijnSubst, deBruijnSubstList_eq_map] using hbuilt
  case refine_9 =>
    intro tvs ctors store env tenv localEnv name body t1 t2 hTenvOk localOk closed
      constructors values free bodyType ih targs tvs' hlen hok htargs hfree
    have hTenvOkKeep := hTenvOk
    obtain ⟨hvalOk, hctorOk, habbrevOk⟩ := hTenvOk
    have htvseq : tvs = targs.length := hlen
    have hfreeT1 : checkFreevars targs.length [] t1 = true := by
      simpa [htvseq] using free
    have hfreeT1' : checkFreevars tvs' [] (deBruijnSubst 0 targs t1) = true :=
      type_subst_lem1 tvs' targs t1 hfreeT1 htargs
    have hbodyType : TypeE tenv (.bindName name 0 t1 (bindTvar targs.length localEnv))
        body t2 := by
      simpa [htvseq] using bodyType
    have hokBind : tenvValExpOk (bindTvar targs.length localEnv) :=
      (bindTvar_rewrites.2.2.2.2.2.2.1 targs.length localEnv).mpr localOk
    have hbodyType' := typeESubstLem (α := Unit) tenv localEnv body t2 targs tvs' ()
      name t1 ⟨hbodyType, closed, habbrevOk, hctorOk, hvalOk, hokBind, htargs, hfreeT1⟩
    have hbuilt := TypeV.closure tvs' ctors store env tenv localEnv name body
      (deBruijnSubst 0 targs t1) (deBruijnSubst 0 targs t2)
      hTenvOkKeep localOk closed constructors values hfreeT1' hbodyType'
    simpa [Tfn, deBruijnSubst, deBruijnSubstList_eq_map] using hbuilt
  case refine_10 =>
    intro tvs ctors store env funs name t tenv localEnv bindings hTenvOk localOk closed
      constructors values typed lookup distinct member ih targs tvs' hlen hok htargs hfree
    have hTenvOkKeep := hTenvOk
    obtain ⟨hvalOk, hctorOk, habbrevOk⟩ := hTenvOk
    have htvseq : tvs = targs.length := hlen
    let bindings' := bindings.map fun (x, ty) =>
      (x, deBruijnSubst 0 targs ty)
    let tenvE1 := bindVarList 0 bindings (.empty : TenvValExp)
    have hnumE1 : numTvs tenvE1 = 0 := by
      simp only [tenvE1]
      rw [numTvs_bindVarList]
      rfl
    have hokBindTvar : tenvValExpOk (bindTvar tvs localEnv) :=
      (bindTvar_rewrites.2.2.2.2.2.2.1 tvs localEnv).mpr localOk
    have hokE : tenvValExpOk (bindVarList 0 bindings (bindTvar tvs localEnv)) :=
      tenvValExpOkBvlFuns funs bindings tenv bindings () (bindTvar tvs localEnv)
        ⟨typed, hokBindTvar⟩
    have hargs' : targs = targs.map (deBruijnInc 0 (numTvs tenvE1)) := by
      rw [hnumE1]
      exact (deBruijnInc_zero.2 targs 0).symm
    have heq : bindVarList 0 bindings (bindTvar tvs localEnv) =
        dbMerge tenvE1 (bindTvar targs.length localEnv) := by
      rw [dbMerge_bvl]
      simp [dbMerge, htvseq]
    have hprem : numTvs localEnv = 0 ∧ tenvAbbrevOk tenv.t ∧ tenvCtorOk tenv.c ∧
        tenvValOk tenv.v ∧
        tenvValExpOk (bindVarList 0 bindings (bindTvar tvs localEnv)) ∧
        targs.all (checkFreevars tvs' []) = true ∧
        bindVarList 0 bindings (bindTvar tvs localEnv) =
          dbMerge tenvE1 (bindTvar targs.length localEnv) ∧
        targs = targs.map (deBruijnInc 0 (numTvs tenvE1)) :=
      ⟨closed, habbrevOk, hctorOk, hvalOk, hokE, htargs, heq, hargs'⟩
    have htyped' := (typeESubst localEnv).2.2 tenv
      (bindVarList 0 bindings (bindTvar tvs localEnv)) funs bindings typed
      tenvE1 targs tvs' targs hprem
    have hlocalEq : dbMerge (deBruijnSubstTenvE targs tenvE1)
        (bindTvar tvs' localEnv) = bindVarList 0 bindings' (bindTvar tvs' localEnv) := by
      have hinc : targs.map (deBruijnInc 0 0) = targs := deBruijnInc_zero.2 targs 0
      have hnumEmpty : numTvs (TenvValExp.empty : TenvValExp) = 0 := rfl
      simp only [tenvE1, bindings', deBruijnSubstTenvE_bvl, dbMerge_bvl,
        hnumEmpty, Nat.zero_add]
      rw [hinc]
      simp [deBruijnSubstTenvE, dbMerge]
    have htyped'' : TypeFuns tenv (bindVarList 0 bindings' (bindTvar tvs' localEnv))
        funs bindings' := by
      simpa [bindings', hlocalEq, hnumE1] using htyped'
    have hlookup' : bindings'.lookup name = some (deBruijnSubst 0 targs t) := by
      exact lookup_map_snd_some name bindings (fun ty => deBruijnSubst 0 targs ty) t lookup
    exact TypeV.recclosure tvs' ctors store env funs name (deBruijnSubst 0 targs t)
      tenv localEnv bindings' hTenvOkKeep localOk closed constructors values htyped''
      hlookup' distinct member
  case refine_11 =>
    intro tvs ctors store n t free lookup targs tvs' hlen hok htargs hfree
    have hsub := nil_deBruijnSubst 0 targs t free
    have hbuilt := TypeV.reference tvs' ctors store n t free lookup
    simpa [Tref, deBruijnSubst, deBruijnSubstList_eq_map, hsub] using hbuilt
  case refine_12 =>
    intro tvs ctors store n lookup targs tvs' hlen hok htargs hfree
    have hbuilt := TypeV.byteArray tvs' ctors store n lookup
    simpa [Tword8array, deBruijnSubst, deBruijnSubstList_eq_map] using hbuilt
  case refine_13 =>
    intro tvs ctors store n t free lookup targs tvs' hlen hok htargs hfree
    have hsub := nil_deBruijnSubst 0 targs t free
    have hfree' : checkFreevars 0 [] (deBruijnSubst 0 targs t) = true := by
      rw [hsub]
      exact free
    have lookup' : store.lookup n = some (.varrayT (deBruijnSubst 0 targs t)) := by
      rw [hsub]
      exact lookup
    have hbuilt := TypeV.array tvs' ctors store n (deBruijnSubst 0 targs t) hfree' lookup'
    simpa [Tarray, deBruijnSubst, deBruijnSubstList_eq_map] using hbuilt
  case refine_14 =>
    intro tvs ctors store vs t free values ih targs tvs' hlen hok htargs hfree
    have hsub := nil_deBruijnSubst 0 targs t free
    have hfreeInner : checkFreevars targs.length [] t = true := by
      have h := hfree
      simp [Tvector, checkFreevars, checkFreevarsList] at h
      exact h
    have hvalues : ∀ v ∈ vs, TypeV tvs' ctors store v (deBruijnSubst 0 targs t) := by
      intro v hv
      exact ih v hv targs tvs' hlen hok htargs hfreeInner
    have hfree' : checkFreevars 0 [] (deBruijnSubst 0 targs t) = true := by
      rw [hsub]
      exact free
    have hbuilt := TypeV.vector tvs' ctors store vs (deBruijnSubst 0 targs t)
      hfree' hvalues
    simpa [Tvector, deBruijnSubst, deBruijnSubstList_eq_map, hsub] using hbuilt
  case refine_15 =>
    intro tvs ctors store targs tvs' hlen hok htargs hall
    simpa using TypeVList.nil tvs' ctors store
  case refine_16 =>
    intro tvs ctors store v t vs ts head tail ihHead ihTail targs tvs' hlen hok
      htargs hall
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact TypeVList.cons tvs' ctors store v (deBruijnSubst 0 targs t) vs
      (ts.map (deBruijnSubst 0 targs)) (ihHead targs tvs' hlen hok htargs hall.1)
      (ihTail targs tvs' hlen hok htargs hall.2)
  case refine_17 =>
    simp

/-- Canonical-map codec witness for `type_subst`'s constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_typeSubst_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport =
      ctMap := by
  cases ctMap
  rfl

/-- Canonical-map codec witness for `type_subst`'s store typing. -/
theorem holFmapAsFiniteSupportParamWitness_typeSubst_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport =
      tenvS := by
  cases tenvS
  rfl

/-- Original `type_subst` (`typeSysPropsScript.sml:2261`): de Bruijn substitution
of well-formed type arguments preserves source value typing. The free HOL
variables `targs` and `tvs'` are bound after the explicit quantifiers in
first-occurrence order, and the premise keeps HOL's conjunction as one
hypothesis. Proof length: HOL's proof is 78 lines; this port is 252 lines
including the private helpers counted by proof-length.py (about 3.2x). -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_subst"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem typeSubst (tvs : Nat)
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (v : Value)
    (t : SemanticT) (targs : List SemanticT) (tvs' : Nat) :
    TypeV tvs ctMap tenvS v t →
      (tvs = targs.length ∧ ctMapOk ctMap ∧
        targs.all (checkFreevars tvs' []) = true ∧
        checkFreevars targs.length [] t = true) →
      TypeV tvs' ctMap tenvS v (deBruijnSubst 0 targs t) := by
  intro typed h
  exact typeV_subst_lem tvs ctMap tenvS v t typed targs tvs'
    h.1 h.2.1 h.2.2.1 h.2.2.2

end Flapjack.TypeSysProps
