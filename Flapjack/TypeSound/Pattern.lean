module

public import Flapjack.TypeSound.Basic
public import Flapjack.TypeSysProps.Pattern
public import Flapjack.TypeSysProps.Weakening
public import Flapjack.SemanticPrimitivesHOL.PatternMatch
public import Flapjack.TypeSoundInvariants.ValueTyping

@[expose] public section

set_option linter.unusedSimpArgs false

/-! Pattern matching preserves source pattern typing. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants

private def typeCategory : SemanticT → Nat
  | .app _ id =>
      if id = TintNum ∨ id = TcharNum ∨ id = TstringNum ∨ id = Tword8Num ∨
          id = Tword64Num ∨ id = TdoubleNum then 0
      else if id = TrefNum ∨ id = Tword8arrayNum ∨ id = TarrayNum then 1
      else if id = TtupNum then 2
      else if id = TfnNum then 3
      else if id = TvectorNum then 4
      else 5
  | _ => 6

private def valueShape : Value → Nat
  | .litv _ => 0
  | .loc _ _ => 1
  | .conv none _ => 2
  | .conv (some _) _ => 5
  | .closure _ _ _ => 3
  | .recclosure _ _ _ => 3
  | .vectorv _ => 4
  | .env _ _ => 6

set_option linter.unusedSimpArgs false in
private theorem typeV_valueShape {tvs : Nat} {ctors : CtorTypes} {store : StoreTypes}
    {v : Value} {t : SemanticT} (hok : ctMapOk ctors)
    (h : TypeV tvs ctors store v t) : valueShape v = typeCategory t := by
  cases h with
  | intLit =>
    simp [valueShape, typeCategory, Tint, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]
  | charLit =>
    simp [valueShape, typeCategory, Tchar, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]
  | stringLit =>
    simp [valueShape, typeCategory, Tstring, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]
  | word8Lit =>
    simp [valueShape, typeCategory, Tword8, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]
  | word64Lit =>
    simp [valueShape, typeCategory, Tword64, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]
  | float64Lit =>
    simp [valueShape, typeCategory, Tdouble, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]
  | constructor _ _ _ _ _ stamp _ types id _ _ _ lookup =>
    cases stamp with
    | typeStamp cn n =>
      have hnot : id ∉ primTypeNums := hok.2.2.1 cn n _ types id lookup
      simp only [primTypeNums] at hnot
      simp only [valueShape, typeCategory]
      have h1 : ¬(id = TintNum ∨ id = TcharNum ∨ id = TstringNum ∨ id = Tword8Num ∨
          id = Tword64Num ∨ id = TdoubleNum) := by
        rintro (h' | h' | h' | h' | h' | h')
        · exact hnot (by simp [h', TintNum])
        · exact hnot (by simp [h', TcharNum])
        · exact hnot (by simp [h', TstringNum])
        · exact hnot (by simp [h', Tword8Num])
        · exact hnot (by simp [h', Tword64Num])
        · exact hnot (by simp [h', TdoubleNum])
      have h2 : ¬(id = TrefNum ∨ id = Tword8arrayNum ∨ id = TarrayNum) := by
        rintro (h' | h' | h')
        · exact hnot (by simp [h', TrefNum])
        · exact hnot (by simp [h', Tword8arrayNum])
        · exact hnot (by simp [h', TarrayNum])
      have h3 : id ≠ TtupNum := fun h' => hnot (by simp [h', TtupNum])
      have h4 : id ≠ TfnNum := fun h' => hnot (by simp [h', TfnNum])
      have h5 : id ≠ TvectorNum := fun h' => hnot (by simp [h', TvectorNum])
      simp [h1, h2, h3, h4, h5]
    | exnStamp ex =>
      have hentry := hok.2.1 ex _ types id lookup
      have hid : id = TexnNum := hentry.2
      subst hid
      simp [valueShape, typeCategory, TexnNum, TintNum, TcharNum, TstringNum,
        Tword8Num, Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum,
        TfnNum, TvectorNum]
  | tuple =>
    simp [valueShape, typeCategory, Ttup, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]
  | closure =>
    simp [valueShape, typeCategory, Tfn, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]
  | recclosure _ _ _ env funs name _ tenv localEnv bindings _ _ _ _ _ typed
      lookup _ _ =>
    obtain ⟨t1, t2, hty, _⟩ := typeFunsTfn _ _ funs bindings _ name ⟨typed, lookup⟩
    subst hty
    simp [valueShape, typeCategory, Tfn, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]
  | reference =>
    simp [valueShape, typeCategory, Tref, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]
  | byteArray =>
    simp [valueShape, typeCategory, Tword8array, TintNum, TcharNum, TstringNum,
      Tword8Num, Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum,
      TfnNum, TvectorNum]
  | array =>
    simp [valueShape, typeCategory, Tarray, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]
  | vector =>
    simp [valueShape, typeCategory, Tvector, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]

private theorem valueShape_lit {v : Value} (h : valueShape v = 0) :
    ∃ l : Lit, v = .litv l := by
  cases v with
  | litv l => exact ⟨l, rfl⟩
  | loc flag n => simp [valueShape] at h
  | conv stamp values =>
    cases stamp with
    | none => simp [valueShape] at h
    | some stamp => simp [valueShape] at h
  | closure env name body => simp [valueShape] at h
  | recclosure env funs name => simp [valueShape] at h
  | vectorv values => simp [valueShape] at h
  | env env p => simp [valueShape] at h

private theorem valueShape_loc {v : Value} (h : valueShape v = 1) :
    ∃ flag n, v = .loc flag n := by
  cases v with
  | litv l => simp [valueShape] at h
  | loc flag n => exact ⟨flag, n, rfl⟩
  | conv stamp values =>
    cases stamp with
    | none => simp [valueShape] at h
    | some stamp => simp [valueShape] at h
  | closure env name body => simp [valueShape] at h
  | recclosure env funs name => simp [valueShape] at h
  | vectorv values => simp [valueShape] at h
  | env env p => simp [valueShape] at h

private theorem valueShape_tuple {v : Value} (h : valueShape v = 2) :
    ∃ values, v = .conv none values := by
  cases v with
  | litv l => simp [valueShape] at h
  | loc flag n => simp [valueShape] at h
  | conv stamp values =>
    cases stamp with
    | none => exact ⟨values, rfl⟩
    | some stamp => simp [valueShape] at h
  | closure env name body => simp [valueShape] at h
  | recclosure env funs name => simp [valueShape] at h
  | vectorv values => simp [valueShape] at h
  | env env p => simp [valueShape] at h

private theorem valueShape_ctor {v : Value} (h : valueShape v = 5) :
    ∃ stamp values, v = .conv (some stamp) values := by
  cases v with
  | litv l => simp [valueShape] at h
  | loc flag n => simp [valueShape] at h
  | conv stamp values =>
    cases stamp with
    | none => simp [valueShape] at h
    | some stamp => exact ⟨stamp, values, rfl⟩
  | closure env name body => simp [valueShape] at h
  | recclosure env funs name => simp [valueShape] at h
  | vectorv values => simp [valueShape] at h
  | env env p => simp [valueShape] at h

private theorem typeP_plit_shape {tvs : Nat} {tenv : TypeEnv} {lit : Lit}
    {t : SemanticT} {bindings : List (MlString × SemanticT)}
    (h : TypeP tvs tenv (.plit lit) t bindings) : typeCategory t = 0 := by
  cases h with
  | intLit => simp [typeCategory, Tint, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]
  | charLit => simp [typeCategory, Tchar, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]
  | stringLit => simp [typeCategory, Tstring, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]
  | word8Lit => simp [typeCategory, Tword8, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]
  | word64Lit => simp [typeCategory, Tword64, TintNum, TcharNum, TstringNum, Tword8Num,
      Tword64Num, TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum,
      TvectorNum]

private theorem typeP_tuple_shape {tvs : Nat} {tenv : TypeEnv}
    {ps : List Pat} {t : SemanticT} {bindings : List (MlString × SemanticT)}
    (h : TypeP tvs tenv (.pcon none ps) t bindings) : typeCategory t = 2 := by
  cases h with
  | tuple =>
    simp [typeCategory, Ttup, TintNum, TcharNum, TstringNum, Tword8Num, Tword64Num,
      TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum, TvectorNum]

private theorem typeP_pref_shape {tvs : Nat} {tenv : TypeEnv} {p : Pat}
    {t : SemanticT} {bindings : List (MlString × SemanticT)}
    (h : TypeP tvs tenv (.pref p) t bindings) : typeCategory t = 1 := by
  cases h with
  | reference =>
    simp [typeCategory, Tref, TintNum, TcharNum, TstringNum, Tword8Num, Tword64Num,
      TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum, TvectorNum]

private theorem typeP_id_constraint {tenv : TypeEnv} {ctMap : CtorTypes}
    {cenv : NamespaceHOL.Namespace ModN ConN (Nat × Stamp)}
    {name : Ident MlString MlString} {params : List MlString}
    {types : List SemanticT} {id : TypeIdent}
    (hok : ctMapOk ctMap)
    (hcenv : NamespaceHOL.nsAll2 (typeCtor ctMap) cenv tenv.c)
    (lookup : NamespaceHOL.nsLookup tenv.c name = some (params, types, id)) :
    id = TexnNum ∨ id ∉ primTypeNums := by
  obtain ⟨stamp, _, hctLookup⟩ :=
    (typeEnvConv_thm ctMap cenv tenv.c name params types () id hcenv).1 lookup
  cases stamp with
  | typeStamp cn n => exact Or.inr (hok.2.2.1 cn n params types id hctLookup)
  | exnStamp ex => exact Or.inl (hok.2.1 ex params types id hctLookup).2

private theorem typeP_id_ne_prim {id : TypeIdent}
    (h : id = TexnNum ∨ id ∉ primTypeNums) {p : Nat}
    (hp : p ∈ primTypeNums) (hpne : p ≠ TexnNum) : id ≠ p := by
  rintro rfl
  rcases h with rfl | hnot
  · exact hpne rfl
  · exact hnot hp

private theorem typeP_ctor_shape {tvs : Nat} {tenv : TypeEnv} {ctMap : CtorTypes}
    {cenv : NamespaceHOL.Namespace ModN ConN (Nat × Stamp)}
    {name : Ident MlString MlString} {ps : List Pat} {t : SemanticT}
    {bindings : List (MlString × SemanticT)}
    (hok : ctMapOk ctMap)
    (hcenv : NamespaceHOL.nsAll2 (typeCtor ctMap) cenv tenv.c)
    (h : TypeP tvs tenv (.pcon (some name) ps) t bindings) :
    typeCategory t = 5 := by
  cases h with
  | constructor name ps types params id args bindings free arity typed lookup =>
    have hconstraint := typeP_id_constraint hok hcenv lookup
    simp only [typeCategory]
    rcases hconstraint with hid | hnot
    · subst hid
      simp [TexnNum, TintNum, TcharNum, TstringNum, Tword8Num, Tword64Num,
        TdoubleNum, TrefNum, Tword8arrayNum, TarrayNum, TtupNum, TfnNum, TvectorNum]
    · simp only [primTypeNums] at hnot
      have h1 : ¬(id = TintNum ∨ id = TcharNum ∨ id = TstringNum ∨ id = Tword8Num ∨
          id = Tword64Num ∨ id = TdoubleNum) := by
        rintro (h' | h' | h' | h' | h' | h')
        · exact hnot (by simp [h', TintNum])
        · exact hnot (by simp [h', TcharNum])
        · exact hnot (by simp [h', TstringNum])
        · exact hnot (by simp [h', Tword8Num])
        · exact hnot (by simp [h', Tword64Num])
        · exact hnot (by simp [h', TdoubleNum])
      have h2 : ¬(id = TrefNum ∨ id = Tword8arrayNum ∨ id = TarrayNum) := by
        rintro (h' | h' | h')
        · exact hnot (by simp [h', TrefNum])
        · exact hnot (by simp [h', Tword8arrayNum])
        · exact hnot (by simp [h', TarrayNum])
      have h3 : id ≠ TtupNum := fun h' => hnot (by simp [h', TtupNum])
      have h4 : id ≠ TfnNum := fun h' => hnot (by simp [h', TfnNum])
      have h5 : id ≠ TvectorNum := fun h' => hnot (by simp [h', TvectorNum])
      simp [h1, h2, h3, h4, h5]

private theorem typeP_litSameType {tvs : Nat} {tenv : TypeEnv} {ctMap : CtorTypes}
    {tenvS : StoreTypes} {lit actual : Lit} {t : SemanticT}
    {bindings : List (MlString × SemanticT)} (hok : ctMapOk ctMap)
    (hP : TypeP tvs tenv (.plit lit) t bindings)
    (hV : TypeV tvs ctMap tenvS (.litv actual) t) :
    litSameType lit actual = true := by
  cases hP with
  | intLit n =>
    obtain ⟨m, hm⟩ :=
      (primCanonicalValues tvs ctMap tenvS (.litv actual) [] Tint Tint [] Tint).1 hV hok
    cases hm
    simp [litSameType]
  | charLit c =>
    obtain ⟨m, hm⟩ :=
      (primCanonicalValues tvs ctMap tenvS (.litv actual) [] Tchar Tchar [] Tchar).2.1
        hV hok
    cases hm
    simp [litSameType]
  | stringLit s =>
    obtain ⟨m, hm⟩ :=
      (primCanonicalValues tvs ctMap tenvS (.litv actual) [] Tstring Tstring [] Tstring).2.2.1
        hV hok
    cases hm
    simp [litSameType]
  | word8Lit w =>
    obtain ⟨m, hm⟩ :=
      (primCanonicalValues tvs ctMap tenvS (.litv actual) [] Tword8 Tword8 [] Tword8).2.2.2.1
        hV hok
    cases hm
    simp [litSameType]
  | word64Lit w =>
    obtain ⟨m, hm⟩ :=
      (primCanonicalValues tvs ctMap tenvS (.litv actual) [] Tword64 Tword64 [] Tword64).2.2.2.2.1
        hV hok
    cases hm
    simp [litSameType]

private theorem typeV_loc_ref {tvs : Nat} {ctMap : CtorTypes} {tenvS : StoreTypes}
    {flag : Bool} {n : Nat} {t : SemanticT} (_hok : ctMapOk ctMap)
    (hV : TypeV tvs ctMap tenvS (.loc flag n) (Tref t)) :
    flag = true ∧ tenvS.lookup n = some (.refT t) := by
  cases hV with
  | reference _ _ _ _ _ free lookup => exact ⟨rfl, lookup⟩

/-- Canonical-map witness for `pat_type_sound`'s constructor map parameter. -/
theorem holFmapAsFiniteSupportParamWitness_pat_type_sound_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport = ctMap := by
  cases ctMap
  rfl

/-- Canonical-map witness for `pat_type_sound`'s store-typing parameter. -/
theorem holFmapAsFiniteSupportParamWitness_pat_type_sound_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport = tenvS := by
  cases tenvS
  rfl

/-- Original `pat_type_sound` (`typeSoundScript.sml:1141`): pattern matching
    on a well-typed pattern and value either fails without a type error or
    extends the typed bindings with the pattern's declarations. HOL states two
    conjuncts with six-conjunct premises kept as one hypothesis each; the proof
    follows HOL's `pmatch_ind` with the pattern/value compatibility cases. Proof
    length: HOL's proof is 103 lines; this port is 628 lines (409 own plus 219
    private-helper lines counted by proof-length.py, about 6.1x); the excess is
    the explicit 23-case mutual induction and the shape-classification helpers
    that HOL's `pat_sound_tac` and `type_v_cases` tactic language collapses. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "pat_type_sound"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem pat_type_sound :
    (∀ (cenv : Namespace ModN ConN (Nat × Stamp)) (st : Store Value)
      (p : Pat) (v : Value) (bindings : List (VarN × Value))
      (tenv : TypeEnv)
      (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
      (tbindings : List (VarN × SemanticT)) (t : SemanticT)
      (new_tbindings : List (VarN × SemanticT))
      (tenvS : HolFiniteMapExact Nat StoreT) (tvs : Nat),
      ctMapOk ctMap ∧ nsAll2 (typeCtor ctMap) cenv tenv.c ∧
      TypeV tvs ctMap tenvS v t ∧ TypeP tvs tenv p t new_tbindings ∧
      typeS ctMap st tenvS ∧
      List.Forall₂ (fun (p : VarN × Value) (q : VarN × SemanticT) =>
        p.1 = q.1 ∧ TypeV tvs ctMap tenvS p.2 q.2) bindings tbindings →
      pmatch cenv st p v bindings = .noMatch ∨
        ∃ bindings', pmatch cenv st p v bindings = .match bindings' ∧
          List.Forall₂ (fun (p : VarN × Value) (q : VarN × SemanticT) =>
            p.1 = q.1 ∧ TypeV tvs ctMap tenvS p.2 q.2) bindings'
            (new_tbindings ++ tbindings)) ∧
    (∀ (cenv : Namespace ModN ConN (Nat × Stamp)) (st : Store Value)
      (ps : List Pat) (vs : List Value) (bindings : List (VarN × Value))
      (tenv : TypeEnv)
      (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
      (tbindings : List (VarN × SemanticT))
      (new_tbindings : List (VarN × SemanticT)) (ts : List SemanticT)
      (tenvS : HolFiniteMapExact Nat StoreT) (tvs : Nat),
      ctMapOk ctMap ∧ nsAll2 (typeCtor ctMap) cenv tenv.c ∧
      List.Forall₂ (TypeV tvs ctMap tenvS) vs ts ∧
      TypePs tvs tenv ps ts new_tbindings ∧
      typeS ctMap st tenvS ∧
      List.Forall₂ (fun (p : VarN × Value) (q : VarN × SemanticT) =>
        p.1 = q.1 ∧ TypeV tvs ctMap tenvS p.2 q.2) bindings tbindings →
      pmatchList cenv st ps vs bindings = .noMatch ∨
        ∃ bindings', pmatchList cenv st ps vs bindings = .match bindings' ∧
          List.Forall₂ (fun (p : VarN × Value) (q : VarN × SemanticT) =>
            p.1 = q.1 ∧ TypeV tvs ctMap tenvS p.2 q.2) bindings'
            (new_tbindings ++ tbindings)) := by
  let P : (Namespace ModN ConN (Nat × Stamp)) → Store Value →
      Pat → Value → List (VarN × Value) → Prop := fun cenv st p v bindings =>
    ∀ (tenv : TypeEnv)
      (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
      (tbindings : List (VarN × SemanticT)) (t : SemanticT)
      (new_tbindings : List (VarN × SemanticT))
      (tenvS : HolFiniteMapExact Nat StoreT) (tvs : Nat),
      ctMapOk ctMap ∧ nsAll2 (typeCtor ctMap) cenv tenv.c ∧
      TypeV tvs ctMap tenvS v t ∧ TypeP tvs tenv p t new_tbindings ∧
      typeS ctMap st tenvS ∧
      List.Forall₂ (fun (p : VarN × Value) (q : VarN × SemanticT) =>
        p.1 = q.1 ∧ TypeV tvs ctMap tenvS p.2 q.2) bindings tbindings →
      pmatch cenv st p v bindings = .noMatch ∨
        ∃ bindings', pmatch cenv st p v bindings = .match bindings' ∧
          List.Forall₂ (fun (p : VarN × Value) (q : VarN × SemanticT) =>
            p.1 = q.1 ∧ TypeV tvs ctMap tenvS p.2 q.2) bindings'
            (new_tbindings ++ tbindings)
  let Q : (Namespace ModN ConN (Nat × Stamp)) → Store Value →
      List Pat → List Value → List (VarN × Value) → Prop := fun cenv st ps vs bindings =>
    ∀ (tenv : TypeEnv)
      (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
      (tbindings : List (VarN × SemanticT))
      (new_tbindings : List (VarN × SemanticT)) (ts : List SemanticT)
      (tenvS : HolFiniteMapExact Nat StoreT) (tvs : Nat),
      ctMapOk ctMap ∧ nsAll2 (typeCtor ctMap) cenv tenv.c ∧
      List.Forall₂ (TypeV tvs ctMap tenvS) vs ts ∧
      TypePs tvs tenv ps ts new_tbindings ∧
      typeS ctMap st tenvS ∧
      List.Forall₂ (fun (p : VarN × Value) (q : VarN × SemanticT) =>
        p.1 = q.1 ∧ TypeV tvs ctMap tenvS p.2 q.2) bindings tbindings →
      pmatchList cenv st ps vs bindings = .noMatch ∨
        ∃ bindings', pmatchList cenv st ps vs bindings = .match bindings' ∧
          List.Forall₂ (fun (p : VarN × Value) (q : VarN × SemanticT) =>
            p.1 = q.1 ∧ TypeV tvs ctMap tenvS p.2 q.2) bindings'
            (new_tbindings ++ tbindings)
  have hmain : ∀ (cenv : Namespace ModN ConN (Nat × Stamp)) (st : Store Value),
      (∀ p v bindings, P cenv st p v bindings) ∧
        (∀ ps vs bindings, Q cenv st ps vs bindings) := by
    intro cenv st
    apply pmatch.mutual_induct cenv st (P cenv st) (Q cenv st)
    case case1 =>
      intro value env tenv ctMap tbindings t new_tbindings tenvS tvs hprem
      obtain ⟨hok, hcenv, hV, hP, hTypeS, hrel⟩ := hprem
      cases hP with
      | any t free =>
        refine Or.inr ⟨env, ?_, ?_⟩
        · simp [pmatch]
        · simpa using hrel
    case case2 =>
      intro value env name tenv ctMap tbindings t new_tbindings tenvS tvs hprem
      obtain ⟨hok, hcenv, hV, hP, hTypeS, hrel⟩ := hprem
      cases hP with
      | var _ t free =>
        refine Or.inr ⟨(name, value) :: env, ?_, ?_⟩
        · simp [pmatch]
        · simpa using (List.Forall₂.cons ⟨rfl, hV⟩ hrel :
            List.Forall₂ (fun (p : VarN × Value) (q : VarN × SemanticT) =>
              p.1 = q.1 ∧ TypeV tvs ctMap tenvS p.2 q.2)
              ((name, value) :: env) (((name, t) :: []) ++ tbindings))
    case case3 =>
      intro env actual tenv ctMap tbindings t new_tbindings tenvS tvs hprem
      obtain ⟨hok, hcenv, hV, hP, hTypeS, hrel⟩ := hprem
      cases hP with
      | intLit n =>
        refine Or.inr ⟨env, ?_, ?_⟩
        · simp [pmatch]
        · simpa using hrel
      | charLit c =>
        refine Or.inr ⟨env, ?_, ?_⟩
        · simp [pmatch]
        · simpa using hrel
      | stringLit s =>
        refine Or.inr ⟨env, ?_, ?_⟩
        · simp [pmatch]
        · simpa using hrel
      | word8Lit w =>
        refine Or.inr ⟨env, ?_, ?_⟩
        · simp [pmatch]
        · simpa using hrel
      | word64Lit w =>
        refine Or.inr ⟨env, ?_, ?_⟩
        · simp [pmatch]
        · simpa using hrel
    case case4 =>
      intro env lit actual hne hsame tenv ctMap tbindings t new_tbindings tenvS tvs hprem
      left
      simp [pmatch, hne, hsame]
    case case5 =>
      intro env lit actual hne hnotsame tenv ctMap tbindings t new_tbindings tenvS tvs
        hprem
      obtain ⟨hok, hcenv, hV, hP, hTypeS, hrel⟩ := hprem
      exact (hnotsame (typeP_litSameType hok hP hV)).elim
    case case6 =>
      intro env name patterns actual values hnone tenv ctMap tbindings t new_tbindings
        tenvS tvs hprem
      obtain ⟨hok, hcenv, hV, hP, hTypeS, hrel⟩ := hprem
      cases hP with
      | constructor _ _ types params id args bindings free arity typed lookup =>
        obtain ⟨stamp, hcLookup, _⟩ :=
          (typeEnvConv_thm ctMap cenv tenv.c name params types () id hcenv).1 lookup
        rw [hnone] at hcLookup
        cases hcLookup
    case case7 =>
      intro env name patterns actual values arity expected hlook fits hsameCtor lengthOk ih
        tenv ctMap tbindings t new_tbindings tenvS tvs hprem
      obtain ⟨hok, hcenv, hV, hP, hTypeS, hrel⟩ := hprem
      cases hP with
      | constructor _ _ types params id args _ free arityP typedPs lookupP =>
        cases hV with
        | constructor _ _ _ _ paramsV _ _ typesV _ _ _ valuesV lookupV =>
          obtain ⟨stampP, hcLookup, hctLookup⟩ :=
            (typeEnvConv_thm ctMap cenv tenv.c name params types () id hcenv).1 lookupP
          rw [hlook] at hcLookup
          simp only [Option.some.injEq, Prod.mk.injEq] at hcLookup
          obtain ⟨hArityEq, hExpectedEq⟩ := hcLookup
          have hsameType := hok.2.2.2 stampP params types id actual paramsV typesV
            ⟨hctLookup, lookupV⟩
          have hEqStamp : expected = actual :=
            of_decide_eq_true (by simpa [sameCtor] using hsameCtor)
          have hStampEq : stampP = actual := by
            rw [hExpectedEq] at hEqStamp
            exact hEqStamp
          rw [hStampEq] at hctLookup
          rw [lookupV] at hctLookup
          simp only [Option.some.injEq, Prod.mk.injEq] at hctLookup
          obtain ⟨hParamsEq, hTypesEq, _⟩ := hctLookup
          cases hParamsEq
          cases hTypesEq
          have hlocalRel : List.Forall₂ (TypeV tvs ctMap tenvS) values
              (types.map (typeSubst (typeSubstMap (params.zip args)))) :=
            (typeVList_iff tvs ctMap tenvS values _).mp valuesV
          have hres := ih tenv ctMap tbindings new_tbindings
            (types.map (typeSubst (typeSubstMap (params.zip args)))) tenvS tvs
            ⟨hok, hcenv, hlocalRel, typedPs, hTypeS, hrel⟩
          have hfits : (sameType expected actual && patterns.length == arity) = true := fits
          have hlength : (values.length == arity) = true := lengthOk
          simpa [pmatch, hlook, hfits, hsameCtor, hlength] using hres
    case case8 =>
      intro env name patterns actual values arity expected hlook fits hsameCtor hnotLength
        tenv ctMap tbindings t new_tbindings tenvS tvs hprem
      obtain ⟨hok, hcenv, hV, hP, hTypeS, hrel⟩ := hprem
      cases hP with
      | constructor _ _ types params id args _ free arityP typedPs lookupP =>
        cases hV with
        | constructor _ _ _ _ paramsV _ _ typesV _ _ _ valuesV lookupV =>
          obtain ⟨stampP, hcLookup, hctLookup⟩ :=
            (typeEnvConv_thm ctMap cenv tenv.c name params types () id hcenv).1 lookupP
          rw [hlook] at hcLookup
          simp only [Option.some.injEq, Prod.mk.injEq] at hcLookup
          obtain ⟨hArityEq, hExpectedEq⟩ := hcLookup
          have hEqStamp : expected = actual :=
            of_decide_eq_true (by simpa [sameCtor] using hsameCtor)
          have hStampEq : stampP = actual := by
            rw [hExpectedEq] at hEqStamp
            exact hEqStamp
          rw [hStampEq] at hctLookup
          rw [lookupV] at hctLookup
          simp only [Option.some.injEq, Prod.mk.injEq] at hctLookup
          obtain ⟨hParamsEq, hTypesEq, _⟩ := hctLookup
          cases hParamsEq
          cases hTypesEq
          have hpatLen : patterns.length = types.length := by
            have hl := typePsLength tvs tenv patterns _ new_tbindings typedPs
            simpa using hl
          have hvalLen : values.length = types.length := by
            have hrelV := (typeVList_iff tvs ctMap tenvS values
              (types.map (typeSubst (typeSubstMap (params.zip args))))).mp valuesV
            simpa using List.Forall₂.length_eq hrelV
          have hEqLen : (values.length == arity) = true := by
            rw [beq_iff_eq]
            omega
          exact (hnotLength hEqLen).elim
    case case9 =>
      intro env name patterns actual values arity expected hlook fits hnotSame
        tenv ctMap tbindings t new_tbindings tenvS tvs hprem
      left
      simp [pmatch, hlook, fits, hnotSame]
    case case10 =>
      intro env name patterns actual values arity expected hlook hnotFits
        tenv ctMap tbindings t new_tbindings tenvS tvs hprem
      obtain ⟨hok, hcenv, hV, hP, hTypeS, hrel⟩ := hprem
      cases hP with
      | constructor _ _ types params id args _ free arityP typedPs lookupP =>
        cases hV with
        | constructor _ _ _ _ paramsV _ _ typesV _ _ _ valuesV lookupV =>
          obtain ⟨stampP, hcLookup, hctLookup⟩ :=
            (typeEnvConv_thm ctMap cenv tenv.c name params types () id hcenv).1 lookupP
          rw [hlook] at hcLookup
          simp only [Option.some.injEq, Prod.mk.injEq] at hcLookup
          obtain ⟨hArityEq, hExpectedEq⟩ := hcLookup
          have hsameType := hok.2.2.2 stampP params types id actual paramsV typesV
            ⟨hctLookup, lookupV⟩
          have hpatLen : patterns.length = types.length := by
            have hl := typePsLength tvs tenv patterns _ new_tbindings typedPs
            simpa using hl
          have hfits : (sameType expected actual && patterns.length == arity) = true := by
            rw [hExpectedEq]
            simp only [Bool.and_eq_true, beq_iff_eq]
            refine ⟨hsameType, ?_⟩
            rw [hpatLen, hArityEq]
          exact (hnotFits hfits).elim
    case case11 =>
      intro env patterns values lengthOk ih tenv ctMap tbindings t new_tbindings tenvS tvs
        hprem
      obtain ⟨hok, hcenv, hV, hP, hTypeS, hrel⟩ := hprem
      cases hP with
      | tuple _ types _ typedPs =>
        cases hV with
        | tuple _ _ _ _ typesV valuesV =>
          have hlocalRel : List.Forall₂ (TypeV tvs ctMap tenvS) values types :=
            (typeVList_iff tvs ctMap tenvS values types).mp valuesV
          have hres := ih tenv ctMap tbindings new_tbindings types tenvS tvs
            ⟨hok, hcenv, hlocalRel, typedPs, hTypeS, hrel⟩
          simpa [pmatch, lengthOk] using hres
    case case12 =>
      intro env patterns values hnotLength tenv ctMap tbindings t new_tbindings tenvS tvs
        hprem
      obtain ⟨hok, hcenv, hV, hP, hTypeS, hrel⟩ := hprem
      cases hP with
      | tuple _ types _ typedPs =>
        cases hV with
        | tuple _ _ _ _ typesV valuesV =>
          have hpatLen : patterns.length = types.length := by
            have hl := typePsLength tvs tenv patterns types new_tbindings typedPs
            simpa using hl
          have hvalLen : values.length = types.length :=
            List.Forall₂.length_eq ((typeVList_iff tvs ctMap tenvS values types).mp valuesV)
          have hEq : (patterns.length == values.length) = true := by
            rw [beq_iff_eq, hpatLen, hvalLen]
          exact (hnotLength hEq).elim
    case case13 =>
      intro env pattern a index value hstore ih tenv ctMap tbindings t new_tbindings
        tenvS tvs hprem
      obtain ⟨hok, hcenv, hV, hP, hTypeS, hrel⟩ := hprem
      cases hP with
      | reference _ tInner _ typedP =>
        have hlocInfo := typeV_loc_ref hok hV
        obtain ⟨_, hIdx⟩ := hlocInfo
        have hsv := (hTypeS index).2 (.refT tInner) (.refv value) ⟨hIdx, hstore⟩
        have hinnerV0 : TypeV 0 ctMap tenvS value tInner := by
          simpa [typeSv] using hsv
        have hinnerV : TypeV tvs ctMap tenvS value tInner :=
          typeV_weakening 0 ctMap tenvS value tInner hinnerV0 tvs ctMap tenvS
            ⟨Or.inl rfl, weakCT_refl ctMap, weakS_refl tenvS⟩
        have hres := ih tenv ctMap tbindings tInner new_tbindings tenvS tvs
          ⟨hok, hcenv, hinnerV, typedP, hTypeS, hrel⟩
        simpa [pmatch, hstore] using hres
    case case14 =>
      intro env pattern a index hnoRef tenv ctMap tbindings t new_tbindings tenvS tvs
        hprem
      obtain ⟨hok, hcenv, hV, hP, hTypeS, hrel⟩ := hprem
      cases hP with
      | reference _ tInner _ typedP =>
        have hlocInfo := typeV_loc_ref hok hV
        obtain ⟨_, hIdx⟩ := hlocInfo
        obtain ⟨sv, hstore⟩ := (hTypeS index).1.mp ⟨.refT tInner, hIdx⟩
        cases sv with
        | refv value => exact (hnoRef value hstore).elim
        | w8array ws =>
          have hsv := (hTypeS index).2 (.refT tInner) (.w8array ws) ⟨hIdx, hstore⟩
          simp [typeSv] at hsv
        | varray vs =>
          have hsv := (hTypeS index).2 (.refT tInner) (.varray vs) ⟨hIdx, hstore⟩
          simp [typeSv] at hsv
        | thunk mode value =>
          have hsv := (hTypeS index).2 (.refT tInner) (.thunk mode value) ⟨hIdx, hstore⟩
          simp [typeSv] at hsv
    case case15 =>
      intro value env pattern name ih tenv ctMap tbindings t new_tbindings tenvS tvs
        hprem
      obtain ⟨hok, hcenv, hV, hP, hTypeS, hrel⟩ := hprem
      cases hP with
      | asPattern _ _ _ pbind typedP =>
        have hrel' : List.Forall₂ (fun (p : VarN × Value) (q : VarN × SemanticT) =>
            p.1 = q.1 ∧ TypeV tvs ctMap tenvS p.2 q.2)
            ((name, value) :: env) ((name, t) :: tbindings) :=
          List.Forall₂.cons ⟨rfl, hV⟩ hrel
        have hres := ih tenv ctMap ((name, t) :: tbindings) t pbind tenvS tvs
          ⟨hok, hcenv, hV, typedP, hTypeS, hrel'⟩
        simpa [pmatch, List.append_assoc] using hres
    case case16 =>
      intro value env pattern a ih tenv ctMap tbindings t new_tbindings tenvS tvs hprem
      obtain ⟨hok, hcenv, hV, hP, hTypeS, hrel⟩ := hprem
      cases hP with
      | annotation _ _ _ free names typedP =>
        have hres := ih tenv ctMap tbindings (typeNameSubst tenv.t a) new_tbindings tenvS tvs
          ⟨hok, hcenv, hV, typedP, hTypeS, hrel⟩
        simpa [pmatch] using hres
    case case17 =>
      intro pattern value env hnotAny hnotVar hnotPas hnotTannot hnotLit hnotSome hnotNone
        hnotPref tenv ctMap tbindings t new_tbindings tenvS tvs hprem
      obtain ⟨hok, hcenv, hV, hP, hTypeS, hrel⟩ := hprem
      exfalso
      cases pattern with
      | pany => exact hnotAny rfl
      | pvar name => exact hnotVar name rfl
      | pas p name => exact hnotPas p name rfl
      | ptannot p a => exact hnotTannot p a rfl
      | plit lit =>
        have hshape := typeP_plit_shape hP
        have hvshape := typeV_valueShape hok hV
        rw [hshape] at hvshape
        obtain ⟨actual, hval⟩ := valueShape_lit hvshape
        exact hnotLit lit actual rfl hval
      | pcon name ps =>
        cases name with
        | none =>
          have hshape := typeP_tuple_shape hP
          have hvshape := typeV_valueShape hok hV
          rw [hshape] at hvshape
          obtain ⟨values, hval⟩ := valueShape_tuple hvshape
          exact hnotNone ps values rfl hval
        | some name =>
          have hshape := typeP_ctor_shape hok hcenv hP
          have hvshape := typeV_valueShape hok hV
          rw [hshape] at hvshape
          obtain ⟨stamp, values, hval⟩ := valueShape_ctor hvshape
          exact hnotSome name ps stamp values rfl hval
      | pref p =>
        have hshape := typeP_pref_shape hP
        have hvshape := typeV_valueShape hok hV
        rw [hshape] at hvshape
        obtain ⟨flag, n, hval⟩ := valueShape_loc hvshape
        exact hnotPref p flag n rfl hval
    case case18 =>
      intro env tenv ctMap tbindings new_tbindings ts tenvS tvs hprem
      obtain ⟨hok, hcenv, hVs, hPs, hTypeS, hrel⟩ := hprem
      cases hPs with
      | nil =>
        refine Or.inr ⟨env, ?_, ?_⟩
        · simp [pmatchList]
        · simpa using hrel
    case case19 =>
      intro env pattern patterns value values headNoMatch tailError ihHead ihTail
        tenv ctMap tbindings new_tbindings ts tenvS tvs hprem
      obtain ⟨hok, hcenv, hVs, hPs, hTypeS, hrel⟩ := hprem
      cases hPs with
      | cons p ps t tsTail bindings rest headP tailP =>
        cases hVs with
        | cons headV tailV =>
          have hres := ihTail tenv ctMap tbindings rest tsTail tenvS tvs
            ⟨hok, hcenv, tailV, tailP, hTypeS, hrel⟩
          rcases hres with hno | ⟨b, hmatch, hbrel⟩
          · rw [hno] at tailError
            cases tailError
          · rw [hmatch] at tailError
            cases tailError
    case case20 =>
      intro env pattern patterns value values headNoMatch tailNotError ihHead ihTail
        tenv ctMap tbindings new_tbindings ts tenvS tvs _hprem
      cases htail : pmatchList cenv st patterns values env with
      | typeError => exact (tailNotError htail).elim
      | noMatch =>
        left
        simp [pmatchList, headNoMatch, htail]
      | «match» env' =>
        left
        simp [pmatchList, headNoMatch, htail]
    case case21 =>
      intro env pattern patterns value values headError ihHead tenv ctMap tbindings
        new_tbindings ts tenvS tvs hprem
      obtain ⟨hok, hcenv, hVs, hPs, hTypeS, hrel⟩ := hprem
      cases hPs with
      | cons p ps t tsTail bindings rest headP tailP =>
        cases hVs with
        | cons headV tailV =>
          have hres := ihHead tenv ctMap tbindings t bindings tenvS tvs
            ⟨hok, hcenv, headV, headP, hTypeS, hrel⟩
          rcases hres with hno | ⟨b, hmatch, hbrel⟩
          · rw [hno] at headError
            cases headError
          · rw [hmatch] at headError
            cases headError
    case case22 =>
      intro env pattern patterns value values env' headMatch ihHead ihTail tenv ctMap
        tbindings new_tbindings ts tenvS tvs hprem
      obtain ⟨hok, hcenv, hVs, hPs, hTypeS, hrel⟩ := hprem
      cases hPs with
      | cons p ps t tsTail bindings rest headP tailP =>
        cases hVs with
        | cons headV tailV =>
          have hheadRes := ihHead tenv ctMap tbindings t bindings tenvS tvs
            ⟨hok, hcenv, headV, headP, hTypeS, hrel⟩
          rcases hheadRes with hno | ⟨b, hmatch, hbRel⟩
          · rw [hno] at headMatch
            cases headMatch
          · rw [hmatch] at headMatch
            cases headMatch
            have htailRes := ihTail tenv ctMap (bindings ++ tbindings) rest tsTail tenvS tvs
              ⟨hok, hcenv, tailV, tailP, hTypeS, hbRel⟩
            simpa [pmatchList, hmatch, List.append_assoc] using htailRes
    case case23 =>
      intro patterns values env hnil hcons tenv ctMap tbindings new_tbindings ts tenvS tvs
        hprem
      obtain ⟨hok, hcenv, hVs, hPs, hTypeS, hrel⟩ := hprem
      cases patterns with
      | nil =>
        cases values with
        | nil => exact (hnil rfl rfl).elim
        | cons v vs =>
          cases hPs with
          | nil => cases hVs
      | cons p ps =>
        cases values with
        | nil =>
          cases hPs with
          | cons _ _ _ _ _ _ _ _ => cases hVs
        | cons v vs => exact (hcons p ps v vs rfl rfl).elim
  constructor
  · intro cenv st p v bindings tenv ctMap tbindings t new_tbindings tenvS tvs h
    exact (hmain cenv st).1 p v bindings tenv ctMap tbindings t new_tbindings tenvS tvs h
  · intro cenv st ps vs bindings tenv ctMap tbindings new_tbindings ts tenvS tvs h
    exact (hmain cenv st).2 ps vs bindings tenv ctMap tbindings new_tbindings ts tenvS tvs h

end Flapjack.TypeSound
