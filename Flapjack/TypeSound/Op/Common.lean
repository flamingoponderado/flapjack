module

public import Flapjack.SemanticPrimitivesHOL.ApplyNumeric
public import Flapjack.TypeSound.Basic
public import Flapjack.TypeSound.StoreAlloc

@[expose] public section

/-! Shared infrastructure for the source operator type-soundness proof. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants

/-- The common conclusion of the source operator type-soundness case lemmas. -/
abbrev OpResult {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (store : Store Value)
    (ffi : HolFfiState σ) (op : Op) (vs : List Value) (t : SemanticT) : Prop :=
  ∃ (tenvSImpl : HolFiniteMapExact Nat StoreT), ∃ (store' : Store Value),
    ∃ (ffi' : HolFfiState σ), ∃ (r : Result Value Value),
      storeTypeExtension tenvS tenvSImpl ∧ typeS ctMap store' tenvSImpl ∧
      doApp (store, ffi) op vs.reverse = some ((store', ffi'), r) ∧
      match r with
      | .val v => TypeV 0 ctMap tenvSImpl v t
      | .err (.raise v) => TypeV 0 ctMap tenvSImpl v Texn
      | .err (.abort .typeError) => False
      | .err (.abort .timeoutError) => False
      | .err (.abort (.ffiError _)) => True

/-- Reversing both sides of the source value-list relation. -/
theorem forall₂_reverse_target {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys.reverse) : List.Forall₂ R xs.reverse ys := by
  have h' : List.Forall₂ R xs.reverse ys.reverse.reverse :=
    List.forall₂_reverse_iff.mpr h
  simpa using h'

/-- A one-element source list relation. -/
theorem forall₂_singleton {α β : Type} {R : α → β → Prop} {xs : List α} {t : β}
    (h : List.Forall₂ R xs [t]) : ∃ v, xs = [v] ∧ R v t := by
  rcases List.forall₂_cons_right_iff.mp h with ⟨v, rest, hv, hrest, rfl⟩
  have hnil : rest = [] := List.forall₂_nil_right_iff.mp hrest
  subst hnil
  exact ⟨v, rfl, hv⟩

/-- A two-element source list relation. -/
theorem forall₂_pair {α β : Type} {R : α → β → Prop} {xs : List α}
    {t1 t2 : β} (h : List.Forall₂ R xs [t1, t2]) :
    ∃ v1 v2, xs = [v1, v2] ∧ R v1 t1 ∧ R v2 t2 := by
  rcases List.forall₂_cons_right_iff.mp h with ⟨v1, rest, hv1, hrest, rfl⟩
  rcases List.forall₂_cons_right_iff.mp hrest with ⟨v2, rest2, hv2, hrest2, rfl⟩
  have hnil : rest2 = [] := List.forall₂_nil_right_iff.mp hrest2
  subst hnil
  exact ⟨v1, v2, rfl, hv1, hv2⟩

/-- A three-element source list relation. -/
theorem forall₂_triple {α β : Type} {R : α → β → Prop} {xs : List α}
    {t1 t2 t3 : β} (h : List.Forall₂ R xs [t1, t2, t3]) :
    ∃ v1 v2 v3, xs = [v1, v2, v3] ∧ R v1 t1 ∧ R v2 t2 ∧ R v3 t3 := by
  rcases List.forall₂_cons_right_iff.mp h with ⟨v1, rest, hv1, hrest, rfl⟩
  rcases List.forall₂_cons_right_iff.mp hrest with ⟨v2, rest2, hv2, hrest2, rfl⟩
  rcases List.forall₂_cons_right_iff.mp hrest2 with ⟨v3, rest3, hv3, hrest3, rfl⟩
  have hnil : rest3 = [] := List.forall₂_nil_right_iff.mp hrest3
  subst hnil
  exact ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩

/-- A five-element source list relation. -/
theorem forall₂_five {α β : Type} {R : α → β → Prop} {xs : List α}
    {t1 t2 t3 t4 t5 : β} (h : List.Forall₂ R xs [t1, t2, t3, t4, t5]) :
    ∃ v1 v2 v3 v4 v5, xs = [v1, v2, v3, v4, v5] ∧
      R v1 t1 ∧ R v2 t2 ∧ R v3 t3 ∧ R v4 t4 ∧ R v5 t5 := by
  rcases List.forall₂_cons_right_iff.mp h with ⟨v1, rest, hv1, hrest, rfl⟩
  rcases List.forall₂_cons_right_iff.mp hrest with ⟨v2, rest2, hv2, hrest2, rfl⟩
  rcases List.forall₂_cons_right_iff.mp hrest2 with ⟨v3, rest3, hv3, hrest3, rfl⟩
  rcases List.forall₂_cons_right_iff.mp hrest3 with ⟨v4, rest4, hv4, hrest4, rfl⟩
  rcases List.forall₂_cons_right_iff.mp hrest4 with ⟨v5, rest5, hv5, hrest5, rfl⟩
  have hnil : rest5 = [] := List.forall₂_nil_right_iff.mp hrest5
  subst hnil
  exact ⟨v1, v2, v3, v4, v5, rfl, hv1, hv2, hv3, hv4, hv5⟩

/-- Integer literal shape of a value typed at `Tint`. -/
theorem opTypeV_int_shape {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {v : Value}
    (hok : ctMapOk ctMap) (hv : TypeV tvs ctMap tenvS v Tint) :
    ∃ n, v = .litv (.intLit n) := by
  obtain ⟨h, -, -, -⟩ :=
    primCanonicalValues tvs ctMap tenvS v [] Tint Tint [] Tint
  exact h hv hok

/-- Character literal shape of a value typed at `Tchar`. -/
theorem opTypeV_char_shape {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {v : Value}
    (hok : ctMapOk ctMap) (hv : TypeV tvs ctMap tenvS v Tchar) :
    ∃ c, v = .litv (.char c) := by
  obtain ⟨-, hchar, -, -⟩ :=
    primCanonicalValues tvs ctMap tenvS v [] Tint Tint [] Tint
  exact hchar hv hok

/-- String literal shape of a value typed at `Tstring`. -/
theorem opTypeV_string_shape {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {v : Value}
    (hok : ctMapOk ctMap) (hv : TypeV tvs ctMap tenvS v Tstring) :
    ∃ s, v = .litv (.strLit s) := by
  obtain ⟨-, -, hstring, -⟩ :=
    primCanonicalValues tvs ctMap tenvS v [] Tint Tint [] Tint
  exact hstring hv hok

/-- Byte literal shape of a value typed at `Tword8`. -/
theorem opTypeV_word8_shape {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {v : Value}
    (hok : ctMapOk ctMap) (hv : TypeV tvs ctMap tenvS v Tword8) :
    ∃ w, v = .litv (.word8 w) := by
  obtain ⟨-, -, -, hword, -⟩ :=
    primCanonicalValues tvs ctMap tenvS v [] Tint Tint [] Tint
  exact hword hv hok

/-- 64-bit word literal shape of a value typed at `Tword64`. -/
theorem opTypeV_word64_shape {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {v : Value}
    (hok : ctMapOk ctMap) (hv : TypeV tvs ctMap tenvS v Tword64) :
    ∃ w, v = .litv (.word64 w) := by
  obtain ⟨-, -, -, -, hword, -⟩ :=
    primCanonicalValues tvs ctMap tenvS v [] Tint Tint [] Tint
  exact hword hv hok

/-- Floating-point literal shape of a value typed at `Tdouble`. -/
theorem opTypeV_double_shape {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {v : Value}
    (hok : ctMapOk ctMap) (hv : TypeV tvs ctMap tenvS v Tdouble) :
    ∃ w, v = .litv (.float64 w) := by
  obtain ⟨-, -, -, -, -, hdouble, -⟩ :=
    primCanonicalValues tvs ctMap tenvS v [] Tint Tint [] Tint
  exact hdouble hv hok

/-- Tuple shape of a value typed at `Ttup ts`. -/
theorem opTypeV_tuple_shape {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {v : Value} {ts : List SemanticT}
    (hok : ctMapOk ctMap) (hv : TypeV tvs ctMap tenvS v (Ttup ts)) :
    ∃ vs, v = .conv none vs ∧ ts.length = vs.length := by
  obtain ⟨-, -, -, -, -, -, htuple, -⟩ :=
    primCanonicalValues tvs ctMap tenvS v ts Tint Tint [] Tint
  exact htuple hv hok

/-- Boolean shape of a value typed at `Tbool`. -/
theorem opTypeV_bool_shape {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {v : Value}
    (hok : ctMapOk ctMap) (hbools : ctMapHasBools ctMap)
    (hv : TypeV tvs ctMap tenvS v Tbool) :
    ∃ b, v = boolValue b := by
  exact primCanonicalBoolValue tvs ctMap tenvS v ⟨hv, hok, hbools⟩

/-- A value typed at `Tref t` is a true location recorded at `Ref_t t`. -/
theorem opTypeV_ref_lookup {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {v : Value} {t : SemanticT}
    (hok : ctMapOk ctMap) (hv : TypeV tvs ctMap tenvS v (Tref t)) :
    ∃ n, v = .loc true n ∧ tenvS.lookup n = some (.refT t) ∧
      checkFreevars 0 [] t = true := by
  cases hv with
  | constructor _ _ _ vs params stamp args types id free arity values lookup =>
    obtain ⟨_, hok2, hok3, _⟩ := hok
    have hin : TrefNum ∈ primTypeNums := by simp [primTypeNums, TrefNum]
    cases stamp with
    | typeStamp cn n => exact (hok3 cn n params types TrefNum lookup hin).elim
    | exnStamp ex =>
      have h := (hok2 ex params types TrefNum lookup).2
      exact absurd h (by simp [TrefNum, TexnNum])
  | recclosure _ _ _ env funs name _t tenv localEnv bindings tenvOk localOk closed
      constructors values typed lookup distinct member =>
    obtain ⟨a, b, ht, _⟩ :=
      typeFunsTfn tenv (bindVarList 0 bindings (bindTvar tvs localEnv)) funs bindings
        (Tref t) name ⟨typed, lookup⟩
    simp only [Tref] at ht
    injection ht with hargs hid
    exact absurd hid (by simp [TrefNum])
  | reference _ _ _ n _ free lookup =>
    exact ⟨n, rfl, lookup, free⟩

/-- Reference shape of a value typed at `Tref t`, including its stored value. -/
theorem opTypeV_ref_shape {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {store : Store Value}
    {v : Value} {t : SemanticT}
    (hok : ctMapOk ctMap) (hts : typeS ctMap store tenvS)
    (hv : TypeV tvs ctMap tenvS v (Tref t)) :
    ∃ n v2, v = .loc true n ∧ storeLookup n store = some (.refv v2) ∧
      tenvS.lookup n = some (.refT t) ∧ TypeV 0 ctMap tenvS v2 t := by
  obtain ⟨n, hvEq, hlookup, _⟩ := opTypeV_ref_lookup hok hv
  obtain ⟨storeVal, hstore⟩ := (hts n).1.mp ⟨.refT t, hlookup⟩
  have hsv := (hts n).2 (.refT t) storeVal ⟨hlookup, hstore⟩
  cases storeVal with
  | refv v2 =>
    simp [typeSv] at hsv
    exact ⟨n, v2, hvEq, hstore, hlookup, hsv⟩
  | w8array _ => simp [typeSv] at hsv
  | varray _ => simp [typeSv] at hsv
  | thunk _ _ => simp [typeSv] at hsv

/-- Byte-array shape of a value typed at `Tword8array`. -/
theorem opTypeV_aw8_shape {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {store : Store Value}
    {v : Value}
    (hok : ctMapOk ctMap) (hts : typeS ctMap store tenvS)
    (hv : TypeV tvs ctMap tenvS v Tword8array) :
    ∃ n ws, v = .loc true n ∧ storeLookup n store = some (.w8array ws) ∧
      tenvS.lookup n = some .w8arrayT := by
  obtain ⟨-, -, -, -, -, -, -, -, -, haw8, -, -⟩ :=
    primCanonicalValues tvs ctMap tenvS v [] Tint Tint store Tint
  exact haw8 hv hok hts

/-- Array shape of a value typed at `Tarray t`. -/
theorem opTypeV_array_shape {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {store : Store Value}
    {v : Value} {t : SemanticT}
    (hok : ctMapOk ctMap) (hts : typeS ctMap store tenvS)
    (hv : TypeV tvs ctMap tenvS v (Tarray t)) :
    ∃ n vs, v = .loc true n ∧ storeLookup n store = some (.varray vs) ∧
      (∀ x ∈ vs, TypeV 0 ctMap tenvS x t) ∧ tenvS.lookup n = some (.varrayT t) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, harr, -⟩ :=
    primCanonicalValues tvs ctMap tenvS v [] Tint Tint store t
  exact harr hv hok hts

/-- Vector shape of a value typed at `Tvector t`. -/
theorem opTypeV_vector_shape {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {v : Value} {t : SemanticT}
    (hok : ctMapOk ctMap) (hv : TypeV tvs ctMap tenvS v (Tvector t)) :
    ∃ vs, v = .vectorv vs ∧ ∀ x ∈ vs, TypeV tvs ctMap tenvS x t := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvec⟩ :=
    primCanonicalValues tvs ctMap tenvS v [] Tint Tint [] t
  exact hvec hv hok

/-- The character exception is typed at `Texn`. -/
theorem opTypeV_chrExn {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} (hexns : ctMapHasExns ctMap) :
    TypeV tvs ctMap tenvS chrExnV Texn := by
  obtain ⟨hchr, -, -, -⟩ := typeV_exn tvs ctMap tenvS hexns
  exact hchr

/-- The subscript exception is typed at `Texn`. -/
theorem opTypeV_subExn {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} (hexns : ctMapHasExns ctMap) :
    TypeV tvs ctMap tenvS subExnV Texn := by
  obtain ⟨-, hsub, -, -⟩ := typeV_exn tvs ctMap tenvS hexns
  exact hsub

/-- The division exception is typed at `Texn`. -/
theorem opTypeV_divExn {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} (hexns : ctMapHasExns ctMap) :
    TypeV tvs ctMap tenvS divExnV Texn := by
  obtain ⟨-, -, -, hdiv⟩ := typeV_exn tvs ctMap tenvS hexns
  exact hdiv

/-- The source boolean selector agrees with its boolean value. -/
theorem theBoolv_boolValue (b : Bool) : theBoolv (boolValue b) = b := by
  cases b with
  | true => simp [theBoolv]
  | false =>
    have hne : boolValue false ≠ boolValue true := by
      intro h
      injection h with h'
      injection h' with h''
      simp [ofString] at h''
    simp [theBoolv, hne]

@[simp] theorem theLitvInt_litv (a : Int) : theLitvInt (.litv (.intLit a)) = a := rfl
@[simp] theorem theLitvWord8_litv (w : BitVec 8) :
    theLitvWord8 (.litv (.word8 w)) = w := rfl
@[simp] theorem theLitvWord64_litv (w : BitVec 64) :
    theLitvWord64 (.litv (.word64 w)) = w := rfl
@[simp] theorem theLitvFloat64_litv (w : BitVec 64) :
    theLitvFloat64 (.litv (.float64 w)) = w := rfl
@[simp] theorem theLitvChar_litv (c : HolChar) :
    theLitvChar (.litv (.char c)) = c := rfl

/-- A value typed at `typeOf ty` passes the primitive type check for `ty`. -/
theorem opTypeV_checkType_typeOf {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS : HolFiniteMapExact Nat StoreT} {v : Value} {ty : PrimType}
    (hok : ctMapOk ctMap) (hbools : ctMapHasBools ctMap)
    (hv : TypeV tvs ctMap tenvS v (typeOf ty)) :
    checkType ty v = true := by
  cases ty with
  | boolT =>
    obtain ⟨b, rfl⟩ := opTypeV_bool_shape hok hbools hv
    cases b with
    | true => simp [boolValue, checkType, boolTypeNum, ofString]
    | false => simp [boolValue, checkType, boolTypeNum, ofString]
  | intT =>
    obtain ⟨n, rfl⟩ := opTypeV_int_shape hok hv
    simp [checkType]
  | charT =>
    obtain ⟨c, rfl⟩ := opTypeV_char_shape hok hv
    simp [checkType]
  | strT =>
    obtain ⟨s, rfl⟩ := opTypeV_string_shape hok hv
    simp [checkType]
  | wordT w =>
    cases w with
    | w8 =>
      obtain ⟨x, rfl⟩ := opTypeV_word8_shape hok hv
      simp [checkType]
    | w64 =>
      obtain ⟨x, rfl⟩ := opTypeV_word64_shape hok hv
      simp [checkType]
  | float64T =>
    obtain ⟨x, rfl⟩ := opTypeV_double_shape hok hv
    simp [checkType]

/-- Every element of a list updated at a valid index satisfies any predicate
satisfied by the old elements and by the inserted value. -/
theorem forall_mem_set {α : Type} {p : α → Prop}
    (xs : List α) (i : Nat) (a : α)
    (hxs : ∀ x ∈ xs, p x) (ha : p a) :
    ∀ x ∈ xs.set i a, p x := by
  induction xs generalizing i with
  | nil =>
    intro x hx
    simp [List.set] at hx
  | cons y ys ih =>
    intro x hx
    cases i with
    | zero =>
      simp only [List.set] at hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ha
      · exact hxs x (by simp [hmem])
    | succ i =>
      simp only [List.set] at hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hxs x (by simp)
      · exact ih i (fun z hz => hxs z (by simp [hz])) x hmem

/-- Exploded string characters encode as a typed source list of characters. -/
theorem opTypeV_charList_toValue
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT)
    (hlists : ctMapHasLists ctMap) :
    ∀ cs : List HolChar,
      TypeV 0 ctMap tenvS
        (listToValue (cs.map fun c => Value.litv (.char c))) (Tlist Tchar) := by
  intro cs
  have hvar : typeSubst (typeSubstMap ([ofString "'a"].zip [Tchar]))
      (.var (ofString "'a")) = Tchar := by
    simp only [typeSubst.eq_def, lookupTypeSubstMap]
    simp
  have hlist : typeSubst (typeSubstMap ([ofString "'a"].zip [Tchar]))
      (Tlist (.var (ofString "'a"))) = Tlist Tchar := by
    change typeSubst (typeSubstMap ([ofString "'a"].zip [Tchar]))
      (SemanticT.app [.var (ofString "'a")] TlistNum) =
        SemanticT.app [Tchar] TlistNum
    rw [typeSubst.eq_def]
    simp only [typeSubstList]
    rw [hvar]
  have hmap : List.map (typeSubst (typeSubstMap ([ofString "'a"].zip [Tchar])))
      [.var (ofString "'a"), Tlist (.var (ofString "'a"))] = [Tchar, Tlist Tchar] := by
    simp only [List.map_cons, List.map_nil]
    rw [hvar, hlist]
  induction cs with
  | nil =>
    simp only [List.map_nil, listToValue]
    refine TypeV.constructor 0 ctMap tenvS [] [ofString "'a"]
      (.typeStamp (ofString "[]") listTypeNum) [Tchar] [] TlistNum ?_ ?_
      (TypeVList.nil 0 ctMap tenvS) hlists.1
    · simp [checkFreevars, checkFreevarsList, Tchar]
    · rfl
  | cons c cs ih =>
    simp only [List.map_cons, listToValue]
    refine TypeV.constructor 0 ctMap tenvS
      [.litv (.char c), listToValue (cs.map fun c => Value.litv (.char c))]
      [ofString "'a"] (.typeStamp (ofString "::") listTypeNum)
      [Tchar] [.var (ofString "'a"), Tlist (.var (ofString "'a"))] TlistNum ?_ ?_ ?_
      hlists.2.1
    · simp [checkFreevars, checkFreevarsList, Tchar]
    · rfl
    · rw [hmap]
      exact TypeVList.cons 0 ctMap tenvS (.litv (.char c)) Tchar
        [listToValue (cs.map fun c => Value.litv (.char c))] [Tlist Tchar]
        (TypeV.charLit 0 ctMap tenvS c)
        (TypeVList.cons 0 ctMap tenvS
          (listToValue (cs.map fun c => Value.litv (.char c))) (Tlist Tchar) [] []
          ih (TypeVList.nil 0 ctMap tenvS))

end Flapjack.TypeSound
