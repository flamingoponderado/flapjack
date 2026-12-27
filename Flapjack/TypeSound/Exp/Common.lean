module

public import Flapjack.TypeSound.Basic
public import Flapjack.TypeSound.Op
public import Flapjack.TypeSound.StoreAlloc
public import Flapjack.TypeSound.OpApp
public import Flapjack.TypeSound.BuildConv
public import Flapjack.TypeSound.BuildTdefs
public import Flapjack.TypeSound.Pattern
public import Flapjack.EvaluateHOL.Induction
public import Flapjack.EvaluateProps.Length
public import Flapjack.SemanticPrimitivesProps.RecursiveFunctions
public import Flapjack.NamespaceProps
public import Flapjack.NamespaceProps.AlistAll2
public import Flapjack.TypeSysProps.PatternBvl

@[expose] public section

/-! Shared predicates and store-weakening facts for expression type soundness. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL

/-- The source `evaluate` type-preservation conclusion for an expression list. -/
def ExpSound {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (es : List AstHOL.Exp) : Prop :=
  ∀ (r : Result (List Value) Value) (s' : State σ) (tenv : TypeEnv)
    (tenvE : TenvValExp) (ts : List SemanticT) (tvs : Nat)
    (tenvS : HolFiniteMapExact Nat StoreT),
    evaluate s env es = (s', r) ∧ tenvOk tenv ∧ tenvValExpOk tenvE ∧
      goodCtMap ctMap ∧ numTvs tenvE = 0 ∧
      typeAllEnv ctMap tenvS env { tenv with v := addTenvE tenvE tenv.v } ∧
      typeS ctMap s.refs tenvS ∧
      (tvs ≠ 0 → es.all isValue = true) ∧
      TypeEs tenv (bindTvar tvs tenvE) es ts →
    ∃ tenvSImpl : HolFiniteMapExact Nat StoreT,
      typeS ctMap s'.refs tenvSImpl ∧ storeTypeExtension tenvS tenvSImpl ∧
      s'.nextTypeStamp = s.nextTypeStamp ∧ s'.nextExnStamp = s.nextExnStamp ∧
      match r with
      | .val vs => List.Forall₂ (TypeV tvs ctMap tenvSImpl) vs ts
      | .err (.raise v) => TypeV 0 ctMap tenvSImpl v Texn
      | .err (.abort .typeError) => False
      | .err (.abort .timeoutError) => True
      | .err (.abort (.ffiError _)) => True

/-- The source `evaluate_match` type-preservation conclusion for pattern rows. -/
def MatchSound {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (value : Value)
    (pes : List (Pat × AstHOL.Exp)) (errValue : Value) : Prop :=
  ∀ (r : Result (List Value) Value) (s' : State σ) (tenv : TypeEnv)
    (tenvE : TenvValExp) (t1 t2 : SemanticT) (tvs : Nat)
    (tenvS : HolFiniteMapExact Nat StoreT),
    evaluateMatch s env value pes errValue = (s', r) ∧ tenvOk tenv ∧
      tenvValExpOk tenvE ∧ goodCtMap ctMap ∧ numTvs tenvE = 0 ∧
      typeAllEnv ctMap tenvS env { tenv with v := addTenvE tenvE tenv.v } ∧
      typeS ctMap s.refs tenvS ∧ TypeV tvs ctMap tenvS value t1 ∧
      TypeV 0 ctMap tenvS errValue Texn ∧
      typePes tvs tvs tenv tenvE pes t1 t2 →
    ∃ tenvSImpl : HolFiniteMapExact Nat StoreT,
      typeS ctMap s'.refs tenvSImpl ∧ storeTypeExtension tenvS tenvSImpl ∧
      s'.nextTypeStamp = s.nextTypeStamp ∧ s'.nextExnStamp = s.nextExnStamp ∧
      match r with
      | .val vs => TypeV tvs ctMap tenvSImpl (headValue vs) t2
      | .err (.raise v) => TypeV 0 ctMap tenvSImpl v Texn
      | .err (.abort .typeError) => False
      | .err (.abort .timeoutError) => True
      | .err (.abort (.ffiError _)) => True

/-- Whole-environment typing is monotone in an extension of the store typing. -/
theorem expTypeAllEnv_extension
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS tenvS' : HolFiniteMapExact Nat StoreT} {tenv : TypeEnv}
    {env : SemEnv Value}
    (hext : storeTypeExtension tenvS tenvS')
    (hall : typeAllEnv ctMap tenvS env tenv) :
    typeAllEnv ctMap tenvS' env tenv :=
  typeAllEnv_weakening ctMap tenvS tenv env ctMap tenvS'
    ⟨weakCT_refl ctMap, storeTypeExtension_weakS tenvS tenvS' hext, hall⟩

/-- Value typing is monotone in an extension of the store typing. -/
theorem expTypeV_extension {tvs : Nat}
    {ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)}
    {tenvS tenvS' : HolFiniteMapExact Nat StoreT} {v : Value} {t : SemanticT}
    (hext : storeTypeExtension tenvS tenvS')
    (hv : TypeV tvs ctMap tenvS v t) :
    TypeV tvs ctMap tenvS' v t :=
  typeV_weakening tvs ctMap tenvS v t hv tvs ctMap tenvS'
    ⟨Or.inr rfl, weakCT_refl ctMap, storeTypeExtension_weakS tenvS tenvS' hext⟩

/-- Binding type parameters on a closed local environment counts the new variables. -/
theorem expNumTvs_bindTvar (tvs : Nat) (tenvE : TenvValExp)
    (hzero : numTvs tenvE = 0) : numTvs (bindTvar tvs tenvE) = tvs := by
  cases tvs with
  | zero => simp [bindTvar, hzero]
  | succ n => simp [bindTvar, numTvs, hzero]


/-- The source list value predicate is the Boolean `all isValue` traversal. -/
theorem isValueList_eq_all (es : List AstHOL.Exp) :
    isValueList es = es.all isValue := by
  induction es with
  | nil => simp [isValueList]
  | cons e rest ih => simp [isValueList, ih]

/-- A singleton expression that is not a value forces the type-variable counter to zero. -/
theorem expTvs_zero_of_not_value
    {tvs : Nat} {e : AstHOL.Exp}
    (hval : tvs ≠ 0 → ([e] : List AstHOL.Exp).all isValue = true)
    (hnot : isValue e = false) : tvs = 0 := by
  by_contra hne
  have hall := hval hne
  simp [hnot] at hall

@[simp] theorem headValue_cons (v : Value) (vs : List Value) :
    headValue (v :: vs) = v := rfl

/-- A value singleton preserves the source value-list predicate. -/
theorem expIsValue_cons_of_all {e : AstHOL.Exp} {es : List AstHOL.Exp}
    (h : (e :: es).all isValue = true) :
    isValue e = true ∧ es.all isValue = true := by
  simpa [List.all_cons, Bool.and_eq_true] using h

end Flapjack.TypeSound
