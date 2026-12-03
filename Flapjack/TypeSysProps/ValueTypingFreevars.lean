module

public import Flapjack.TypeSoundInvariants.ValueTyping
public import Flapjack.TypeSysProps.Expression
public import Flapjack.TypeSysProps.TypingLists
public import Flapjack.TypeSysProps.Abbrev

@[expose] public section

/-! Free-variable bounds for the source value-typing judgment. -/
namespace Flapjack.TypeSysProps
open Flapjack Flapjack.TypeSystemHOL Flapjack.TypeSoundInvariants Flapjack.NamespaceHOL
  Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL Flapjack.Basis.Pure.MlString

/-- A positive type-variable binder leaves the bound unchanged when the local
environment is closed. -/
private theorem numTvsBindTvarClosed (tvs : Nat) (env : TenvValExp) (closed : numTvs env = 0) :
    numTvs (bindTvar tvs env) = tvs := by
  simp only [bindTvar]
  split
  · rename_i h
    rw [h, closed]
  · simp only [numTvs, closed, Nat.add_zero]

/-- Source value typing only mentions free type variables within the bound. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_v_freevars"]
theorem typeVFreevars :
    ∀ (tvs : Nat) (ctors : CtorTypes) (store : StoreTypes) (v : Value) (t : SemanticT),
      TypeV tvs ctors store v t → checkFreevars tvs [] t = true := by
  intro tvs ctors store v t typed
  let P := fun (tvs : Nat) (ctors : CtorTypes) (store : StoreTypes) (v : Value)
      (t : SemanticT) (_ : TypeV tvs ctors store v t) => checkFreevars tvs [] t = true
  let Ps := fun (tvs : Nat) (ctors : CtorTypes) (store : StoreTypes) (vs : List Value)
      (ts : List SemanticT) (_ : TypeVList tvs ctors store vs ts) =>
      checkFreevarsList tvs [] ts = true
  let Pe := fun (ctors : CtorTypes) (store : StoreTypes)
      (values : Namespace MlString MlString Value)
      (types : Namespace MlString MlString (Nat × SemanticT))
      (_ : TypeVEnv ctors store values types) => True
  refine TypeV.rec (motive_1 := P) (motive_2 := Ps) (motive_3 := Pe)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typed
  all_goals dsimp only [P, Ps, Pe] at *
  case refine_1 =>
    intro tvs ctors store n
    simp [checkFreevars, checkFreevarsList, Tint]
  case refine_2 =>
    intro tvs ctors store c
    simp [checkFreevars, checkFreevarsList, Tchar]
  case refine_3 =>
    intro tvs ctors store s
    simp [checkFreevars, checkFreevarsList, Tstring]
  case refine_4 =>
    intro tvs ctors store w
    simp [checkFreevars, checkFreevarsList, Tword8]
  case refine_5 =>
    intro tvs ctors store w
    simp [checkFreevars, checkFreevarsList, Tword64]
  case refine_6 =>
    intro tvs ctors store w
    simp [checkFreevars, checkFreevarsList, Tdouble]
  case refine_7 =>
    intro tvs ctors store vs params stamp args types id free arity values lookup ih
    simp only [checkFreevars, checkFreevarsListEqAll]
    exact free
  case refine_8 =>
    intro tvs ctors store vs types values ih
    simpa [Ttup, checkFreevars] using ih
  case refine_9 =>
    intro tvs ctors store env tenv localEnv name body t1 t2 tenvOk localOk closed
      constructors values free bodyType ih
    have closedTvar : numTvs (bindTvar tvs localEnv) = tvs :=
      numTvsBindTvarClosed tvs localEnv closed
    have tvarOk : tenvValExpOk (bindTvar tvs localEnv) := by
      simp only [bindTvar]
      split
      · exact localOk
      · simp only [tenvValExpOk]
        exact localOk
    have okExp : tenvValExpOk (.bindName name 0 t1 (bindTvar tvs localEnv)) := by
      simp only [tenvValExpOk, Nat.zero_add, closedTvar]
      exact ⟨free, tvarOk⟩
    have t2free : checkFreevars tvs [] t2 = true := by
      have h := (typeEFreevars.1 tenv (.bindName name 0 t1 (bindTvar tvs localEnv))
        body t2 bodyType) ⟨okExp, tenvOk.1⟩
      simpa only [numTvs, closedTvar] using h
    simp [Tfn, checkFreevars, checkFreevarsList]
    exact ⟨free, t2free⟩
  case refine_10 =>
    intro tvs ctors store env funs name t tenv localEnv bindings tenvOk localOk closed
      constructors values typed lookup distinct member ih
    obtain ⟨t1, t2, ht, hfree⟩ :=
      typeFunsTfn tenv (bindVarList 0 bindings (bindTvar tvs localEnv)) funs bindings t name
        ⟨typed, lookup⟩
    have closedBind : numTvs (bindVarList 0 bindings (bindTvar tvs localEnv)) = tvs := by
      rw [numTvsBindVarList]
      exact numTvsBindTvarClosed tvs localEnv closed
    rw [closedBind] at hfree
    rw [ht]
    exact hfree
  case refine_11 =>
    intro tvs ctors store n t free lookup
    simpa [Tref, checkFreevars, checkFreevarsList]
      using checkFreevarsAdd 0 [] t free tvs (Nat.zero_le tvs)
  case refine_12 =>
    intro tvs ctors store n lookup
    simp [checkFreevars, checkFreevarsList, Tword8array]
  case refine_13 =>
    intro tvs ctors store n t free lookup
    simpa [Tarray, checkFreevars, checkFreevarsList]
      using checkFreevarsAdd 0 [] t free tvs (Nat.zero_le tvs)
  case refine_14 =>
    intro tvs ctors store vs t free values ih
    simpa [Tvector, checkFreevars, checkFreevarsList]
      using checkFreevarsAdd 0 [] t free tvs (Nat.zero_le tvs)
  case refine_15 =>
    intro tvs ctors store
    simp [checkFreevarsList]
  case refine_16 =>
    intro tvs ctors store v t vs ts head tail ihHead ihTail
    simp [checkFreevarsList, ihHead, ihTail]
  case refine_17 =>
    intros
    trivial

end Flapjack.TypeSysProps
