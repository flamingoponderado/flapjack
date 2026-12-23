module

public import Flapjack.SemanticPrimitivesHOL.ApplyProps
public import Flapjack.EvaluateProps

@[expose] public section

/-! The FFI-state replacement law for source primitive application.

HOL's `semanticPrimitivesPropsTheory` shows that a successful application that
neither aborts with an FFI error nor changes the FFI component succeeds
unchanged under any other FFI state, of any type. The untagged lemmas below
carry the case analysis over the assembled numeric, basic and FFI dispatchers;
the tagged theorem is the source statement itself. The FFI arm needs
`callFFIHOL_return_unchanged` from the evaluator's FFI lemmas, which is why this
module imports `Flapjack.EvaluateProps` rather than living in `ApplyProps`. -/
namespace Flapjack.SemanticPrimitivesHOL
open Flapjack.AstHOL

/-- A successful numeric application reproduces its store and result under any
replacement FFI state, because the numeric dispatcher only consults the store.
Untagged Flapjack infrastructure. -/
theorem doAppNumericCore_some_ffi {σ τ : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (op : Op) (args : List Value) (ffi' : HolFfiState τ) (refs' : Store Value)
    (res : Result Value Value)
    (h : doAppNumericCore (refs, ffi) op args = some (some ((refs', ffi), res))) :
    doAppNumericCore (refs, ffi') op args = some (some ((refs', ffi'), res)) := by
  cases op
  all_goals (try (simp only [doAppNumericCore] at h ⊢))
  all_goals (repeat' (first
    | split at h
    | split
    | dsimp only at h
    | dsimp only
    | simp only [Option.some.injEq] at h
    | simp only [Option.some.injEq]
    | simp only [Prod.mk.injEq] at h
    | simp only [Prod.mk.injEq]
    | simp only [Bind.bind] at h
    | rw [Option.bind_eq_some_iff] at h
    | obtain ⟨_, h⟩ := h
    | simp only [Option.getD_some] at h
    | subst h
    | simp [boundsFailure, readIndexed, updateIndexed, thunkOp] at h))
  all_goals (try simp_all)

/-- A successful basic application for a non-FFI operation reproduces its store
and result under any replacement FFI state. Untagged Flapjack infrastructure. -/
theorem doAppBasic_some_ffi {σ τ : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (op : Op) (args : List Value) (ffi' : HolFfiState τ) (refs' : Store Value)
    (res : Result Value Value)
    (hne : ∀ s : Flapjack.Basis.Pure.MlString.MlString, op ≠ .ffi s)
    (h : (doAppBasic (refs, ffi) op args).getD none = some ((refs', ffi), res)) :
    (doAppBasic (refs, ffi') op args).getD none = some ((refs', ffi'), res) := by
  cases op
  all_goals (try (exact absurd rfl (hne ‹Flapjack.Basis.Pure.MlString.MlString›)))
  all_goals (try (simp only [doAppBasic] at h ⊢))
  all_goals (repeat' (first
    | split at h
    | split
    | dsimp only at h
    | dsimp only
    | simp only [Option.some.injEq] at h
    | simp only [Option.some.injEq]
    | simp only [Prod.mk.injEq] at h
    | simp only [Prod.mk.injEq]
    | simp only [Bind.bind] at h
    | rw [Option.bind_eq_some_iff] at h
    | rw [Option.map_eq_some_iff] at h
    | obtain ⟨_, h⟩ := h
    | simp only [Option.getD_some] at h
    | subst h
    | simp [boundsFailure, readIndexed, updateIndexed, thunkOp] at h))
  all_goals (try (simp [boundsFailure, readIndexed, updateIndexed, thunkOp]))
  all_goals (try simp_all)
  all_goals (try omega)

/-- A successful arithmetic application reproduces its store and result under
any replacement FFI state; the arm only maps `doArith` over the arguments.
Untagged Flapjack infrastructure. -/
theorem doAppArith_some_ffi {σ τ : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (ffi' : HolFfiState τ) (action : Arith) (typ : PrimType) (args : List Value)
    (refs' : Store Value) (res : Result Value Value)
    (h : doApp (refs, ffi) (.arith action typ) args = some ((refs', ffi), res)) :
    doApp (refs, ffi') (.arith action typ) args = some ((refs', ffi'), res) := by
  simp only [doApp] at h ⊢
  split at h
  · rename_i hc
    rw [ite_eq_left hc]
    rw [Option.map_eq_some_iff] at h
    obtain ⟨w, hw, hw'⟩ := h
    rw [hw]
    cases w with
    | inl error =>
        simp only [Prod.mk.injEq] at hw'
        obtain ⟨⟨hr, _⟩, hres⟩ := hw'
        subst hr
        subst hres
        rfl
    | inr value =>
        simp only [Prod.mk.injEq] at hw'
        obtain ⟨⟨hr, _⟩, hres⟩ := hw'
        subst hr
        subst hres
        rfl
  · simp at h

/-- A successful conversion application reproduces its store and result under
any replacement FFI state. Untagged Flapjack infrastructure. -/
theorem doAppFromTo_some_ffi {σ τ : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (ffi' : HolFfiState τ) (source target : PrimType) (args : List Value)
    (refs' : Store Value) (res : Result Value Value)
    (h : doApp (refs, ffi) (.fromTo source target) args = some ((refs', ffi), res)) :
    doApp (refs, ffi') (.fromTo source target) args = some ((refs', ffi'), res) := by
  simp only [doApp] at h ⊢
  cases args with
  | nil => simp at h
  | cons v rest =>
    cases rest with
    | nil =>
      dsimp only at h ⊢
      by_cases hc : checkType source v = true
      · rw [ite_eq_left hc]
        rw [ite_eq_left hc] at h
        rw [Option.map_eq_some_iff] at h
        obtain ⟨w, hw, hw'⟩ := h
        rw [hw]
        cases w with
        | inl error =>
            simp only [Prod.mk.injEq] at hw'
            obtain ⟨⟨hr, _⟩, hres⟩ := hw'
            subst hr
            subst hres
            rfl
        | inr value =>
            simp only [Prod.mk.injEq] at hw'
            obtain ⟨⟨hr, _⟩, hres⟩ := hw'
            subst hr
            subst hres
            rfl
      · rw [ite_eq_right hc]
        rw [ite_eq_right hc] at h
        simp at h
    | cons _ _ => simp at h

/-- A successful test application reproduces its store and result under any
replacement FFI state. Untagged Flapjack infrastructure. -/
theorem doAppTest_some_ffi {σ τ : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (ffi' : HolFfiState τ) (test : Test) (typ : PrimType) (args : List Value)
    (refs' : Store Value) (res : Result Value Value)
    (h : doApp (refs, ffi) (.test test typ) args = some ((refs', ffi), res)) :
    doApp (refs, ffi') (.test test typ) args = some ((refs', ffi'), res) := by
  simp only [doApp] at h ⊢
  cases args with
  | nil => simp at h
  | cons first rest =>
    cases rest with
    | nil => simp at h
    | cons second rest =>
      cases rest with
      | nil =>
        dsimp only at h ⊢
        split at h
        · simp at h
        · rename_i hb
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨hr, _⟩, hres⟩ := h
          subst hr
          subst hres
          rfl
      | cons _ _ => simp at h

/-- The FFI arm of `do_app`: a successful call whose resulting FFI state equals
the input state, and whose result is not an FFI error, must be the identity
external call, so it succeeds unchanged under any replacement FFI state.
Untagged Flapjack infrastructure. -/
theorem doAppFfi_some_same {σ τ : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (ffi' : HolFfiState τ) (name : Flapjack.Basis.Pure.MlString.MlString)
    (args : List Value) (refs' : Store Value) (res : Result Value Value)
    (h : doApp (refs, ffi) (.ffi name) args = some ((refs', ffi), res))
    (hne : ∀ outcome, res ≠ .err (.abort (.ffiError outcome))) :
    doApp (refs, ffi') (.ffi name) args = some ((refs', ffi'), res) := by
  simp only [doApp, doAppNumericCore] at h ⊢
  simp only [doAppBasic, Option.getD_some] at h ⊢
  cases args with
  | nil => simp at h
  | cons first rest =>
    cases rest with
    | nil => simp at h
    | cons second rest =>
      cases rest with
      | nil =>
        cases first with
        | litv l =>
          cases l with
          | strLit configuration =>
            cases second with
            | loc _ address =>
              try dsimp only at h ⊢
              cases hstore : storeLookup address refs with
              | none =>
                  rw [hstore] at h
                  simp at h ⊢
              | some stored =>
                  cases stored with
                  | refv _ =>
                      rw [hstore] at h
                      simp at h
                  | varray _ =>
                      rw [hstore] at h
                      simp at h
                  | thunk _ _ =>
                      rw [hstore] at h
                      simp at h
                  | w8array bytes =>
                      rw [hstore] at h
                      try dsimp only at h ⊢
                      cases hcall : callFFIHOL ffi (.extCall name)
                          configuration.explode bytes with
                      | final event =>
                          rw [hcall] at h
                          simp only [Option.some.injEq, Prod.mk.injEq] at h
                          obtain ⟨_, hres⟩ := h
                          exact absurd hres.symm (hne event)
                      | ret ffiNew bytesNew =>
                          rw [hcall] at h
                          simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq,
                            Prod.mk.injEq] at h
                          obtain ⟨store', hstore', hpair⟩ := h
                          obtain ⟨⟨hr1, hr2⟩, hres⟩ := hpair
                          subst hr1
                          rw [hr2] at hcall
                          obtain ⟨hname, hbytes⟩ :=
                            (callFFIHOL_return_unchanged ffi (.extCall name)
                              configuration.explode bytes bytesNew).mp hcall
                          have hname' :
                              name = Flapjack.Basis.Pure.MlString.MlString.implode [] := by
                            simpa using hname
                          subst hres
                          simp only [hname']
                          rw [hbytes] at hstore'
                          simp [callFFIHOL, hstore']
            | conv _ _ => simp at h
            | closure _ _ _ => simp at h
            | recclosure _ _ _ => simp at h
            | litv _ => simp at h
            | vectorv _ => simp at h
            | env _ _ => simp at h
          | intLit _ => simp at h
          | char _ => simp at h
          | word8 _ => simp at h
          | word64 _ => simp at h
          | float64 _ => simp at h
        | conv _ _ => simp at h
        | closure _ _ _ => simp at h
        | recclosure _ _ _ => simp at h
        | loc _ _ => simp at h
        | vectorv _ => simp at h
        | env _ _ => simp at h
      | cons _ _ => simp at h

/-- The numeric-or-basic fallback of the dispatcher reproduces the same store,
result and (replaced) FFI component. Untagged Flapjack infrastructure. -/
theorem doAppFallback_replaceFfi {σ τ : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (ffi' : HolFfiState τ) (op : Op) (args : List Value) (refs' : Store Value)
    (res : Result Value Value)
    (hop : ∀ s : Flapjack.Basis.Pure.MlString.MlString, op ≠ .ffi s)
    (h : (match doAppNumericCore (refs, ffi) op args with
          | some result => result
          | none => (doAppBasic (refs, ffi) op args).getD none) =
        some ((refs', ffi), res)) :
    (match doAppNumericCore (refs, ffi') op args with
      | some result => result
      | none => (doAppBasic (refs, ffi') op args).getD none) =
        some ((refs', ffi'), res) := by
  cases hcore : doAppNumericCore (refs, ffi) op args with
  | none =>
      rw [hcore] at h
      rw [doAppNumericCore_none_ffi refs ffi op args ffi' hcore]
      exact doAppBasic_some_ffi refs ffi op args ffi' refs' res hop h
  | some inner =>
      have h' : inner = some ((refs', ffi), res) := by
        rw [hcore] at h
        simpa using h
      rw [h'] at hcore
      rw [doAppNumericCore_some_ffi refs ffi op args ffi' refs' res hcore]

/-- Non-FFI source operations reproduce the same store, result and (replaced)
FFI component. Untagged Flapjack infrastructure. -/
theorem doApp_replaceFfi {σ τ : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (ffi' : HolFfiState τ) (op : Op) (args : List Value) (refs' : Store Value)
    (res : Result Value Value)
    (hop : ∀ s : Flapjack.Basis.Pure.MlString.MlString, op ≠ .ffi s)
    (h : doApp (refs, ffi) op args = some ((refs', ffi), res)) :
    doApp (refs, ffi') op args = some ((refs', ffi'), res) := by
  cases op
  all_goals (try (exact absurd rfl (hop ‹Flapjack.Basis.Pure.MlString.MlString›)))
  all_goals (try (exact doAppArith_some_ffi refs ffi ffi' _ _ args refs' res h))
  all_goals (try (exact doAppFromTo_some_ffi refs ffi ffi' _ _ args refs' res h))
  all_goals (try (exact doAppTest_some_ffi refs ffi ffi' _ _ args refs' res h))
  all_goals (try (simp only [doApp] at h ⊢))
  all_goals (try (exact doAppFallback_replaceFfi refs ffi ffi' _ args refs' res hop h))

/-- HOL's `do_app_SOME_ffi_same` (semanticPrimitivesPropsScript 247-258): a
successful application that neither reports an FFI error nor changes the FFI
component succeeds unchanged for any other FFI state. HOL closes it with a
seven-line `gvs`/`rveq` script; the proof here reuses the untagged case
analyses above. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "do_app_SOME_ffi_same"]
theorem doApp_some_ffi_same {σ τ : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (op : Op) (args : List Value) (refs' : Store Value) (res : Result Value Value)
    (ffi' : HolFfiState τ)
    (h : doApp (refs, ffi) op args = some ((refs', ffi), res) ∧
      ∀ outcome, res ≠ .err (.abort (.ffiError outcome))) :
    doApp (refs, ffi') op args = some ((refs', ffi'), res) := by
  obtain ⟨h, hne⟩ := h
  by_cases hop : ∃ name, op = .ffi name
  · obtain ⟨name, rfl⟩ := hop
    exact doAppFfi_some_same refs ffi ffi' name args refs' res h hne
  · have hop' : ∀ name, op ≠ .ffi name := by
      intro name heq
      exact hop ⟨name, heq⟩
    exact doApp_replaceFfi refs ffi ffi' op args refs' res hop' h

end Flapjack.SemanticPrimitivesHOL
