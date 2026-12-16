module

public import Flapjack.EvaluateProps
public import Aesop
public import Flapjack.SemanticPrimitivesHOL.ApplyNumeric
public import Flapjack.SemanticPrimitivesHOL.ApplyFfiSame

@[expose] public section

/-! Cases and assembly of the original primitive-application FFI transition
theorem. The evaluator and dispatcher are pending source and carrier review;
floating-point operations inherit the rational-cut assumption in
`docs/SOUNDNESS.md`. -/
namespace Flapjack.EvaluateProps
open Flapjack.SemanticPrimitivesHOL Flapjack.Basis.Pure.MlString

/-- Flapjack helper, with no separate HOL declaration: the basic dispatcher
preserves the FFI state or returns a successful FFI transition. -/
theorem doAppBasic_ffi {σ : Type} (store store' : Store Value)
    (ffi ffi' : HolFfiState σ) (op : AstHOL.Op) (values : List Value)
    (result : Result Value Value)
    (h : doAppBasic (store, ffi) op values = some (some ((store', ffi'), result))) :
    ffi' = ffi ∨ ∃ name conf bytes returned,
      callFFIHOL ffi name conf bytes = .ret ffi' returned := by
  cases op <;> simp only [doAppBasic] at h <;>
    repeat' first | split at h | simp_all [Option.bind_eq_some_iff, boundsFailure, readIndexed, updateIndexed, thunkOp]
  all_goals aesop

/-- Flapjack helper: numeric application does not modify the FFI state. -/
theorem doAppNumericCore_ffi {σ : Type} (store store' : Store Value)
    (ffi ffi' : HolFfiState σ) (op : AstHOL.Op) (values : List Value)
    (result : Result Value Value)
    (h : doAppNumericCore (store, ffi) op values = some (some ((store', ffi'), result))) :
    ffi' = ffi := by
  cases op <;> simp only [doAppNumericCore] at h <;>
    repeat' first | split at h | simp_all [Option.bind_eq_some_iff]
  all_goals obtain ⟨_, _, ⟨_, hffi⟩, _⟩ := h; exact hffi.symm

/-- Flapjack operation-specific helper for the general FFI transition proof. -/
theorem doAppArith_callFFIRel {σ : Type} (store store' : Store Value)
    (ffi ffi' : HolFfiState σ) (action : AstHOL.Arith) (typ : AstHOL.PrimType)
    (values : List Value) (result : Result Value Value)
    (h : doApp (store, ffi) (.arith action typ) values = some ((store', ffi'), result)) :
    Relation.ReflTransGen callFFIRelHOL ffi ffi' := by
  simp only [doApp] at h
  split at h
  ·
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨result, _, heq⟩ := h
    cases result <;> cases heq <;> exact Relation.ReflTransGen.refl
  · simp at h

/-- Flapjack operation-specific helper for the general FFI transition proof. -/
theorem doAppFromTo_callFFIRel {σ : Type} (store store' : Store Value)
    (ffi ffi' : HolFfiState σ) (source target : AstHOL.PrimType)
    (values : List Value) (result : Result Value Value)
    (h : doApp (store, ffi) (.fromTo source target) values = some ((store', ffi'), result)) :
    Relation.ReflTransGen callFFIRelHOL ffi ffi' := by
  rw [doApp_fromTo_core] at h
  cases hn : doAppNumericCore (store, ffi) (.fromTo source target) values with
  | none => simp [hn] at h
  | some outcome =>
    simp only [hn, Option.getD_some] at h
    have heq := doAppNumericCore_ffi store store' ffi ffi' (.fromTo source target) values result (by rw [hn]; exact congrArg some h)
    subst ffi'
    exact Relation.ReflTransGen.refl

/-- Flapjack operation-specific helper for the general FFI transition proof. -/
theorem doAppTest_callFFIRel {σ : Type} (store store' : Store Value)
    (ffi ffi' : HolFfiState σ) (test : AstHOL.Test) (typ : AstHOL.PrimType)
    (values : List Value) (result : Result Value Value)
    (h : doApp (store, ffi) (.test test typ) values = some ((store', ffi'), result)) :
    Relation.ReflTransGen callFFIRelHOL ffi ffi' := by
  simp only [doApp] at h
  repeat' first | split at h | simp_all
  all_goals exact Relation.ReflTransGen.refl

/-- Flapjack operation-specific helper for the general FFI transition proof. -/
theorem doAppFfi_callFFIRel {σ : Type} (store store' : Store Value)
    (ffi ffi' : HolFfiState σ) (name : MlString) (values : List Value)
    (result : Result Value Value)
    (h : doApp (store, ffi) (.ffi name) values = some ((store', ffi'), result)) :
    Relation.ReflTransGen callFFIRelHOL ffi ffi' := by
  simp only [doApp, doAppNumericCore, doAppBasic] at h
  repeat' first | split at h | simp_all
  all_goals try exact Relation.ReflTransGen.refl
  case h_1 =>
    obtain ⟨_, _, heq⟩ := Option.bind_eq_some_iff.mp h
    simp_all
    apply Relation.ReflTransGen.single
    exact ⟨_, _, _, _, by assumption⟩

/-- Flapjack helper for dispatching a supported basic operation. -/
theorem doAppBasic_getD_callFFIRel {σ : Type} (store store' : Store Value)
    (ffi ffi' : HolFfiState σ) (op : AstHOL.Op) (values : List Value)
    (result : Result Value Value)
    (h : (doAppBasic (store, ffi) op values).getD none = some ((store', ffi'), result)) :
    Relation.ReflTransGen callFFIRelHOL ffi ffi' := by
  cases hb : doAppBasic (store, ffi) op values with
  | none => simp [hb] at h
  | some outcome =>
    simp only [hb, Option.getD] at h
    have hbasic : doAppBasic (store, ffi) op values = some (some ((store', ffi'), result)) := by
      rw [hb]; exact congrArg some h
    rcases doAppBasic_ffi store store' ffi ffi' op values result hbasic with heq | ⟨name, conf, bytes, returned, hcall⟩
    · subst ffi'; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨name, conf, bytes, returned, hcall⟩

/-- The original primitive-application FFI transition theorem. The dispatcher
inherits the rational-cut real-number assumption (SOUNDNESS item 8). -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "do_app_call_FFI_rel"]
theorem doApp_callFFIRel {σ : Type} (store : Store Value) (ffi : HolFfiState σ) (op : AstHOL.Op)
    (values : List Value) (store' : Store Value) (ffi' : HolFfiState σ)
    (result : Result Value Value)
    (h : doApp (store, ffi) op values = some ((store', ffi'), result)) :
    Relation.ReflTransGen callFFIRelHOL ffi ffi' := by
  cases op with
  | arith action typ => exact doAppArith_callFFIRel store store' ffi ffi' action typ values result h
  | test test typ => exact doAppTest_callFFIRel store store' ffi ffi' test typ values result h
  | ffi name => exact doAppFfi_callFFIRel store store' ffi ffi' name values result h
  | fromTo source target => exact doAppFromTo_callFFIRel store store' ffi ffi' source target values result h
  | _ =>
    simp only [doApp, doAppNumericCore] at h
    exact doAppBasic_getD_callFFIRel store store' ffi ffi' _ values result h

/-- Primitive execution preserves and extends FFI traces. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "do_app_io_events_mono"]
theorem doApp_ioEventsMono {σ : Type} (store : Store Value) (ffi : HolFfiState σ) (op : AstHOL.Op)
    (values : List Value) (store' : Store Value) (ffi' : HolFfiState σ)
    (result : Result Value Value)
    (h : doApp (store, ffi) op values = some ((store', ffi'), result)) :
    ioEventsMonoHOL ffi ffi' :=
  callFFIRelHOL_rtc_ioEventsMono ffi ffi' (doApp_callFFIRel store ffi op values store' ffi' result h)

open Flapjack.AstHOL

/-- The FFI arm of `do_app`: replacing the event log of the FFI state shifts the
returned log by the replaced prefix, leaving the store and result unchanged.
Untagged Flapjack infrastructure. -/
theorem doAppFfi_some_oracle_state {σ : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (name : Flapjack.Basis.Pure.MlString.MlString) (args : List Value)
    (refs' : Store Value) (ffi' : HolFfiState σ) (res : Result Value Value)
    (l : List HolIoEvent)
    (h : doApp (refs, ffi) (.ffi name) args = some ((refs', ffi'), res)) :
    doApp (refs, { ffi with ioEvents := l }) (.ffi name) args =
      some ((refs', { ffi' with
        ioEvents := l ++ ffi'.ioEvents.drop ffi.ioEvents.length }), res) := by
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
        | litv l' =>
          cases l' with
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
                          obtain ⟨⟨hr, hffi⟩, hres⟩ := h
                          subst hr
                          subst hffi
                          subst hres
                          rw [callFFIHOL_log_final ffi (.extCall name)
                            configuration.explode bytes l event hcall]
                          simp
                      | ret ffiNew bytesNew =>
                          rw [hcall] at h
                          simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq,
                            Prod.mk.injEq] at h
                          obtain ⟨store', hstore', hpair⟩ := h
                          obtain ⟨⟨hr1, hr2⟩, hres⟩ := hpair
                          subst hr1
                          subst hr2
                          subst hres
                          rw [callFFIHOL_log_ret ffi (.extCall name)
                            configuration.explode bytes l ffiNew bytesNew hcall]
                          dsimp only
                          rw [hstore']
                          simp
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

/-- HOL's `do_app_SOME_ffi_same_oracle_state`: replacing the event log of the
FFI state only shifts the returned log by the replaced prefix; the store and
result are reproduced. The FFI arm uses the two `callFFIHOL_log` helpers, every
other operation preserves the FFI state (HOL's `AllCaseEqs`/`PURE_FULL_CASE_TAC`
script). -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "do_app_SOME_ffi_same_oracle_state"]
theorem doApp_some_ffi_same_oracle_state {σ : Type} (refs : Store Value)
    (ffi : HolFfiState σ) (op : Op) (args : List Value) (refs' : Store Value)
    (ffi' : HolFfiState σ) (res : Result Value Value) (l : List HolIoEvent)
    (h : doApp (refs, ffi) op args = some ((refs', ffi'), res)) :
    doApp (refs, { ffi with ioEvents := l }) op args =
      some ((refs', { ffi' with
        ioEvents := l ++ ffi'.ioEvents.drop ffi.ioEvents.length }), res) := by
  by_cases hop : ∃ name, op = .ffi name
  · obtain ⟨name, rfl⟩ := hop
    exact doAppFfi_some_oracle_state refs ffi name args refs' ffi' res l h
  · have hop' : ∀ name, op ≠ .ffi name := by
      intro name heq
      exact hop ⟨name, heq⟩
    have hffi : ffi = ffi' := doApp_ffi_unchanged refs ffi op args refs' ffi' res ⟨hop', h⟩
    rw [← hffi] at h ⊢
    have hrep := doApp_replaceFfi refs ffi { ffi with ioEvents := l } op args refs' res hop' h
    simpa using hrep

/-- HOL's `do_app_ffi_mono`: primitive execution only extends the event log. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "do_app_ffi_mono"]
theorem doApp_ffi_mono {σ : Type} (refs : Store Value) (ffi : HolFfiState σ) (op : Op)
    (args : List Value) (refs' : Store Value) (ffi' : HolFfiState σ)
    (res : Result Value Value)
    (h : doApp (refs, ffi) op args = some ((refs', ffi'), res)) :
    ∃ l, ffi'.ioEvents = ffi.ioEvents ++ l := by
  obtain ⟨t, ht⟩ := (doApp_ioEventsMono refs ffi op args refs' ffi' res h).1
  exact ⟨t, ht.symm⟩

/-- HOL's `do_app_ffi_unchanged` (evaluatePropsScript 826-836): the
`semanticPrimitivesPropsTheory.do_app_SOME_ffi_same` law in its curried form,
with the replacement FFI state bound at the end of the statement. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "do_app_ffi_unchanged"]
theorem doApp_ffi_unchanged {σ τ : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (op : Op) (vs : List Value) (refs' : Store Value) (res : Result Value Value)
    (h : doApp (refs, ffi) op vs = some ((refs', ffi), res))
    (hne : ∀ outcome, res ≠ .err (.abort (.ffiError outcome))) :
    ∀ ffi2 : HolFfiState τ, doApp (refs, ffi2) op vs = some ((refs', ffi2), res) := by
  intro ffi2
  exact doApp_some_ffi_same refs ffi op vs refs' res ffi2 ⟨h, hne⟩

end Flapjack.EvaluateProps
