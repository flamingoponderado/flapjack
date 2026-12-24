module

public import Flapjack.FfiHOL
public import Flapjack.EvaluateHOL
public import Flapjack.EvaluateHOL.Definition
public import Mathlib.Logic.Relation

@[expose] public section

namespace Flapjack

open SemanticPrimitivesHOL EvaluateHOL

@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "call_FFI_LENGTH"]
theorem callFFIHOL_length {σ : Type} (st : HolFfiState σ) (index : HolFfiName)
    (conf x : List (BitVec 8)) (newSt : HolFfiState σ) (newBytes : List (BitVec 8))
    (h : callFFIHOL st index conf x = .ret newSt newBytes) : x.length = newBytes.length :=
  (callFFIHOL_ret_length st index conf x newBytes newSt h).symm

/-- Original `call_FFI_return_unchanged`: a returning call is only possible on the
identity external-call name, and then the state and bytes are unchanged. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "call_FFI_return_unchanged"]
theorem callFFIHOL_return_unchanged {σ : Type} (ffi : HolFfiState σ) (s : HolFfiName)
    (conf bytes bytes' : List (BitVec 8)) :
    callFFIHOL ffi s conf bytes = .ret ffi bytes' ↔
      s = .extCall (Flapjack.Basis.Pure.MlString.MlString.implode []) ∧ bytes' = bytes := by
  unfold callFFIHOL
  by_cases h : s = .extCall (Flapjack.Basis.Pure.MlString.MlString.implode [])
  · rw [ite_eq_left h]
    simp [h, eq_comm]
  · rw [ite_eq_right h]
    constructor
    · intro heq
      exfalso
      cases hor : ffi.oracle s ffi.ffiState conf bytes with
      | final outcome => simp [hor] at heq
      | ret nextState nextBytes =>
        simp only [hor] at heq
        by_cases hlen : nextBytes.length = bytes.length
        · rw [ite_eq_left hlen] at heq
          simp only [HolFfiResult.ret.injEq] at heq
          have hlen2 := congrArg (fun st : HolFfiState σ => st.ioEvents.length) heq.1
          simp at hlen2
        · simp [hlen] at heq
    · intro hs
      exact absurd hs.1 h

/-- Flapjack-specific strictness lemma (no standalone HOL declaration): a
    successful **non-identity** FFI call always changes the observable event
    log.  This is the fact that makes the FFI arms of
    `evaluate_mrec_FUNPOW_Ret_io_events` vacuous: their hypothesis
    `t.ffi.ioEvents = ffi.ioEvents` is refuted as soon as the evaluator
    actually performs the call.  Derived from
    `callFFIHOL_ret_ffi_eq_of_ioEvents_eq` together with
    `callFFIHOL_return_unchanged`: an unchanged log would make the returned
    state the input state, and a `.ret` of the input state is only possible on
    the identity external-call name. -/
theorem callFFIHOL_ret_ioEvents_ne {σ : Type}
    (state next : HolFfiState σ) (name : HolFfiName)
    (configuration bytes nextBytes : List (BitVec 8))
    (hcall : callFFIHOL state name configuration bytes = .ret next nextBytes)
    (hname : name ≠ .extCall (Flapjack.Basis.Pure.MlString.MlString.implode [])) :
    next.ioEvents ≠ state.ioEvents := by
  intro hevents
  have hnext := callFFIHOL_ret_ffi_eq_of_ioEvents_eq state next name configuration
    bytes nextBytes hcall hevents
  rw [hnext] at hcall
  exact hname ((callFFIHOL_return_unchanged state name configuration bytes nextBytes).mp
    hcall).1

/-- HOL's single successful FFI-call relation. All four witnesses are retained:
the name, configuration, input bytes, and returned bytes. This is the step
relation, rather than its reflexive-transitive closure. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "call_FFI_rel_def"]
def callFFIRelHOL {σ : Type} (before after : HolFfiState σ) : Prop :=
  ∃ (name : HolFfiName) (configuration bytes returned : List (BitVec 8)),
    callFFIHOL before name configuration bytes = .ret after returned

@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "call_FFI_rel_consts"]
theorem callFFIRelHOL_consts {σ : Type} (s1 s2 : HolFfiState σ)
    (h : callFFIRelHOL s1 s2) : s2.oracle = s1.oracle := by
  obtain ⟨name, conf, bytes, returned, hcall⟩ := h
  unfold callFFIHOL at hcall
  split at hcall
  · cases hcall
    rfl
  · cases horacle : s1.oracle name s1.ffiState conf bytes with
    | final outcome => simp [horacle] at hcall
    | ret next bytes' =>
      simp only [horacle] at hcall
      split at hcall
      · cases hcall
        rfl
      · cases hcall

@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "RTC_call_FFI_rel_consts"]
theorem callFFIRelHOL_rtc_consts {σ : Type} (s1 s2 : HolFfiState σ)
    (h : Relation.ReflTransGen callFFIRelHOL s1 s2) : s2.oracle = s1.oracle := by
  induction h with
  | refl => rfl
  | @tail middle last hsteps hstep ih =>
      exact (callFFIRelHOL_consts middle last hstep).trans ih

/-- FFI trace growth and state equality when no event was appended. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "io_events_mono_def"]
def ioEventsMonoHOL {σ : Type} (before after : HolFfiState σ) : Prop :=
  before.ioEvents <+: after.ioEvents ∧ (after.ioEvents = before.ioEvents → after = before)

@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "io_events_mono_refl"]
theorem ioEventsMonoHOL_refl {σ : Type} (ffi : HolFfiState σ) : ioEventsMonoHOL ffi ffi :=
  ⟨List.prefix_refl _, fun _ => rfl⟩

@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "io_events_mono_trans"]
theorem ioEventsMonoHOL_trans {σ : Type} (ffi1 ffi2 ffi3 : HolFfiState σ)
    (h : ioEventsMonoHOL ffi1 ffi2 ∧ ioEventsMonoHOL ffi2 ffi3) : ioEventsMonoHOL ffi1 ffi3 := by
  refine ⟨h.1.1.trans h.2.1, ?_⟩
  intro eq
  have eq12 : ffi2.ioEvents = ffi1.ioEvents := (eq ▸ h.2.1).eq_of_length_le h.1.1.length_le
  have eq23 : ffi3.ioEvents = ffi2.ioEvents := eq.trans eq12.symm
  exact (h.2.2 eq23).trans (h.1.2 eq12)

@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "io_events_mono_antisym"]
theorem ioEventsMonoHOL_antisym {σ : Type} (s1 s2 : HolFfiState σ)
    (h : ioEventsMonoHOL s1 s2 ∧ ioEventsMonoHOL s2 s1) : s1 = s2 := by
  exact (h.1.2 (h.2.1.eq_of_length_le h.1.1.length_le)).symm

/-- Flapjack helper, with no separately named HOL original: one successful
FFI transition preserves and extends its trace. -/
theorem callFFIRelHOL_ioEventsMono {σ : Type} {s1 s2 : HolFfiState σ}
    (h : callFFIRelHOL s1 s2) : ioEventsMonoHOL s1 s2 := by
  obtain ⟨name, conf, bytes, returned, hcall⟩ := h
  exact ⟨callFFIHOL_return_ioEvents_prefix s1 name conf bytes s2 returned hcall,
    callFFIHOL_ret_ffi_eq_of_ioEvents_eq s1 s2 name conf bytes returned hcall⟩

@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "call_FFI_rel_io_events_mono"]
theorem callFFIRelHOL_rtc_ioEventsMono {σ : Type} (s1 s2 : HolFfiState σ)
    (h : Relation.ReflTransGen callFFIRelHOL s1 s2) : ioEventsMonoHOL s1 s2 := by
  induction h with
  | refl => exact ioEventsMonoHOL_refl _
  | @tail middle last hsteps hstep ih =>
      exact ioEventsMonoHOL_trans s1 middle last ⟨ih, callFFIRelHOL_ioEventsMono hstep⟩

/-- Original `list_result_eq_Rval`: a list result is a single value exactly when
the source result is that value. -/
@[simp, hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "list_result_eq_Rval"]
theorem listResult_eq_val {α β : Type} (r : Result α β) (r' : List α) :
    listResult r = .val r' ↔ ∃ v, r' = [v] ∧ r = .val v := by
  cases r with
  | val v =>
    simp [listResult]
    exact eq_comm
  | err e => simp [listResult]

/-- Original `list_result_eq_Rerr`: a list result is an error exactly when the
source result is that error. -/
@[simp, hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "list_result_eq_Rerr"]
theorem listResult_eq_err {α β : Type} (r : Result α β) (e : ErrorResult β) :
    listResult r = .err e ↔ r = .err e := by
  cases r with
  | val v => simp [listResult]
  | err e' => simp [listResult]

/-- Original `list_result_inj`: the list-result wrapper is injective. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "list_result_inj"]
theorem listResult_inj {α β : Type} (x y : Result α β) (h : listResult x = listResult y) :
    x = y := by
  cases x with
  | val v =>
    cases y with
    | val w => simpa [listResult] using h
    | err e => simp [listResult] at h
  | err e =>
    cases y with
    | val w => simp [listResult] at h
    | err e' => simpa [listResult] using h

/-- Original `dest_IO_event_def`: the three components of an FFI event. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "dest_IO_event_def"]
def destIOEvent : HolIoEvent → HolFfiName × List (BitVec 8) × List (BitVec 8 × BitVec 8)
  | ⟨s, c, b⟩ => (s, c, b)

/-- The empty source environment: both namespaces empty. -/
abbrev emptySemEnv : SemEnv Value :=
  { v := NamespaceHOL.nsEmpty, c := NamespaceHOL.nsEmpty }

/-- Original `evaluate_decs_nil`: evaluating no declarations returns the
incoming state with the empty environment. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "evaluate_decs_nil"]
theorem evaluateDecs_nil {σ : Type} (st : State σ) (env : SemEnv Value) :
    evaluateDecs st env [] = (st, Result.val emptySemEnv) := by
  rw [evaluateDecs]
  rfl

end Flapjack
