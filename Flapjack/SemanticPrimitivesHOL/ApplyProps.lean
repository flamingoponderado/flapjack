module

public import Flapjack.SemanticPrimitivesHOL.ApplyNumeric

@[expose] public section

/-! State, abort and FFI laws for source primitive application.

HOL's `semanticPrimitivesPropsTheory` proves that an aborting application keeps
the original state, that such an abort is never a timeout, and how the FFI
component of the state evolves. The untagged lemmas below carry the case
analysis over the assembled numeric and basic dispatchers; the tagged theorems
are the source statements themselves. -/
namespace Flapjack.SemanticPrimitivesHOL
open Flapjack.AstHOL

/-- The numeric dispatcher never aborts: every arm yields the original state
with a value or a raised exception. Untagged Flapjack infrastructure. -/
theorem doAppNumericCore_noAbort {σ : Type} (state : Store Value × HolFfiState σ) (op : Op)
    (values : List Value) (x : Store Value × HolFfiState σ) (a : Abort)
    (h : doAppNumericCore state op values = some (some (x, .err (.abort a)))) : False := by
  unfold doAppNumericCore at h
  repeat' split at h
  all_goals (try (simp only [Option.some.injEq] at h))
  all_goals (try (simp only [Bind.bind, Option.bind_eq_some_iff] at h))
  all_goals (try (obtain ⟨w, _, h⟩ := h))
  all_goals (try (repeat' split at h))
  all_goals (try (simp only [Option.some.injEq] at h))
  all_goals (try (simp at h))

/-- An aborting basic application returns the original state, and the abort is
the final-event case of the FFI call. Untagged Flapjack infrastructure. -/
theorem doAppBasic_abort {σ : Type} (state : Store Value × HolFfiState σ) (op : Op)
    (values : List Value) (x : Store Value × HolFfiState σ) (a : Abort)
    (h : (doAppBasic state op values).getD none = some (x, .err (.abort a))) :
    x = state ∧ ∃ e, a = .ffiError e := by
  unfold doAppBasic at h
  repeat' first
    | split at h
    | simp only [Option.some.injEq] at h
    | simp [Option.bind_eq_some_iff] at h
    | simp [boundsFailure, readIndexed, updateIndexed, thunkOp] at h
  all_goals (try (simp at h))
  all_goals (try (refine ⟨?_, ?_⟩))
  all_goals (try (obtain ⟨hx, ha⟩ := h))
  all_goals (try (exact hx.symm))
  all_goals (try (exact ⟨_, ha.symm⟩))

/-- Every aborting source application returns the original state and reports an
FFI error. Untagged Flapjack infrastructure for the two HOL laws below. -/
theorem doApp_abort_state {σ : Type} (state : Store Value × HolFfiState σ) (op : Op)
    (values : List Value) (x : Store Value × HolFfiState σ) (a : Abort)
    (h : doApp state op values = some (x, .err (.abort a))) :
    x = state ∧ ∃ e, a = .ffiError e := by
  cases op
  all_goals (try (simp only [doApp] at h))
  all_goals (try (repeat' split at h))
  all_goals (try (simp only [Option.some.injEq] at h))
  all_goals (try (simp only [Bind.bind, Option.bind_eq_some_iff] at h))
  all_goals (try (simp only [Option.map_eq_some_iff] at h))
  all_goals (try (rcases h with ⟨w, _, h⟩))
  all_goals (try (cases w))
  all_goals (try (repeat' split at h))
  all_goals (try (simp only [Option.some.injEq] at h))
  all_goals (try (exact doAppBasic_abort _ _ _ _ _ (by assumption)))
  all_goals (try (exfalso))
  all_goals (try (exact doAppNumericCore_noAbort _ _ _ _ _ (by assumption)))
  all_goals (try (simp at h))

/-- HOL's `do_app_type_error`: an aborting application leaves the state
unchanged. The proof reuses the untagged case analysis `doApp_abort_state`
against HOL's five-line `Cases_on`/`dsimp` script. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "do_app_type_error"]
theorem doApp_type_error {σ : Type} (state : Store Value × HolFfiState σ) (op : Op)
    (values : List Value) (x : Store Value × HolFfiState σ) (a : Abort)
    (h : doApp state op values = some (x, .err (.abort a))) : x = state :=
  (doApp_abort_state state op values x a h).1

/-- HOL's `do_app_not_timeout`: an aborting application never reports a
timeout, because the only abort the dispatcher produces is an FFI final event. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "do_app_not_timeout"]
theorem doApp_not_timeout {σ : Type} (state : Store Value × HolFfiState σ) (op : Op)
    (values : List Value) (x : Store Value × HolFfiState σ) (a : Abort)
    (h : doApp state op values = some (x, .err (.abort a))) : a ≠ .timeoutError := by
  obtain ⟨e, rfl⟩ := (doApp_abort_state state op values x a h).2
  intro hc
  exact Abort.noConfusion hc

end Flapjack.SemanticPrimitivesHOL
