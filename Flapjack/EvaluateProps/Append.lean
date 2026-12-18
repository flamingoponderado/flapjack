module

public import Flapjack.EvaluateProps.Length
public import Mathlib.Tactic.Conv

@[expose] public section

/-! Source evaluation over cons and appended expression lists. -/
namespace Flapjack.EvaluateProps
open Flapjack.SemanticPrimitivesHOL Flapjack.AstHOL Flapjack.EvaluateHOL

@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "evaluate_cons"]
theorem evaluate_cons {σ : Type} (st : State σ) (env : SemEnv Value) (expr : AstHOL.Exp)
    (rest : List AstHOL.Exp) :
    evaluate st env (expr :: rest) =
      match evaluate st env [expr] with
      | (middle, .val values) =>
        match evaluate middle env rest with
        | (next, .val tail) => (next, .val (values ++ tail))
        | (next, .err error) => (next, .err error)
      | (middle, .err error) => (middle, .err error) := by
  cases rest with
  | nil =>
    cases h : evaluate st env [expr] with
    | mk middle result =>
      cases result with
      | err error => simp
      | val values => simp [evaluate]
  | cons second tail =>
    rw [evaluateConsSource]
    cases h : evaluate st env [expr] with
    | mk next result =>
      cases result with
      | err error => simp
      | val values =>
        obtain ⟨single, rfl⟩ := evaluateSingFull st env expr next values h
        cases h2 : evaluate next env (second :: tail) with
        | mk last result =>
          cases result with
          | err error => simp [h2]
          | val tailValues => simp [h2, headValue, holHd]

/-- Original `evaluate_Apps_Rerr`: a failing argument list makes the
left-nested `Opapp` application fail with the same state and error. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "evaluate_Apps_Rerr"]
theorem evaluate_Apps_Rerr {σ : Type} (xs : List AstHOL.Exp) (f : AstHOL.Exp) (st : State σ)
    (env : SemEnv Value) (s1 : State σ) (e : ErrorResult Value) :
    evaluate st env xs = (s1, .err e) →
    evaluate st env [holApps f xs.reverse] = (s1, .err e) := by
  induction xs generalizing f st env s1 e with
  | nil =>
    intro h
    simp [evaluate] at h
  | cons first rest ih =>
    intro h
    have appErr : ∀ (second : AstHOL.Exp) (middle : State σ),
        evaluate st env [first, second] = (middle, .err e) →
        evaluate st env [.app .opapp [second, first]] = (middle, .err e) := by
      intro second middle h2
      have hrev : ([second, first] : List AstHOL.Exp).reverse = [first, second] := by simp
      simp only [evaluate]
      rw [hrev, (fixClockEvaluate st env [first, second] []).1, h2]
    rw [evaluate_cons] at h
    simp only [List.reverse_cons, holApps_append, holApps]
    cases hfirst : evaluate st env [first] with
    | mk middle result =>
      cases result with
      | err err =>
        simp only [hfirst, Prod.mk.injEq, Result.err.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact appErr (holApps f rest.reverse) middle (by
          rw [evaluate_cons st env first [holApps f rest.reverse]]
          rw [hfirst])
      | val values =>
        cases hrest : evaluate middle env rest with
        | mk last restResult =>
          cases restResult with
          | val tail => simp [hfirst, hrest] at h
          | err err =>
            simp only [hfirst, hrest, Prod.mk.injEq, Result.err.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact appErr (holApps f rest.reverse) last (by
              rw [evaluate_cons st env first [holApps f rest.reverse]]
              rw [hfirst]
              simp only [ih f middle env last err hrest])

/-- Original `evaluate_Apps_f_err`: when the final expression fails after the
argument list succeeds, the left-nested `Opapp` application fails with the same
state and error.  HOL binds a vacuous `envs1 :α` that its statement never uses;
it is omitted here (vacuous for this statement). -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "evaluate_Apps_f_err"]
theorem evaluate_Apps_f_err {σ : Type} (xs : List AstHOL.Exp) (vs : List Value)
    (st : State σ) (f : AstHOL.Exp) (s1 s2 : State σ) (env : SemEnv Value)
    (error : ErrorResult Value) :
    evaluate st env xs = (s1, .val vs) ∧
      evaluate s1 env [f] = (s2, .err error) →
    evaluate st env [holApps f xs.reverse] = (s2, .err error) := by
  induction xs generalizing f st env s1 s2 vs error with
  | nil =>
    intro ⟨h, hf⟩
    simp only [evaluate, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    simpa [holApps] using hf
  | cons first rest ih =>
    intro ⟨h, hf⟩
    rw [List.reverse_cons, holApps_append]
    simp only [holApps]
    rw [evaluate_cons] at h
    cases hf1 : evaluate st env [first] with
    | mk middle result =>
      cases result with
      | err err => simp [hf1] at h
      | val values =>
        cases hr : evaluate middle env rest with
        | mk last restResult =>
          cases restResult with
          | err err => simp [hf1, hr] at h
          | val tail =>
            simp only [hf1, hr, Prod.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h
            have hX := ih tail middle f last s2 env error ⟨hr, hf⟩
            have hargs :
                evaluate st env [first, holApps f rest.reverse] = (s2, .err error) := by
              rw [evaluate_cons st env first [holApps f rest.reverse], hf1]
              simp only [hX]
            rw [evaluate, List.reverse_cons, List.reverse_singleton, List.cons_append,
              List.nil_append, (fixClockEvaluate st env [first, holApps f rest.reverse] []).1,
              hargs]

@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "evaluate_append"]
theorem evaluate_append {σ : Type} (st : State σ) (env : SemEnv Value)
    (xs ys : List AstHOL.Exp) :
    evaluate st env (xs ++ ys) =
      match evaluate st env xs with
      | (middle, .val values) =>
        match evaluate middle env ys with
        | (next, .val tail) => (next, .val (values ++ tail))
        | (next, .err error) => (next, .err error)
      | (middle, .err error) => (middle, .err error) := by
  induction xs generalizing st with
  | nil =>
    cases h : evaluate st env ys with
    | mk next result =>
      cases result with
      | err error => simp [h, evaluate]
      | val values => simp [h, evaluate]
  | cons first rest ih =>
    conv_lhs => rw [List.cons_append, evaluate_cons]
    conv_rhs => rw [evaluate_cons]
    cases h : evaluate st env [first] with
    | mk middle result =>
      cases result with
      | err error => simp
      | val values =>
        cases h2 : evaluate middle env rest with
        | mk middle' restResult =>
          cases restResult with
          | err error => simp only [ih middle, h2]
          | val values' =>
            cases h3 : evaluate middle' env ys with
            | mk next ysResult =>
              cases ysResult with
              | err error => simp only [ih middle, h2, h3]
              | val tail => simp only [ih middle, h2, h3, List.append_assoc]

end Flapjack.EvaluateProps
