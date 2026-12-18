module

public import Flapjack.SemanticPrimitivesHOL

@[expose] public section

/-! Opening record and Boolean-value laws of `semanticPrimitivesPropsScript`. -/
namespace Flapjack.SemanticPrimitivesProps
open Flapjack.SemanticPrimitivesHOL

/-- Rewriting an environment's value part with its own value part is the identity. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "with_same_v"]
theorem with_same_v {α : Type} (env : SemEnv α) : { env with v := env.v } = env := rfl

/-- Rebuilding an environment from its own parts is the identity. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "unchanged_env"]
theorem unchanged_env {α : Type} (env : SemEnv α) : { v := env.v, c := env.c } = env := rfl

/-- Rewriting the clock with the state's own clock is the identity. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "with_same_clock"]
theorem with_same_clock {σ : Type} (state : State σ) :
    { state with clock := state.clock } = state := rfl

/-- The Boolean value encoding is injective. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "Boolv_11"]
theorem boolValue_eq_iff (left right : Bool) :
    boolValue left = boolValue right ↔ left = right := by
  cases left
  all_goals cases right
  all_goals simp [boolValue]
  all_goals decide

/-- Original `pair_case_eq`: a `pair_CASE` result is a pair projection.  HOL
    declares it `[local]`; `pair_CASE x f` is rendered by `Prod.casesOn` in
    HOL's argument order. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "pair_case_eq"]
theorem pair_case_eq {α β γ : Type} (x : α × β) (f : α → β → γ) (v : γ) :
    Prod.casesOn x f = v ↔ ∃ x1 x2, x = (x1, x2) ∧ f x1 x2 = v := by
  obtain ⟨a, b⟩ := x
  simp only [Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨a, b, ⟨rfl, rfl⟩, h⟩
  · rintro ⟨x1, x2, ⟨h1, h2⟩, hv⟩
    subst h1 h2
    exact hv

/-- Original `pair_lam_lem`: the pattern `let` on a pair, HOL's `[local]`
    companion of `pair_case_eq`. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "pair_lam_lem"]
theorem pair_lam_lem {α β γ : Type} (f : α → β → γ) (v : γ) (z : α × β) :
    (let (x, y) := z; f x y) = v ↔ ∃ x1 x2, z = (x1, x2) ∧ f x1 x2 = v := by
  obtain ⟨a, b⟩ := z
  simp only [Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨a, b, ⟨rfl, rfl⟩, h⟩
  · rintro ⟨x1, x2, ⟨h1, h2⟩, hv⟩
    subst h1 h2
    exact hv

end Flapjack.SemanticPrimitivesProps
