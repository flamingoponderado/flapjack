module

public import Flapjack.AltSemantics.BigSmallEquiv.Decs
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-!
# `bigSmallEquivScript`: declaration-result and empty-context lemmas

Counterpart of the declaration-context helper lemmas of
`cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml`.
-/

namespace Flapjack.AltSemantics

open Flapjack AstHOL SemanticPrimitivesHOL NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

/-- HOL `combine_dec_result_alt`
    (`bigSmallEquivScript.sml:2068-2074`, `[local]`).
    Proof-length note: HOL's proof is 1 line; this port is 4 lines (about 4x),
    because Lean unfolds the two constructors and the environment extension
    separately. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "combine_dec_result_alt" 2068]
theorem combineDecResultAlt {α β : Type} :
    ∀ (env env' : SemEnv Value) (e : ErrorResult β),
      combineDecResult (α := α) env (.val env' : Result (SemEnv Value) α) =
          .val (extendDecEnv env' env) ∧
        combineDecResult (α := β) env (.err e) = .err e := by
  intro env env' e
  constructor
  · simp [combineDecResult, extendDecEnv]
  · rfl

/-- HOL `evaluate_state_no_ctxt_alt`
    (`bigSmallEquivScript.sml:2075-2082`, `[local]`).
    Proof-length note: HOL's proof is 2 lines; this port is 11 lines (about
    5.5x), because Lean cases the state and continuation constructors
    explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_state_no_ctxt_alt" 2075]
theorem evaluateStateNoCtxtAlt {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
      (r : State σ × Result Value Value),
      EvaluateState ck (env, s, .exp e, []) r ↔
        ∃ clk : Nat, BigStepEvaluate ck env { s with clock := clk } e r := by
  intro ck env s e r
  rcases r with ⟨st, res⟩
  constructor
  · intro h
    cases h with
    | exp env' s' st' clk e' c res' bv heval hctxts =>
        cases hctxts with
        | nil => exact ⟨clk, heval⟩
  · rintro ⟨clk, heval⟩
    exact EvaluateState.exp ck env s st clk e [] res (st, res) heval
      (EvaluateCtxts.nil ck st res)

/-- HOL `evaluate_state_val_no_ctxt_alt`
    (`bigSmallEquivScript.sml:2083-2089`, `[local]`).
    Proof-length note: HOL's proof is 1 line; this port is 13 lines (about
    13x), because Lean cases the value-state and empty-continuation
    constructors explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_state_val_no_ctxt_alt" 2083]
theorem evaluateStateValNoCtxtAlt {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : Value)
      (r : State σ × Result Value Value),
      EvaluateState ck (env, s, .val e, []) r ↔
        ∃ clk : Nat, r = ({ s with clock := clk }, .val e) := by
  intro ck env s e r
  rcases r with ⟨st, res⟩
  constructor
  · intro h
    cases h with
    | val env' s' clk e' c bv hctxts =>
        cases hctxts with
        | nil => exact ⟨clk, rfl⟩
  · rintro ⟨clk, h⟩
    cases h
    exact EvaluateState.val ck env s clk e []
      ({ s with clock := clk }, .val e)
      (EvaluateCtxts.nil ck { s with clock := clk } (.val e))

/-- HOL `evaluate_dec_ctxts_Rerr`
    (`bigSmallEquivScript.sml:2090-2095`, `[simp]`).
    Proof-length note: HOL's proof is 1 line; this port is 9 lines (about 9x),
    because Lean cases the empty and error continuation constructors explicitly.
    -/
@[simp, hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_dec_ctxts_Rerr" 2090]
theorem evaluateDecCtxtsRerr {σ : Type} :
    ∀ (ck : Bool) (benv : SemEnv Value) (s : State σ) (dcs : DeclCtxt)
      (err : ErrorResult Value) (r : State σ × Result (SemEnv Value) Value),
      EvaluateDecCtxts ck benv s dcs (.err err) r ↔ r = (s, .err err) := by
  intro ck benv s dcs err r
  constructor
  · intro h
    cases h with
    | nil => rfl
    | err => rfl
  · intro hr
    subst r
    exact EvaluateDecCtxts.err ck benv s dcs err

/-- HOL `combine_dec_result_simps`
    (`bigSmallEquivScript.sml:2096-2105`, `[simp]`).
    Proof-length note: HOL's proof is 2 lines; this port is 31 lines (about
    15.5x), because Lean separates the value and error cases and proves each
    direction of the two error equalities explicitly. -/
@[simp, hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "combine_dec_result_simps" 2096]
theorem combineDecResultSimps {α : Type} :
    ∀ (r : Result (SemEnv Value) α) (env : SemEnv Value)
      (err : ErrorResult α),
      combineDecResult emptyDecEnv r = r ∧
      (combineDecResult env r = (.err err : Result (SemEnv Value) α) ↔
        r = .err err) ∧
      ((.err err : Result (SemEnv Value) α) = combineDecResult env r ↔
        r = .err err) ∧
      combineDecResult env (.err err) = .err err := by
  intro r env err
  cases r with
  | val env' =>
      constructor
      · have h := extendDecEnvEmptyDecEnv.1 env'
        simpa [combineDecResult, extendDecEnv, emptyDecEnv] using h
      · constructor
        · constructor
          · intro h
            cases h
          · intro h
            cases h
        · constructor
          · constructor
            · intro h
              cases h
            · intro h
              cases h
          · rfl
  | err err' =>
      constructor
      · rfl
      · constructor
        · simp [combineDecResult]
        · constructor
          · constructor
            · intro h
              exact h.symm
            · intro h
              exact h.symm
          · rfl

end Flapjack.AltSemantics
