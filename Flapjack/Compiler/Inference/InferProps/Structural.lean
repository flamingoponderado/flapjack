module

public import Flapjack.Compiler.Inference.Infer.Expression
public import Flapjack.Compiler.Inference.Infer.Constraint
public import Flapjack.Translator.Monadic.MonadBase

@[expose] public section

/-! Simple structural properties of source inference. -/
namespace Flapjack.Compiler.Inference.InferProps.Structural
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Translator.Monadic.MonadBase

/-- Original `infer_funs_length`: successful inference of a mutually recursive
function list produces one type per function.
The underlying inference model definitions are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_funs_length"]
theorem inferFunsLength (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
    (funs : List (VarN × VarN × Flapjack.AstHOL.Exp)) (ts : List InferT)
    (st1 st2 : InferState)
    (h : inferFunsModel l ienv funs st1 = (.success ts, st2)) :
    funs.length = ts.length := by
  induction funs generalizing ts st1 st2 with
  | nil =>
    simp only [inferFunsModel] at h
    cases h
    rfl
  | cons entry rest ih =>
    rcases entry with ⟨f, x, e⟩
    simp only [inferFunsModel] at h
    rw [bindSuccess] at h
    rcases h with ⟨uvar, st', _, hrest⟩
    rw [bindSuccess] at hrest
    rcases hrest with ⟨t, st'', _, hrest⟩
    rw [bindSuccess] at hrest
    rcases hrest with ⟨ts', st''', hfuns, hret⟩
    cases hret
    simp only [List.length_cons]
    have hlen := ih ts' st'' st2 hfuns
    simp [hlen]

end Flapjack.Compiler.Inference.InferProps.Structural
