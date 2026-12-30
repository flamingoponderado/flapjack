module

public import Flapjack.Compiler.Inference.Infer.Declaration

@[expose] public section

/-! Source-shaped whole-program inference entry points. -/
namespace Flapjack.Compiler.Inference.Infer.Program
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Declaration
  Flapjack.Translator.Monadic.MonadBase

/-- Flapjack infrastructure: the source initial state with the given identifier
counter and the canonical empty substitution. -/
def initialInferState (nextId : Nat) : InferState :=
  ⟨0, HolFiniteMapExact.holEmpty, nextId⟩

/-- Source-shaped `infertype_prog`: run declaration inference from the initial
state and extend the input environment on success. The signature exposes no
finite-map carrier, so the tag awaits a body-only state qualifier. It also runs
`inferDeclsModel`, which is equal to HOL's definition for well-formed
substitutions only; outside t_wfs HOL leaves t_unify/t_walkstar unspecified and
Lean makes a choice. -/
noncomputable def infertypeProg (ienv : Env) (prog : List AstHOL.Dec) :
    Exc Env (Option Locs × MlString) :=
  match (inferDeclsModel ienv prog (initialInferState startTypeId)).1 with
  | .success newIenv => .success (extendDecIenv newIenv ienv)
  | .failure error => .failure error

/-- Source-shaped `infertype_prog_inc`: run declaration inference from the
given identifier counter and return the updated counter on success. It runs
`inferDeclsModel`, which is equal to HOL's definition for well-formed
substitutions only; outside t_wfs HOL leaves t_unify/t_walkstar unspecified and
Lean makes a choice. -/
noncomputable def infertypeProgInc (input : Env × Nat) (prog : List AstHOL.Dec) :
    Exc (Env × Nat) (Option Locs × MlString) :=
  let (ienv, nextId) := input
  match inferDeclsModel ienv prog (initialInferState nextId) with
  | (result, final) =>
    match result with
    | .success newIenv => .success (extendDecIenv newIenv ienv, final.nextId)
    | .failure error => .failure error

end Flapjack.Compiler.Inference.Infer.Program
