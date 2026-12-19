module

public import Flapjack.SemanticPrimitivesHOL
public import Flapjack.SemanticPrimitivesHOL.Control
public import Flapjack.AstHOL.Syntax

@[expose] public section

/-!
# `smallStepScript` declarations reused by `itree_semantics`

These are the declaration-level and expression-state carriers that
`cakeml/semantics/alt_semantics/itree_semanticsScript.sml` takes from
`smallStepScript.sml`: `exp_val_exn`, the declaration context frames and
`decl_ctxt`, together with `empty_dec_env`, `lift_dec_env` and `collapse_env`.
-/

namespace Flapjack.AltSemantics

open Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL

/-- HOL `Datatype exp_val_exn = Exp exp | Val v | Exn v`
    (`smallStepScript.sml:41`). -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "exp_val_exn" 41]
inductive ExpValExn where
  | exp : AstHOL.Exp → ExpValExn
  | val : Value → ExpValExn
  | exn : Value → ExpValExn

/-- HOL `Datatype decl_ctxt_frame` (`smallStepScript.sml:287-292`): the
    declaration continuation frames. -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "decl_ctxt_frame" 287]
inductive DeclCtxtFrame where
  | cdmod : ModN → SemEnv Value → List Dec → DeclCtxtFrame
  | cdlocalL : SemEnv Value → List Dec → List Dec → DeclCtxtFrame
  | cdlocalG : SemEnv Value → SemEnv Value → List Dec → DeclCtxtFrame

/-- HOL `Type decl_ctxt = decl_ctxt_frame list` (`smallStepScript.sml:294`). -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "decl_ctxt" 294]
abbrev DeclCtxt := List DeclCtxtFrame

/-- HOL `empty_dec_env_def` (`smallStepScript.sml:317-319`): the empty
    declaration environment, polymorphic in the value type as in HOL. -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "empty_dec_env_def" 317]
def emptyDecEnv {α : Type} : SemEnv α :=
  { v := nsEmpty, c := nsEmpty }

/-- HOL `lift_dec_env_def` (`smallStepScript.sml:323-325`), polymorphic in the
    environment value type as in HOL. -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "lift_dec_env_def" 323]
def liftDecEnv {α : Type} (mn : ModN) (env : SemEnv α) : SemEnv α :=
  { v := nsLift mn env.v, c := nsLift mn env.c }

/-- HOL `collapse_env_def` (`smallStepScript.sml:330-341`): collect the
    environment contributed by the declaration continuation stack. -/
@[hol "cakeml/semantics/alt_semantics/smallStepScript.sml" "collapse_env_def" 330]
def collapseEnv (base : SemEnv Value) : DeclCtxt → SemEnv Value
  | [] => base
  | .cdmod _ env _ :: cs => extendDecEnv env (collapseEnv base cs)
  | .cdlocalL lenv _ _ :: cs => extendDecEnv lenv (collapseEnv base cs)
  | .cdlocalG lenv genv _ :: cs =>
      extendDecEnv (extendDecEnv genv lenv) (collapseEnv base cs)

end Flapjack.AltSemantics
