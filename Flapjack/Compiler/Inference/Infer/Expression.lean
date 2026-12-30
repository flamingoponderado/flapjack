module

public import Flapjack.AstHOL.Syntax
public import Flapjack.Compiler.Inference.Infer.Constraint
public import Flapjack.Compiler.Inference.Infer.Pattern
public import Flapjack.Compiler.Inference.Infer.Primitive
public import Flapjack.Compiler.Inference.Infer.TypeNameCheck
public import Flapjack.Compiler.Inference.Infer.Duplicates

@[expose] public section

/-! Source-shaped expression inference. -/
namespace Flapjack.Compiler.Inference.Infer.Expression
open Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString Flapjack.Misc.Location
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.Primitive
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.Compiler.Inference.InferTDisplay
  Flapjack.Translator.Monadic.MonadBase

/-- Re-exported canonical codec witness for the `InferState.subst` field used
by expression inference. -/
theorem holFmapAsFiniteSupportWitness :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

mutual
/-- Original `infer_e_def` expression clauses: infer an expression's type in
the source inference monad.
Clause by clause this is HOL's definition. It equals HOL's for well-formed
substitutions only: outside `t_wfs` HOL leaves `t_unify`/`t_walkstar`
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferScript.sml" "infer_e_def"
  (fmap_as_finite_support := [subst]) (equal_on_wfs_substitutions)]
noncomputable def inferExpModel (l : LocErrInfo) (env : Env) :
    AstHOL.Exp → M InferState InferT (Option Locs × MlString)
  | .raise e => bind (inferExpModel l env e) (fun t2 =>
      bind (addConstraintModel l t2 (.app [] 3)) (fun () =>
        bind HOLState.freshUvar (fun t1 => ret t1)))
  | .handle e pes =>
    if pes = [] then failwith l (ofString "No patterns in handle")
    else bind (inferExpModel l env e) (fun t1 =>
      bind (inferPesModel l env pes (.app [] 3) t1) (fun () => ret t1))
  | .lit (.intLit _) => ret (.app [] 5)
  | .lit (.char _) => ret (.app [] 2)
  | .lit (.strLit _) => ret (.app [] 8)
  | .lit (.word8 _) => ret (.app [] 12)
  | .lit (.word64 _) => ret (.app [] 11)
  | .lit (.float64 _) => ret (.app [] 14)
  | .var id => bind (lookupStEx l (ofString "variable") id env.infV) (fun (tvs, t) =>
      bind (HOLState.freshUvars tvs) (fun uvs =>
        ret (inferDeBruijnSubst uvs t)))
  | .con none es => bind (inferExpListModel l env es) (fun ts =>
      ret (.app ts 9))
  | .con (some cn) es =>
    bind (lookupStEx l (ofString "constructor") cn env.infC) (fun (tvs, expected, tid) =>
      bind (inferExpListModel l env es) (fun actual =>
        bind (HOLState.freshUvars tvs.length) (fun fresh =>
          ignoreBind (guard (decide (actual.length = expected.length)) l
            (MlString.concat [ofString "Constructor ", idToString cn,
              ofString " given ", .implode (Flapjack.holNumToDecString actual.length),
              ofString " arguments, but expected ",
              .implode (Flapjack.holNumToDecString expected.length)]))
            (ignoreBind
              (addConstraintsModel l actual (expected.map (inferTypeSubst (tvs.zip fresh))))
              (ret (.app fresh tid))))))
  | .fn x e => bind HOLState.freshUvar (fun t1 =>
      bind (inferExpModel l { env with infV := nsBind x (0, t1) env.infV } e) (fun t2 =>
        ret (.app [t1, t2] 4)))
  | .app op es => bind (inferExpListModel l env es) (fun ts =>
      bind (constrainOpModel l op ts) (fun t => ret t))
  | .log _ e1 e2 => bind (inferExpModel l env e1) (fun t1 =>
      bind (inferExpModel l env e2) (fun t2 =>
        ignoreBind (addConstraintModel l t1 (.app [] 1))
          (ignoreBind (addConstraintModel l t2 (.app [] 1)) (ret (.app [] 1)))))
  | .if_ e1 e2 e3 => bind (inferExpModel l env e1) (fun t1 =>
      ignoreBind (addConstraintModel l t1 (.app [] 1))
        (bind (inferExpModel l env e2) (fun t2 =>
          bind (inferExpModel l env e3) (fun t3 =>
            ignoreBind (addConstraintModel l t2 t3) (ret t2)))))
  | .mat e pes =>
    if pes = [] then failwith l (ofString "No patterns in case")
    else bind (inferExpModel l env e) (fun t1 =>
      bind HOLState.freshUvar (fun t2 =>
        bind (inferPesModel l env pes t1 t2) (fun () => ret t2)))
  | .let_ x e1 e2 => bind (inferExpModel l env e1) (fun t1 =>
      bind (inferExpModel l { env with infV := nsOptBind x (0, t1) env.infV } e2)
        (fun t2 => ret t2))
  | .letrec funs e =>
    ignoreBind (checkDups l (fun n => MlString.concat [ofString "Duplicate function name ",
        n, ofString " in mutually recursive function definition"]) (funs.map Prod.fst))
      (bind (HOLState.freshUvars funs.length) (fun uvars =>
        bind (ret (nsAppend (alistToNs (List.zipWith
            (fun entry uvar => (entry.1, (0, uvar))) funs uvars)) env.infV))
          (fun env' =>
            bind (inferFunsModel l { env with infV := env' } funs) (fun funsTs =>
              ignoreBind (addConstraintsModel l uvars funsTs)
                (bind (inferExpModel l { env with infV := env' } e) (fun t => ret t))))))
  | .tannot e t => bind (inferExpModel l env e) (fun t' =>
      bind (typeNameCheckSubst l (fun tv => MlString.concat [ofString "Type variable ", tv,
          ofString " found in type annotation. ",
          ofString "Type variables are not supported in type annotations."])
          env.infT [] t) (fun t'' =>
        ignoreBind (addConstraintModel l t' (inferTypeSubst [] t'')) (ret t')))
  | .lannot e newLoc =>
    inferExpModel { l with loc := some newLoc } env e
termination_by e => sizeOf e

/-- Original `infer_e_def` list clause: infer expressions left to right.
Clause by clause this is HOL's definition. It equals HOL's for well-formed
substitutions only: outside `t_wfs` HOL leaves `t_unify`/`t_walkstar`
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferScript.sml" "infer_e_def"
  (fmap_as_finite_support := [subst]) (equal_on_wfs_substitutions)]
noncomputable def inferExpListModel (l : LocErrInfo) (env : Env) :
    List AstHOL.Exp → M InferState (List InferT) (Option Locs × MlString)
  | [] => ret []
  | e :: es => bind (inferExpModel l env e) (fun t =>
      bind (inferExpListModel l env es) (fun ts => ret (t :: ts)))
termination_by es => sizeOf es

/-- Original `infer_e_def` pattern-expression clause list for handle and match.
Clause by clause this is HOL's definition. It equals HOL's for well-formed
substitutions only: outside `t_wfs` HOL leaves `t_unify`/`t_walkstar`
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferScript.sml" "infer_e_def"
  (fmap_as_finite_support := [subst]) (equal_on_wfs_substitutions)]
noncomputable def inferPesModel (l : LocErrInfo) (env : Env) :
    List (AstHOL.Pat × AstHOL.Exp) → InferT → InferT →
      M InferState Unit (Option Locs × MlString)
  | [], _t1, _t2 => ret ()
  | (p, e) :: pes, t1, t2 =>
    bind (inferPatternModel l env p) (fun (t1', bindings) =>
      ignoreBind (checkDups l (fun n => MlString.concat [ofString "Duplicate variable ",
          n, ofString " in pattern"]) (bindings.map Prod.fst))
        (bind (addConstraintModel l t1 t1') (fun () =>
          bind (inferExpModel l { env with infV := nsAppend (alistToNs (bindings.map
              (fun entry => (entry.1, (0, entry.2))))) env.infV } e) (fun t2' =>
            bind (addConstraintModel l t2 t2') (fun () =>
              bind (inferPesModel l env pes t1 t2) (fun () => ret ()))))))
termination_by pes => sizeOf pes

/-- Original `infer_e_def` clause list for mutually recursive functions.
Clause by clause this is HOL's definition. It equals HOL's for well-formed
substitutions only: outside `t_wfs` HOL leaves `t_unify`/`t_walkstar`
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferScript.sml" "infer_e_def"
  (fmap_as_finite_support := [subst]) (equal_on_wfs_substitutions)]
noncomputable def inferFunsModel (l : LocErrInfo) (env : Env) :
    List (VarN × VarN × AstHOL.Exp) →
      M InferState (List InferT) (Option Locs × MlString)
  | [] => ret []
  | (_f, x, e) :: funs => bind HOLState.freshUvar (fun uvar =>
      bind (inferExpModel l { env with infV := nsBind x (0, uvar) env.infV } e)
        (fun t =>
          bind (inferFunsModel l env funs) (fun ts =>
            ret (.app [uvar, t] 4 :: ts))))
termination_by funs => sizeOf funs
end

end Flapjack.Compiler.Inference.Infer.Expression
