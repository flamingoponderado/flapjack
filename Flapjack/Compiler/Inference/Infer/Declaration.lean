module

public import Flapjack.AstHOL.Syntax
public import Flapjack.Compiler.Inference.Infer.Generalise
public import Flapjack.Compiler.Inference.Infer.Expression
public import Flapjack.Compiler.Inference.Infer.Duplicates
public import Flapjack.Compiler.Inference.Infer.TypeDefinitions

@[expose] public section

/-! Source-shaped declaration inference. -/
namespace Flapjack.Compiler.Inference.Infer.Declaration
open Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString Flapjack.Misc.Location
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.Infer.TypeDefinitions
  Flapjack.Compiler.Inference.Infer.Generalise
  Flapjack.Translator.Monadic.MonadBase

/-- Re-exported canonical codec witness for the `InferState.subst` field used
by declaration inference. -/
theorem holFmapAsFiniteSupportWitness :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

mutual
/-- Original `infer_d_def` declaration clauses: infer one declaration in the
source inference monad.
Clause by clause this is HOL's definition. It equals HOL's for well-formed
substitutions only: outside `t_wfs` HOL leaves `t_unify`/`t_walkstar`
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferScript.sml" "infer_d_def"
  (fmap_as_finite_support := [subst]) (equal_on_wfs_substitutions)]
noncomputable def inferDeclModel (ienv : Env) :
    Dec → M InferState Env (Option Locs × MlString)
  | .dlet locs p e =>
    let l : LocErrInfo := ⟨some locs, ienv.infT⟩
    bind (initState (ε := Option Locs × MlString)) (fun () =>
      bind (getNextUvar (ε := Option Locs × MlString)) (fun n =>
        bind (inferExpModel l ienv e) (fun t1 =>
          bind (inferPatternModel l ienv p) (fun (t2, bindings) =>
            ignoreBind (checkDups l (fun name => MlString.concat
                [ofString "Duplicate variable ", name,
                  ofString " in the left-hand side of a definition"])
                (bindings.map Prod.fst))
              (bind (addConstraintModel l t1 t2) (fun () =>
                bind (applySubstList (error := Option Locs × MlString)
                    (bindings.map Prod.snd)) (fun ts =>
                  let result := generaliseListMap n 0 HolFiniteMapExact.holEmpty ts
                  let numTvs := result.1
                  let ts' := result.2.2
                  ignoreBind (guard (decide (numTvs = 0 ∨ isValue e = true)) l
                      (ofString "Value restriction violated"))
                    (ret ⟨alistToNs (List.zip (bindings.map Prod.fst)
                        (ts'.map (fun t => (numTvs, t)))), nsEmpty, nsEmpty⟩))))))))
  | .dletrec locs funs =>
    let l : LocErrInfo := ⟨some locs, ienv.infT⟩
    ignoreBind (checkDups l (fun n => MlString.concat [ofString "Duplicate function name ",
        n, ofString " a mutually recursive function definition"])
        (funs.map (fun entry => entry.1)))
      (bind (initState (ε := Option Locs × MlString)) (fun () =>
        bind (getNextUvar (ε := Option Locs × MlString)) (fun next =>
          bind (HOLState.freshUvars funs.length) (fun uvars =>
            bind (ret (nsAppend (alistToNs (List.zipWith
                (fun entry uvar => (entry.1, (0, uvar))) funs uvars)) ienv.infV))
              (fun env' =>
                bind (inferFunsModel l { ienv with infV := env' } funs) (fun funsTs =>
                  bind (addConstraintsModel l uvars funsTs) (fun () =>
                    bind (applySubstList (error := Option Locs × MlString) uvars)
                      (fun ts =>
                        let result := generaliseListMap next 0 HolFiniteMapExact.holEmpty ts
                        let numGen := result.1
                        let ts' := result.2.2
                        ret ⟨alistToNs (List.zipWith
                            (fun entry t => (entry.1, (numGen, t))) funs ts'),
                          nsEmpty, nsEmpty⟩))))))))
  | .dtype locs tdefs =>
    let l : LocErrInfo := ⟨some locs, ienv.infT⟩
    bind (HOLState.freshIds tdefs.length) (fun tids =>
      bind (ret (alistToNs (List.zipWith
          (fun (entry : List MlString × MlString × List (MlString × List AstT))
              (id : Nat) =>
            (entry.2.1, (entry.1, .app (entry.1.map SemanticT.var) id))) tdefs tids)))
        (fun ienvT1 =>
          bind (ret (nsAppend ienvT1 ienv.infT)) (fun ienvT2 =>
            ignoreBind (checkTypeDefinition l ienvT2 tdefs)
              (ret ⟨nsEmpty, buildCtorTenv ienvT2 tdefs tids, ienvT1⟩))))
  | .dtabbrev locs tvs tn t =>
    let l : LocErrInfo := ⟨some locs, ienv.infT⟩
    ignoreBind (checkDups l (fun n => MlString.concat
        [ofString "Duplicate type variable bindings for ", n,
          ofString " in type abbreviation ", tn]) tvs)
      (bind (typeNameCheckSubst l (fun tv => MlString.concat
          [ofString "Unbound type variable ", tv,
            ofString " in type abbreviation ", tn]) ienv.infT tvs t) (fun t' =>
        ret ⟨nsEmpty, nsEmpty, nsSing tn (tvs, t')⟩))
  | .dexn locs cn ts =>
    let l : LocErrInfo := ⟨some locs, ienv.infT⟩
    bind (typeNameCheckSubstList l (fun tv => MlString.concat
        [ofString "Type variable ", tv, ofString " found in declaration of exception ",
          cn, ofString ". Type variables are not allowed in exception declarations."])
        ienv.infT [] ts) (fun ts' =>
      ret ⟨nsEmpty, nsSing cn ([], ts', TexnNum), nsEmpty⟩)
  | .denv _n =>
    let l : LocErrInfo := ⟨none, ienv.infT⟩
    failwith l (ofString "Env declaration (Denv) is not supported.")
  | .dmod mn ds => bind (inferDeclsModel ienv ds) (fun ienv' =>
      ret (liftIenv mn ienv'))
  | .dlocal lds ds => bind (inferDeclsModel ienv lds) (fun ienv' =>
      inferDeclsModel (extendDecIenv ienv' ienv) ds)
termination_by dec => sizeOf dec

/-- Original `infer_d_def` list clause: infer declarations left to right and
thread the extended environment in source order.
Clause by clause this is HOL's definition. It equals HOL's for well-formed
substitutions only: outside `t_wfs` HOL leaves `t_unify`/`t_walkstar`
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferScript.sml" "infer_d_def"
  (fmap_as_finite_support := [subst]) (equal_on_wfs_substitutions)]
noncomputable def inferDeclsModel (ienv : Env) :
    List Dec → M InferState Env (Option Locs × MlString)
  | [] => ret emptyEnv
  | d :: ds => bind (inferDeclModel ienv d) (fun ienv' =>
      bind (inferDeclsModel (extendDecIenv ienv' ienv) ds) (fun ienv'' =>
        ret (extendDecIenv ienv'' ienv')))
termination_by ds => sizeOf ds
end

end Flapjack.Compiler.Inference.Infer.Declaration
