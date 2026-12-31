module

public import Flapjack.Compiler.Inference.Infer.Expression
public import Flapjack.Compiler.Inference.InferProps.InfTidsYields
public import Flapjack.Compiler.Inference.InferProps.InfTidsConstrain
public import Flapjack.Compiler.Inference.InferProps.InfTidsInferP

@[expose] public section

/-! Identifier-set preservation for expression inference. -/

namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.Basis.Pure.MlString
  Flapjack.NamespaceHOL Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.Compiler.Inference.InferTDisplay
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.InferProps.ConstrainOpSuccess
  Flapjack.Compiler.Inference.Unify
  Flapjack.Translator.Monadic.MonadBase

/-- The canonical state codec roundtrip, re-exported from the carrier module. -/
private theorem holFmapAsFiniteSupportWitness :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

private theorem mem_zipWith_pair {α β γ : Type} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β) {z : γ}, z ∈ xs.zipWith f ys →
      ∃ x y, x ∈ xs ∧ y ∈ ys ∧ f x y = z := by
  intro xs
  induction xs with
  | nil =>
    intro ys z hz
    simp [List.zipWith] at hz
  | cons x xs ih =>
    intro ys z hz
    cases ys with
    | nil => simp [List.zipWith] at hz
    | cons y ys =>
      simp only [List.zipWith, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨x, y, by simp, by simp, rfl⟩
      · obtain ⟨x', y', hx', hy', hf⟩ := ih ys hz
        exact ⟨x', y', by simp [hx'], by simp [hy'], hf⟩

private theorem bindingsMapSubset {tids : Nat → Prop}
    (bindings : PatternBindings)
    (hbind : ∀ e ∈ bindings, infSetTidsSubset tids e.2) :
    ∀ entry ∈ bindings.map (fun e => (e.1, (0, e.2))),
      infSetTidsSubset tids entry.2.2 := by
  intro entry he
  rcases List.mem_map.mp he with ⟨orig, horig, rfl⟩
  exact hbind orig horig

mutual
/-- The identifier-set walk for source expression inference. -/
private theorem yieldsInferExpModelSetTids (tids : Nat → Prop)
    (l : LocErrInfo) (cenv : Infer.Env) (e : Flapjack.AstHOL.Exp) :
    YieldsT tids (primTids true tids ∧ infSetTidsIenv tids cenv)
      (inferExpModel l cenv e) (fun t => infSetTidsSubset tids t) := by
  cases e with
  | raise e =>
    simp only [inferExpModel]
    apply yieldsTBind
    · exact yieldsInferExpModelSetTids tids l cenv e
    · intro t2
      apply yieldsTBind
      · apply yieldsTAddConstraintModel (Post := fun _ => True)
        · intro h
          exact h.2
        · intro h
          exact primTidsAppSubset h.1.1 (by decide)
        · intro _
          trivial
      · intro _
        apply yieldsTBind
        · exact yieldsTFreshUvar (Post := fun t => infSetTidsSubset tids t)
            (fun s _ => infSetTidsSubsetUvar tids s.nextUvar)
        · intro t1
          apply yieldsTRet
          intro h
          exact h.2
  | handle e pes =>
    by_cases hpes : pes = []
    · simp only [inferExpModel, hpes, ite_true]
      exact yieldsTFailwith l (ofString "No patterns in handle")
    · simp only [inferExpModel, hpes, ite_false]
      apply yieldsTBind
      · exact yieldsInferExpModelSetTids tids l cenv e
      · intro t1
        apply yieldsTBind
        · apply yieldsTWeakenPre
            (yieldsInferPesModelSetTids tids l cenv pes (.app [] 3) t1)
          intro h
          exact ⟨⟨h.1, primTidsAppSubset h.1.1 (by decide)⟩, h.2⟩
        · intro _
          apply yieldsTRet
          intro h
          exact h.1.2
  | lit lit =>
    cases lit with
    | intLit _ =>
      simp only [inferExpModel]
      apply yieldsTRet
      intro h
      exact primTidsAppSubset h.1 (by decide)
    | char _ =>
      simp only [inferExpModel]
      apply yieldsTRet
      intro h
      exact primTidsAppSubset h.1 (by decide)
    | strLit _ =>
      simp only [inferExpModel]
      apply yieldsTRet
      intro h
      exact primTidsAppSubset h.1 (by decide)
    | word8 _ =>
      simp only [inferExpModel]
      apply yieldsTRet
      intro h
      exact primTidsAppSubset h.1 (by decide)
    | word64 _ =>
      simp only [inferExpModel]
      apply yieldsTRet
      intro h
      exact primTidsAppSubset h.1 (by decide)
    | float64 _ =>
      simp only [inferExpModel]
      apply yieldsTRet
      intro h
      exact primTidsAppSubset h.1 (by decide)
  | var id =>
    simp only [inferExpModel]
    apply yieldsTBind (Post1 := fun v => infSetTidsSubset tids v.2)
    · apply yieldsTLookupStEx
      intro v hpre hlook
      exact infSetTidsIenvLookupV hpre.2 hlook
    · intro v
      rcases v with ⟨tvs, t⟩
      apply yieldsTBind
      · exact yieldsTFreshUvarsSubset tvs
      · intro uvs
        apply yieldsTRet
        intro h
        exact inferDeBruijnSubstSubsetOf uvs t h.2 h.1.2
  | con cn es =>
    cases cn with
    | none =>
      simp only [inferExpModel]
      apply yieldsTBind
      · exact yieldsInferExpListModelSetTids tids l cenv es
      · intro ts
        apply yieldsTRet
        intro h
        rw [infSetTidsSubsetApp]
        exact ⟨primTidsOfMem h.1.1 (by decide), h.2⟩
    | some name =>
      simp only [inferExpModel]
      apply yieldsTBind (Post1 := fun v =>
        (∀ t ∈ v.2.1, infSetTidsSubset tids (unconvertT t)) ∧ tids v.2.2)
      · apply yieldsTLookupStEx
        intro v hpre hlook
        have hl := infSetTidsIenvLookupC hpre.2 hlook
        exact ⟨hl.1, hl.2⟩
      · intro v
        rcases v with ⟨tvs, expected, tid⟩
        apply yieldsTBind
        · exact yieldsTWeakenPre (yieldsInferExpListModelSetTids tids l cenv es)
            (fun h => h.1)
        · intro actual
          apply yieldsTBind
          · exact yieldsTFreshUvarsSubset tvs.length
          · intro fresh
            apply yieldsTIgnoreBind
            · exact yieldsTGuard (decide (actual.length = expected.length)) l
                (MlString.concat [ofString "Constructor ", idToString name,
                  ofString " given ", .implode (Flapjack.holNumToDecString actual.length),
                  ofString " arguments, but expected ",
                  .implode (Flapjack.holNumToDecString expected.length)])
                (fun _ _ => trivial)
            · apply yieldsTIgnoreBind
              · apply yieldsTAddConstraintsModel
                  (ts1 := actual) (ts2 := expected.map (inferTypeSubst (tvs.zip fresh)))
                · intro h
                  exact h.1.2
                · intro h
                  exact typeSubstListSubsetOf (tvs.zip fresh) expected
                    (fun p hp => h.2 p.2 (List.of_mem_zip hp).2)
                    (fun t ht => h.1.1.2.1 t ht)
                · intro _
                  trivial
              · apply yieldsTRet
                intro h
                rw [infSetTidsSubsetApp]
                exact ⟨h.1.1.2.2, h.2⟩
  | fn x e =>
    simp only [inferExpModel]
    apply yieldsTBind
    · exact yieldsTFreshUvar (Post := fun t => infSetTidsSubset tids t)
        (fun s _ => infSetTidsSubsetUvar tids s.nextUvar)
    · intro t1
      apply yieldsTBind
      · apply yieldsTWeakenPre
          (yieldsInferExpModelSetTids tids l
            { cenv with infV := nsBind x (0, t1) cenv.infV } e)
        intro h
        exact ⟨h.1.1, infSetTidsIenvBindV h.1.2 x (0, t1) h.2⟩
      · intro t2
        apply yieldsTRet
        intro h
        rw [infSetTidsSubsetApp]
        refine ⟨primTidsOfMem h.1.1.1 (by decide), ?_⟩
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact h.1.2
        · exact h.2
  | app op es =>
    simp only [inferExpModel]
    apply yieldsTBind
    · exact yieldsInferExpListModelSetTids tids l cenv es
    · intro ts
      apply yieldsTBind
      · apply yieldsTConstrainOpModel l op ts
        intro h
        exact ⟨h.1.1, h.2⟩
      · intro t
        apply yieldsTRet
        intro h
        exact h.2
  | log _ e1 e2 =>
    simp only [inferExpModel]
    apply yieldsTBind
    · exact yieldsInferExpModelSetTids tids l cenv e1
    · intro t1
      apply yieldsTBind
      · apply yieldsTWeakenPre (yieldsInferExpModelSetTids tids l cenv e2)
        intro h
        exact h.1
      · intro t2
        apply yieldsTIgnoreBind
        · apply yieldsTAddConstraintModel (Post := fun _ => True)
          · intro h
            exact h.1.2
          · intro h
            exact primTidsAppSubset h.1.1.1 (by decide)
          · intro _
            trivial
        · apply yieldsTIgnoreBind
          · apply yieldsTAddConstraintModel (Post := fun _ => True)
            · intro h
              exact h.2
            · intro h
              exact primTidsAppSubset h.1.1.1 (by decide)
            · intro _
              trivial
          · apply yieldsTRet
            intro h
            exact primTidsAppSubset h.1.1.1 (by decide)
  | if_ e1 e2 e3 =>
    simp only [inferExpModel]
    apply yieldsTBind
    · exact yieldsInferExpModelSetTids tids l cenv e1
    · intro t1
      apply yieldsTIgnoreBind
      · apply yieldsTAddConstraintModel (Post := fun _ => True)
        · intro h
          exact h.2
        · intro h
          exact primTidsAppSubset h.1.1 (by decide)
        · intro _
          trivial
      · apply yieldsTBind
        · apply yieldsTWeakenPre (yieldsInferExpModelSetTids tids l cenv e2)
          intro h
          exact h.1
        · intro t2
          apply yieldsTBind
          · apply yieldsTWeakenPre (yieldsInferExpModelSetTids tids l cenv e3)
            intro h
            exact h.1.1
          · intro t3
            apply yieldsTIgnoreBind
            · apply yieldsTAddConstraintModel (Post := fun _ => True)
              · intro h
                exact h.1.2
              · intro h
                exact h.2
              · intro _
                trivial
            · apply yieldsTRet
              intro h
              exact h.1.2
  | mat e pes =>
    by_cases hpes : pes = []
    · simp only [inferExpModel, hpes, ite_true]
      exact yieldsTFailwith l (ofString "No patterns in case")
    · simp only [inferExpModel, hpes, ite_false]
      apply yieldsTBind
      · exact yieldsInferExpModelSetTids tids l cenv e
      · intro t1
        apply yieldsTBind
        · exact yieldsTFreshUvar (Post := fun t => infSetTidsSubset tids t)
            (fun s _ => infSetTidsSubsetUvar tids s.nextUvar)
        · intro t2
          apply yieldsTBind
          · exact yieldsInferPesModelSetTids tids l cenv pes t1 t2
          · intro _
            apply yieldsTRet
            intro h
            exact h.1.2
  | let_ x e1 e2 =>
    simp only [inferExpModel]
    apply yieldsTBind
    · exact yieldsInferExpModelSetTids tids l cenv e1
    · intro t1
      apply yieldsTBind
      · apply yieldsTWeakenPre
          (yieldsInferExpModelSetTids tids l
            { cenv with infV := nsOptBind x (0, t1) cenv.infV } e2)
        intro h
        exact ⟨h.1.1, infSetTidsIenvOptBindV h.1.2 x (0, t1) h.2⟩
      · intro t2
        apply yieldsTRet
        intro h
        exact h.2
  | letrec funs e =>
    simp only [inferExpModel]
    apply yieldsTIgnoreBind
    · exact yieldsTCheckDups l (fun n => MlString.concat
        [ofString "Duplicate function name ", n,
          ofString " in mutually recursive function definition"])
        (funs.map Prod.fst)
    · apply yieldsTBind
      · exact yieldsTFreshUvarsSubset funs.length
      · intro uvars
        apply yieldsTRetBind (v := nsAppend (alistToNs (List.zipWith
          (fun entry uvar => (entry.1, (0, uvar))) funs uvars)) cenv.infV)
        apply yieldsTBind
        · let lzip := List.zipWith (fun entry uvar => (entry.1, (0, uvar)))
            funs uvars
          let env1 := { cenv with infV := nsAppend (alistToNs lzip) cenv.infV }
          apply yieldsTWeakenPre (yieldsInferFunsModelSetTids tids l env1 funs)
          intro h
          have hprim : primTids true tids := h.1.1
          have hienv : infSetTidsIenv tids cenv := h.1.2
          have huvars : ∀ t ∈ uvars, infSetTidsSubset tids t := h.2
          have hl : ∀ entry ∈ lzip, infSetTidsSubset tids entry.2.2 := by
            intro entry hentry
            obtain ⟨fn, uvar, _, huvar, rfl⟩ := mem_zipWith_pair _ funs uvars hentry
            exact huvars uvar huvar
          exact ⟨hprim, infSetTidsIenvAlistV hienv lzip hl⟩
        · intro funsTs
          apply yieldsTIgnoreBind
          · apply yieldsTAddConstraintsModel (Post := fun _ => True)
            · intro h
              exact h.1.2
            · intro h
              exact h.2
            · intro _
              trivial
          · apply yieldsTBind
            · let lzip := List.zipWith (fun entry uvar => (entry.1, (0, uvar)))
                funs uvars
              let env1 := { cenv with infV := nsAppend (alistToNs lzip) cenv.infV }
              apply yieldsTWeakenPre (yieldsInferExpModelSetTids tids l env1 e)
              intro h
              have hprim : primTids true tids := h.1.1.1
              have hienv : infSetTidsIenv tids cenv := h.1.1.2
              have huvars : ∀ t ∈ uvars, infSetTidsSubset tids t := h.1.2
              have hl : ∀ entry ∈ lzip, infSetTidsSubset tids entry.2.2 := by
                intro entry hentry
                obtain ⟨fn, uvar, _, huvar, rfl⟩ :=
                  mem_zipWith_pair _ funs uvars hentry
                exact huvars uvar huvar
              exact ⟨hprim, infSetTidsIenvAlistV hienv lzip hl⟩
            · intro t
              apply yieldsTRet
              intro h
              exact h.2
  | tannot e t =>
    simp only [inferExpModel]
    apply yieldsTBind
    · exact yieldsInferExpModelSetTids tids l cenv e
    · intro t1
      apply yieldsTBind
      · apply yieldsTTypeNameCheckSubst l (fun tv => MlString.concat
          [ofString "Type variable ", tv,
            ofString " found in type annotation. ",
            ofString "Type variables are not supported in type annotations."])
          cenv [] t (fun h => h.1)
      · intro t2
        apply yieldsTIgnoreBind
        · apply yieldsTAddConstraintModel (Post := fun _ => True)
          · intro h
            exact h.1.2
          · intro h
            exact h.2
          · intro _
            trivial
        · apply yieldsTRet
          intro h
          exact h.1.2
  | lannot e newLoc =>
    simp only [inferExpModel]
    exact yieldsInferExpModelSetTids tids { l with loc := some newLoc } cenv e
termination_by sizeOf e

/-- The identifier-set walk for source expression lists. -/
private theorem yieldsInferExpListModelSetTids (tids : Nat → Prop)
    (l : LocErrInfo) (cenv : Infer.Env) (es : List Flapjack.AstHOL.Exp) :
    YieldsT tids (primTids true tids ∧ infSetTidsIenv tids cenv)
      (inferExpListModel l cenv es) (fun ts => ∀ t ∈ ts, infSetTidsSubset tids t) := by
  cases es with
  | nil =>
    simp only [inferExpListModel]
    apply yieldsTRet
    intro _
    simp
  | cons e es =>
    simp only [inferExpListModel]
    apply yieldsTBind
    · exact yieldsInferExpModelSetTids tids l cenv e
    · intro t
      apply yieldsTBind
      · exact yieldsTWeakenPre (yieldsInferExpListModelSetTids tids l cenv es)
          (fun h => h.1)
      · intro ts
        apply yieldsTRet
        intro h x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact h.1.2
        · exact h.2 x hx
termination_by sizeOf es

/-- The identifier-set walk for pattern-expression clause lists. -/
private theorem yieldsInferPesModelSetTids (tids : Nat → Prop)
    (l : LocErrInfo) (cenv : Infer.Env)
    (pes : List (Pat × Flapjack.AstHOL.Exp)) (t1 t2 : InferT) :
    YieldsT tids (((primTids true tids ∧ infSetTidsIenv tids cenv) ∧
        infSetTidsSubset tids t1) ∧ infSetTidsSubset tids t2)
      (inferPesModel l cenv pes t1 t2) (fun _ => True) := by
  cases pes with
  | nil =>
    simp only [inferPesModel]
    apply yieldsTRet
    intro _
    trivial
  | cons pe pes =>
    rcases pe with ⟨p, e⟩
    simp only [inferPesModel]
    apply yieldsTBind
    · exact yieldsTWeakenPre (yieldsInferPatternModelSetTids tids l cenv p)
        (fun h => h.1.1)
    · intro r
      rcases r with ⟨t1', bindings⟩
      apply yieldsTIgnoreBind
      · exact yieldsTCheckDups l (fun n => MlString.concat
          [ofString "Duplicate variable ", n, ofString " in pattern"])
          (bindings.map Prod.fst)
      · apply yieldsTBind
        · apply yieldsTAddConstraintModel (Post := fun _ => True)
          · intro h
            exact h.1.1.2
          · intro h
            exact h.2.1
          · intro _
            trivial
        · intro _
          apply yieldsTBind
          · let envNew := { cenv with infV := nsAppend (alistToNs
              (bindings.map (fun entry : MlString × InferT =>
                (entry.1, (0, entry.2))))) cenv.infV }
            apply yieldsTWeakenPre (yieldsInferExpModelSetTids tids l envNew e)
            intro h
            have hprim : primTids true tids := h.1.1.1.1.1
            have hienv : infSetTidsIenv tids cenv := h.1.1.1.1.2
            have hbind : ∀ entry ∈ bindings, infSetTidsSubset tids entry.2 :=
              h.1.2.2
            exact ⟨hprim, infSetTidsIenvAlistV hienv _ (bindingsMapSubset bindings hbind)⟩
          · intro t2'
            apply yieldsTBind
            · apply yieldsTAddConstraintModel (Post := fun _ => True)
              · intro h
                exact h.1.1.1.2
              · intro h
                exact h.2
              · intro _
                trivial
            · intro _
              apply yieldsTBind
              · apply yieldsTWeakenPre
                  (yieldsInferPesModelSetTids tids l cenv pes t1 t2)
                intro h
                exact h.1.1.1.1
              · intro _
                apply yieldsTRet
                intro _
                trivial
termination_by sizeOf pes

/-- The identifier-set walk for mutually recursive function lists. -/
private theorem yieldsInferFunsModelSetTids (tids : Nat → Prop)
    (l : LocErrInfo) (cenv : Infer.Env)
    (funs : List (VarN × VarN × Flapjack.AstHOL.Exp)) :
    YieldsT tids (primTids true tids ∧ infSetTidsIenv tids cenv)
      (inferFunsModel l cenv funs) (fun ts => ∀ t ∈ ts, infSetTidsSubset tids t) := by
  cases funs with
  | nil =>
    simp only [inferFunsModel]
    apply yieldsTRet
    intro _
    simp
  | cons entry funs =>
    rcases entry with ⟨f, x, e⟩
    simp only [inferFunsModel]
    apply yieldsTBind
    · exact yieldsTFreshUvar (Post := fun t => infSetTidsSubset tids t)
        (fun s _ => infSetTidsSubsetUvar tids s.nextUvar)
    · intro uvar
      apply yieldsTBind
      · apply yieldsTWeakenPre
          (yieldsInferExpModelSetTids tids l
            { cenv with infV := nsBind x (0, uvar) cenv.infV } e)
        intro h
        exact ⟨h.1.1, infSetTidsIenvBindV h.1.2 x (0, uvar) h.2⟩
      · intro t
        apply yieldsTBind
        · apply yieldsTWeakenPre (yieldsInferFunsModelSetTids tids l cenv funs)
          intro h
          exact h.1.1
        · intro ts
          apply yieldsTRet
          intro h x' hx'
          simp only [List.mem_cons] at hx'
          rcases hx' with rfl | hx'
          · rw [infSetTidsSubsetApp]
            refine ⟨primTidsOfMem h.1.1.1.1 (by decide), ?_⟩
            intro y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact h.1.1.2
            · exact h.1.2
          · exact h.2 x' hx'
termination_by sizeOf funs
end

/-- Original `infer_e_inf_set_tids`: successful expression inference returns
the inferred type and the substitution inside the identifier set, with the
expression-list, pattern-clause and function-list conjuncts. The underlying
inference model definitions are equal to HOL's definitions for well-formed
substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar unspecified
and Lean makes a choice. The t_wfs st.subst premise is HOL's own, so the runs
only use well-formed substitutions, where the models equal HOL's definitions.
Length note: HOL is 198 lines from the Theorem line through QED (3752-3949).
The Lean theorem is 54 lines and this file totals 625 lines including helpers
and the witness (about 3.2x, disclosed over 2x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_e_inf_set_tids"
  (fmap_as_finite_support := [subst])]
theorem inferEInfSetTids (tids : Nat → Prop) :
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (p : Flapjack.AstHOL.Exp) (st : InferState) (t : InferT) (st' : InferState),
      inferExpModel l cenv p st = (.success t, st') →
      (primTids true tids ∧ infSetTidsIenv tids cenv ∧
        infSetTidsSubst tids st.subst ∧ tWfs st.subst) →
      infSetTidsSubset tids t ∧ infSetTidsSubst tids st'.subst) ∧
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (ps : List Flapjack.AstHOL.Exp) (st : InferState) (ts : List InferT)
      (st' : InferState),
      inferExpListModel l cenv ps st = (.success ts, st') →
      (primTids true tids ∧ infSetTidsIenv tids cenv ∧
        infSetTidsSubst tids st.subst ∧ tWfs st.subst) →
      (∀ t ∈ ts, infSetTidsSubset tids t) ∧
      infSetTidsSubst tids st'.subst) ∧
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (ps : List (Pat × Flapjack.AstHOL.Exp)) (t1 t2 : InferT)
      (st : InferState) (st' : InferState),
      inferPesModel l cenv ps t1 t2 st = (.success (), st') →
      (primTids true tids ∧ infSetTidsIenv tids cenv ∧
        infSetTidsSubst tids st.subst ∧ infSetTidsSubset tids t1 ∧
        infSetTidsSubset tids t2 ∧ tWfs st.subst) →
      infSetTidsSubst tids st'.subst) ∧
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (funs : List (VarN × VarN × Flapjack.AstHOL.Exp))
      (st : InferState) (ts : List InferT) (st' : InferState),
      inferFunsModel l cenv funs st = (.success ts, st') →
      (primTids true tids ∧ infSetTidsIenv tids cenv ∧
        infSetTidsSubst tids st.subst ∧ tWfs st.subst) →
      (∀ t ∈ ts, infSetTidsSubset tids t) ∧
      infSetTidsSubst tids st'.subst) := by
  constructor
  · intro l cenv p st t st' hrun h
    rcases h with ⟨hprim, hienv, hsub, hwfs⟩
    rcases yieldsInferExpModelSetTids tids l cenv p st t st' hrun
        ⟨hprim, hienv⟩ ⟨hsub, hwfs⟩ with ⟨hpost, hinv⟩
    exact ⟨hpost, hinv.1⟩
  constructor
  · intro l cenv ps st ts st' hrun h
    rcases h with ⟨hprim, hienv, hsub, hwfs⟩
    rcases yieldsInferExpListModelSetTids tids l cenv ps st ts st' hrun
        ⟨hprim, hienv⟩ ⟨hsub, hwfs⟩ with ⟨hpost, hinv⟩
    exact ⟨hpost, hinv.1⟩
  constructor
  · intro l cenv ps t1 t2 st st' hrun h
    rcases h with ⟨hprim, hienv, hsub, ht1, ht2, hwfs⟩
    rcases yieldsInferPesModelSetTids tids l cenv ps t1 t2 st () st' hrun
        ⟨⟨⟨hprim, hienv⟩, ht1⟩, ht2⟩ ⟨hsub, hwfs⟩ with ⟨_, hinv⟩
    exact hinv.1
  · intro l cenv funs st ts st' hrun h
    rcases h with ⟨hprim, hienv, hsub, hwfs⟩
    rcases yieldsInferFunsModelSetTids tids l cenv funs st ts st' hrun
        ⟨hprim, hienv⟩ ⟨hsub, hwfs⟩ with ⟨hpost, hinv⟩
    exact ⟨hpost, hinv.1⟩

end Flapjack.Compiler.Inference.InferProps
