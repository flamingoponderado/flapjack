module

public import Flapjack.Compiler.Inference.Infer.Expression
public import Flapjack.Compiler.Inference.InferProps.InfTidsYields

@[expose] public section

/-! Identifier-set preservation for pattern inference. -/

namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.Basis.Pure.MlString
  Flapjack.NamespaceHOL Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.InferTDisplay
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.Unify
  Flapjack.Translator.Monadic.MonadBase

/-- The canonical state codec roundtrip, re-exported from the carrier module. -/
private theorem holFmapAsFiniteSupportWitness :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

mutual
/-- The identifier-set walk for source pattern inference. -/
theorem yieldsInferPatternModelSetTids (tids : Nat → Prop)
    (l : LocErrInfo) (cenv : Infer.Env) (p : Pat) :
    YieldsT tids (primTids true tids ∧ infSetTidsIenv tids cenv)
      (inferPatternModel l cenv p)
      (fun r => infSetTidsSubset tids r.1 ∧
        ∀ e ∈ r.2, infSetTidsSubset tids e.2) := by
  cases p with
  | pvar name =>
    simp only [inferPatternModel]
    apply yieldsTBind
    · exact yieldsTFreshUvar (Post := fun t => infSetTidsSubset tids t)
        (fun s _ => infSetTidsSubsetUvar tids s.nextUvar)
    · intro t
      apply yieldsTRet
      intro h
      refine ⟨h.2, ?_⟩
      intro e he
      simp only [List.mem_singleton] at he
      subst e
      exact h.2
  | pany =>
    simp only [inferPatternModel]
    apply yieldsTBind
    · exact yieldsTFreshUvar (Post := fun t => infSetTidsSubset tids t)
        (fun s _ => infSetTidsSubsetUvar tids s.nextUvar)
    · intro t
      apply yieldsTRet
      intro h
      exact ⟨h.2, by simp⟩
  | plit lit =>
    cases lit with
    | intLit _ =>
      simp only [inferPatternModel]
      apply yieldsTRet
      intro h
      exact ⟨primTidsAppSubset h.1 (by decide), by simp⟩
    | char _ =>
      simp only [inferPatternModel]
      apply yieldsTRet
      intro h
      exact ⟨primTidsAppSubset h.1 (by decide), by simp⟩
    | strLit _ =>
      simp only [inferPatternModel]
      apply yieldsTRet
      intro h
      exact ⟨primTidsAppSubset h.1 (by decide), by simp⟩
    | word8 _ =>
      simp only [inferPatternModel]
      apply yieldsTRet
      intro h
      exact ⟨primTidsAppSubset h.1 (by decide), by simp⟩
    | word64 _ =>
      simp only [inferPatternModel]
      apply yieldsTRet
      intro h
      exact ⟨primTidsAppSubset h.1 (by decide), by simp⟩
    | float64 _ =>
      simp only [inferPatternModel]
      exact yieldsTFailwith l (ofString "Floats cannot be used in patterns")
  | pcon cn ps =>
    cases cn with
    | none =>
      simp only [inferPatternModel]
      apply yieldsTBind
      · exact yieldsInferPatternsModelSetTids tids l cenv ps
      · intro r
        rcases r with ⟨ts, bindings⟩
        apply yieldsTRet
        intro h
        rcases h with ⟨hpre, hts, hbind⟩
        refine ⟨?_, hbind⟩
        rw [infSetTidsSubsetApp]
        exact ⟨primTidsOfMem hpre.1 (by decide), hts⟩
    | some name =>
      simp only [inferPatternModel]
      apply yieldsTBind (Post1 := fun v =>
        (∀ t ∈ v.2.1, infSetTidsSubset tids (unconvertT t)) ∧ tids v.2.2)
      · apply yieldsTLookupStEx
        intro v hpre hlook
        have hl := infSetTidsIenvLookupC hpre.2 hlook
        exact ⟨hl.1, hl.2⟩
      · intro v
        rcases v with ⟨tvs, expected, tid⟩
        apply yieldsTBind
        · exact yieldsTWeakenPre (yieldsInferPatternsModelSetTids tids l cenv ps)
            (fun h => h.1)
        · intro r
          rcases r with ⟨actual, bindings⟩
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
                  exact h.1.2.1
                · intro h
                  exact typeSubstListSubsetOf (tvs.zip fresh) expected
                    (fun p hp => h.2 p.2 (List.of_mem_zip hp).2)
                    (fun t ht => h.1.1.2.1 t ht)
                · intro _
                  trivial
              · apply yieldsTRet
                intro h
                refine ⟨?_, h.1.2.2⟩
                rw [infSetTidsSubsetApp]
                exact ⟨h.1.1.2.2, h.2⟩
  | pref p =>
    simp only [inferPatternModel]
    apply yieldsTBind
    · exact yieldsInferPatternModelSetTids tids l cenv p
    · intro r
      rcases r with ⟨t, bindings⟩
      apply yieldsTRet
      intro h
      refine ⟨?_, h.2.2⟩
      rw [infSetTidsSubsetApp]
      exact ⟨primTidsOfMem h.1.1 (by decide), by simpa using h.2.1⟩
  | pas p name =>
    simp only [inferPatternModel]
    apply yieldsTBind
    · exact yieldsInferPatternModelSetTids tids l cenv p
    · intro r
      rcases r with ⟨t, bindings⟩
      apply yieldsTRet
      intro h
      refine ⟨h.2.1, ?_⟩
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact h.2.2 e he
      · simp only [List.mem_singleton] at he
        subst e
        exact h.2.1
  | ptannot p typ =>
    simp only [inferPatternModel]
    apply yieldsTBind
    · exact yieldsInferPatternModelSetTids tids l cenv p
    · intro r
      rcases r with ⟨t, bindings⟩
      apply yieldsTBind
      · exact yieldsTTypeNameCheckSubst l (fun tv => MlString.concat
          [ofString "Type variable ", tv,
            ofString " found in type annotation. ",
            ofString "Type variables are not supported in type annotations."])
          cenv [] typ (fun h => h.1)
      · intro typ'
        apply yieldsTIgnoreBind
        · apply yieldsTAddConstraintModel
          · intro h
            exact h.1.2.1
          · intro h
            exact h.2
          · intro _
            trivial
        · apply yieldsTRet
          intro h
          exact ⟨h.1.2.1, h.1.2.2⟩
termination_by sizeOf p

/-- The identifier-set walk for source pattern lists. -/
theorem yieldsInferPatternsModelSetTids (tids : Nat → Prop)
    (l : LocErrInfo) (cenv : Infer.Env) (ps : List Pat) :
    YieldsT tids (primTids true tids ∧ infSetTidsIenv tids cenv)
      (inferPatternsModel l cenv ps)
      (fun r => (∀ t ∈ r.1, infSetTidsSubset tids t) ∧
        ∀ e ∈ r.2, infSetTidsSubset tids e.2) := by
  cases ps with
  | nil =>
    simp only [inferPatternsModel]
    apply yieldsTRet
    intro _
    exact ⟨by simp, by simp⟩
  | cons p ps =>
    simp only [inferPatternsModel]
    apply yieldsTBind
    · exact yieldsInferPatternModelSetTids tids l cenv p
    · intro r
      rcases r with ⟨t, bindings⟩
      apply yieldsTBind
      · exact yieldsTWeakenPre (yieldsInferPatternsModelSetTids tids l cenv ps)
          (fun h => h.1)
      · intro r2
        rcases r2 with ⟨ts, rest⟩
        apply yieldsTRet
        intro h
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact h.1.2.1
          · exact h.2.1 x hx
        · intro e he
          rcases List.mem_append.mp he with he | he
          · exact h.2.2 e he
          · exact h.1.2.2 e he
termination_by sizeOf ps
end

/-- Original `infer_p_inf_set_tids`: successful pattern inference returns a
type and bindings inside the identifier set and keeps the substitution inside
it. The underlying inference model definitions are equal to HOL's definitions
for well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice. The t_wfs st.subst premise is HOL's own, so
the runs only use well-formed substitutions, where the models equal HOL's
definitions.
Length note: HOL is 115 lines from the Theorem line through QED (3596-3710).
The Lean theorem is 30 lines and this file totals 281 lines including helpers
and the witness (about 2.4x, disclosed over 2x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_p_inf_set_tids"
  (fmap_as_finite_support := [subst])]
theorem inferPInfSetTids (tids : Nat → Prop) :
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (p : Pat) (st : InferState) (t : InferT) (env : PatternBindings)
      (st' : InferState),
      inferPatternModel l cenv p st = (.success (t, env), st') →
      (primTids true tids ∧ infSetTidsIenv tids cenv ∧
        infSetTidsSubst tids st.subst ∧ tWfs st.subst) →
      infSetTidsSubset tids t ∧
      (∀ e ∈ env, infSetTidsSubset tids e.2) ∧
      infSetTidsSubst tids st'.subst) ∧
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (ps : List Pat) (st : InferState) (ts : List InferT)
      (env : PatternBindings) (st' : InferState),
      inferPatternsModel l cenv ps st = (.success (ts, env), st') →
      (primTids true tids ∧ infSetTidsIenv tids cenv ∧
        infSetTidsSubst tids st.subst ∧ tWfs st.subst) →
      (∀ t ∈ ts, infSetTidsSubset tids t) ∧
      (∀ e ∈ env, infSetTidsSubset tids e.2) ∧
      infSetTidsSubst tids st'.subst) := by
  constructor
  · intro l cenv p st t env st' hrun h
    rcases h with ⟨hprim, hienv, hsub, hwfs⟩
    rcases yieldsInferPatternModelSetTids tids l cenv p st (t, env) st' hrun
        ⟨hprim, hienv⟩ ⟨hsub, hwfs⟩ with ⟨hpost, hinv⟩
    exact ⟨hpost.1, hpost.2, hinv.1⟩
  · intro l cenv ps st ts env st' hrun h
    rcases h with ⟨hprim, hienv, hsub, hwfs⟩
    rcases yieldsInferPatternsModelSetTids tids l cenv ps st (ts, env) st' hrun
        ⟨hprim, hienv⟩ ⟨hsub, hwfs⟩ with ⟨hpost, hinv⟩
    exact ⟨hpost.1, hpost.2, hinv.1⟩

end Flapjack.Compiler.Inference.InferProps
