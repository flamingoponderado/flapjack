module

public import Flapjack.TypeSound.Exp.Match
public import Flapjack.TypeSound.Exp.Handle

@[expose] public section

/-! Source pattern-match expression type-soundness case. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL
  Flapjack.EvaluateProps

/-- A source match expression preserves source typing. -/
theorem expSound_mat {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (expr : AstHOL.Exp)
    (clauses : List (Pat × AstHOL.Exp))
    (ihMatch : ∀ (middle : State σ) (outcome : Result (List Value) Value)
      (values : List Value),
      evaluate s env [expr] = (middle, outcome) ∧ outcome = .val values ∧
        canPmatchAll env.c middle.refs (clauses.map Prod.fst) (headValue values) = true →
        MatchSound ctMap middle env (headValue values) clauses bindExnV)
    (ihHead : ExpSound ctMap s env [expr]) :
    ExpSound ctMap s env [.mat expr clauses] := by
  intro r s' tenv tenvE ts tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, hval, htyped⟩ := hprem
  rw [evaluate, (fixClockEvaluate s env [expr] []).1] at hrun
  cases htyped with
  | cons _ _ _ tHead tsTail head tail =>
    cases tail
    have htvs : tvs = 0 := expTvs_zero_of_not_value hval (by simp [isValue])
    subst htvs
    cases head with
    | match_ _ _ _ tInput _ typed nonempty branches =>
      have hbt : bindTvar 0 tenvE = tenvE := bindTvar_zero tenvE
      have hHeadTypes : TypeEs tenv (bindTvar 0 tenvE) [expr] [tInput] := by
        refine TypeEs.cons tenv (bindTvar 0 tenvE) expr [] tInput [] ?_
          (TypeEs.nil tenv (bindTvar 0 tenvE))
        exact typed
      have hNoVal : (0 : Nat) ≠ 0 → ([expr] : List AstHOL.Exp).all isValue = true :=
        fun hne => absurd rfl hne
      cases headRun : evaluate s env [expr] with
      | mk middle headResult =>
        rw [headRun] at hrun
        cases headResult with
        | val values =>
          obtain ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩ :=
            ihHead (.val values) middle tenv tenvE [tInput] 0 tenvS
              ⟨headRun, htenvOk, hEok, hok, hnum, hall, htypeS, hNoVal,
                hHeadTypes⟩
          obtain ⟨v, hvalues, hvHead⟩ := forall₂_singleton hmatch1
          have hhead : headValue values = v := by
            rw [hvalues]
            rfl
          have hValueType : TypeV 0 ctMap tenvS1 (headValue values) tInput := by
            simpa [hhead] using hvHead
          have hall1 := expTypeAllEnv_extension hext1 hall
          have branches' : TypeBranches tenv tenvE tInput tHead clauses := by
            simpa [hbt] using branches
          have hpes : typePes 0 0 tenv tenvE clauses tInput tHead :=
            typePes_of_typeBranches tenv tenvE tInput tHead clauses hnum branches'
          obtain ⟨-, -, hErr, -⟩ := typeV_exn 0 ctMap tenvS1 hok.2.2.1
          have hcan : canPmatchAll env.c middle.refs
              (clauses.map Prod.fst) (headValue values) = true :=
            canPmatchAll_of_typePes ctMap middle env tenv tenvE clauses
              (headValue values) tInput tHead 0 tenvS1
              ⟨hok.1, hall1.1, htypeS1, hpes, hValueType⟩
          dsimp only at hrun
          simp only [hcan, ite_true] at hrun
          have hrunMatch : evaluateMatch middle env (headValue values)
              clauses bindExnV = (s', r) := by
            simpa using hrun
          obtain ⟨tenvS2, htypeS2, hext2, hs2Type, hs2Exn, hmatch2⟩ :=
            ihMatch middle (.val values) values ⟨headRun, rfl, hcan⟩
              r s' tenv tenvE tInput tHead 0 tenvS1
              ⟨hrunMatch, htenvOk, hEok, hok, hnum, hall1, htypeS1,
                hValueType, hErr, hpes⟩
          refine ⟨tenvS2, htypeS2, ?_, ?_, ?_, ?_⟩
          · exact storeTypeExtension_trans tenvS tenvS1 tenvS2 ⟨hext1, hext2⟩
          · exact hs2Type.trans hsType1
          · exact hs2Exn.trans hsExn1
          · cases r with
            | val vs =>
              have hlen := evaluateMatchLengthFull middle s' env
                (headValue values) clauses bindExnV vs hrunMatch
              obtain ⟨w, hvs⟩ := (singList vs).mp hlen
              rw [hvs] at hmatch2
              have hv : TypeV 0 ctMap tenvS2 w tHead := by
                simpa using hmatch2
              rw [hvs]
              exact List.Forall₂.cons hv List.Forall₂.nil
            | err err =>
              cases err with
              | raise w =>
                simpa using hmatch2
              | abort a =>
                cases a with
                | typeError => exact hmatch2.elim
                | timeoutError => exact trivial
                | ffiError _ => exact trivial
        | err err =>
          obtain ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩ :=
            ihHead (.err err) middle tenv tenvE [tInput] 0 tenvS
              ⟨headRun, htenvOk, hEok, hok, hnum, hall, htypeS, hNoVal,
                hHeadTypes⟩
          dsimp only at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          cases err with
          | raise v =>
            exact ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩
          | abort a =>
            cases a with
            | typeError => exact hmatch1.elim
            | timeoutError =>
              exact ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, trivial⟩
            | ffiError _ =>
              exact ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, trivial⟩

end Flapjack.TypeSound
