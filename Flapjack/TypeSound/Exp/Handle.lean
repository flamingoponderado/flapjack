module

public import Flapjack.TypeSound.Exp.Match

@[expose] public section

/-! Source exception-handler type-soundness case. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL
  Flapjack.EvaluateProps

/-- A source handler expression preserves source typing. -/
theorem expSound_handle {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (expr : AstHOL.Exp)
    (clauses : List (Pat × AstHOL.Exp))
    (ihMatch : ∀ (middle : State σ) (outcome : Result (List Value) Value)
      (err : ErrorResult Value) (value : Value),
      evaluate s env [expr] = (middle, outcome) ∧ outcome = .err err ∧
        err = .raise value ∧
        canPmatchAll env.c middle.refs (clauses.map Prod.fst) value = true →
        MatchSound ctMap middle env value clauses value)
    (ihHead : ExpSound ctMap s env [expr]) :
    ExpSound ctMap s env [.handle expr clauses] := by
  intro r s' tenv tenvE ts tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, hval, htyped⟩ := hprem
  rw [evaluate, (fixClockEvaluate s env [expr] []).1] at hrun
  cases htyped with
  | cons _ _ _ tHead tsTail head tail =>
    cases tail
    have htvs : tvs = 0 := expTvs_zero_of_not_value hval (by simp [isValue])
    subst htvs
    cases head with
    | handle _ _ _ _ typed nonempty branches =>
      have hbt : bindTvar 0 tenvE = tenvE := bindTvar_zero tenvE
      have hHeadTypes : TypeEs tenv (bindTvar 0 tenvE) [expr] [tHead] := by
        refine TypeEs.cons tenv (bindTvar 0 tenvE) expr [] tHead [] ?_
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
            ihHead (.val values) middle tenv tenvE [tHead] 0 tenvS
              ⟨headRun, htenvOk, hEok, hok, hnum, hall, htypeS, hNoVal,
                hHeadTypes⟩
          dsimp only at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          exact ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩
        | err err =>
          cases err with
          | abort a =>
            obtain ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩ :=
              ihHead (.err (.abort a)) middle tenv tenvE [tHead] 0 tenvS
                ⟨headRun, htenvOk, hEok, hok, hnum, hall, htypeS, hNoVal,
                  hHeadTypes⟩
            dsimp only at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            cases a with
            | typeError => exact hmatch1.elim
            | timeoutError =>
              exact ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, trivial⟩
            | ffiError _ =>
              exact ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, trivial⟩
          | raise value =>
            obtain ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩ :=
              ihHead (.err (.raise value)) middle tenv tenvE [tHead] 0 tenvS
                ⟨headRun, htenvOk, hEok, hok, hnum, hall, htypeS, hNoVal,
                  hHeadTypes⟩
            have branches' : TypeBranches tenv tenvE (.app [] 3) tHead clauses := by
              simpa [hbt] using branches
            have hpes : typePes 0 0 tenv tenvE clauses Texn tHead :=
              typePes_of_typeBranches tenv tenvE (.app [] 3) tHead clauses hnum
                branches'
            have hall1 := expTypeAllEnv_extension hext1 hall
            have hcan : canPmatchAll env.c middle.refs
                (clauses.map Prod.fst) value = true :=
              canPmatchAll_of_typePes ctMap middle env tenv tenvE clauses value
                Texn tHead 0 tenvS1
                ⟨hok.1, hall1.1, htypeS1, hpes, hmatch1⟩
            dsimp only at hrun
            simp only [hcan, ite_true] at hrun
            obtain ⟨tenvS2, htypeS2, hext2, hs2Type, hs2Exn, hmatch2⟩ :=
              ihMatch middle (.err (.raise value)) (.raise value) value
                ⟨headRun, rfl, rfl, hcan⟩
                r s' tenv tenvE Texn tHead 0 tenvS1
                ⟨hrun, htenvOk, hEok, hok, hnum, hall1, htypeS1,
                  hmatch1, hmatch1, hpes⟩
            have hrunMatch : evaluateMatch middle env value clauses value =
                (s', r) := by
              simpa using hrun
            refine ⟨tenvS2, htypeS2, ?_, ?_, ?_, ?_⟩
            · exact storeTypeExtension_trans tenvS tenvS1 tenvS2 ⟨hext1, hext2⟩
            · exact hs2Type.trans hsType1
            · exact hs2Exn.trans hsExn1
            · cases r with
              | val vs =>
                have hlen := evaluateMatchLengthFull middle s' env value
                  clauses value vs hrunMatch
                obtain ⟨v, hvs⟩ := (singList vs).mp hlen
                rw [hvs] at hmatch2
                have hv : TypeV 0 ctMap tenvS2 v tHead := by
                  simpa using hmatch2
                rw [hvs]
                exact List.Forall₂.cons hv List.Forall₂.nil
              | err err =>
                cases err with
                | raise v => exact hmatch2
                | abort a =>
                  cases a with
                  | typeError => exact hmatch2.elim
                  | timeoutError => exact trivial
                  | ffiError _ => exact trivial

end Flapjack.TypeSound
