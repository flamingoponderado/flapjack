module

public import Flapjack.TypeSound.Exp.Common

@[expose] public section

/-! Expression-sequence source type-soundness case. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL

/-- A two-or-more expression sequence preserves source typing. -/
theorem expSound_cons {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (first second : AstHOL.Exp)
    (rest : List AstHOL.Exp)
    (ihTail : ∀ (middle : State σ) (outcome : Result (List Value) Value)
      (values : List Value),
      evaluate s env [first] = (middle, outcome) ∧ outcome = .val values →
        ExpSound ctMap middle env (second :: rest))
    (ihHead : ExpSound ctMap s env [first]) :
    ExpSound ctMap s env (first :: second :: rest) := by
  intro r s' tenv tenvE ts tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, hval, htyped⟩ := hprem
  rw [evaluateConsSource] at hrun
  cases htyped with
  | cons _ _ _ tHead tsTail headType tailTypes =>
    have hvalHead : tvs ≠ 0 → ([first] : List AstHOL.Exp).all isValue = true := by
      intro hne
      have hallv := hval hne
      have hfirst := (expIsValue_cons_of_all hallv).1
      simp [hfirst]
    have hvalTail : tvs ≠ 0 → (second :: rest).all isValue = true := by
      intro hne
      have hallv := hval hne
      exact (expIsValue_cons_of_all hallv).2
    have hHeadTypes : TypeEs tenv (bindTvar tvs tenvE) [first] [tHead] :=
      TypeEs.cons tenv (bindTvar tvs tenvE) first [] tHead [] headType
        (TypeEs.nil tenv (bindTvar tvs tenvE))
    cases firstRun : evaluate s env [first] with
    | mk middle firstResult =>
      rw [firstRun] at hrun
      cases firstResult with
      | err err =>
        obtain ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩ :=
          ihHead (.err err) middle tenv tenvE [tHead] tvs tenvS
            ⟨firstRun, htenvOk, hEok, hok, hnum, hall, htypeS, hvalHead, hHeadTypes⟩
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
      | val values =>
        obtain ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩ :=
          ihHead (.val values) middle tenv tenvE [tHead] tvs tenvS
            ⟨firstRun, htenvOk, hEok, hok, hnum, hall, htypeS, hvalHead, hHeadTypes⟩
        have hallTail : typeAllEnv ctMap tenvS1 env
            { tenv with v := addTenvE tenvE tenv.v } :=
          expTypeAllEnv_extension hext1 hall
        have htailSound : ExpSound ctMap middle env (second :: rest) :=
          ihTail middle (.val values) values ⟨firstRun, rfl⟩
        dsimp only at hrun
        cases tailRun : evaluate middle env (second :: rest) with
        | mk final tailResult =>
          rw [tailRun] at hrun
          cases tailResult with
          | err err2 =>
            dsimp only at hrun
            obtain ⟨tenvS2, htypeS2, hext2, hs2Type, hs2Exn, hmatch2⟩ :=
              htailSound (.err err2) final tenv tenvE tsTail tvs tenvS1
                ⟨tailRun, htenvOk, hEok, hok, hnum, hallTail, htypeS1,
                  hvalTail, tailTypes⟩
            obtain ⟨rfl, rfl⟩ := hrun
            have hext := storeTypeExtension_trans tenvS tenvS1 tenvS2 ⟨hext1, hext2⟩
            have hsType := hs2Type.trans hsType1
            have hsExn := hs2Exn.trans hsExn1
            cases err2 with
            | raise v =>
              exact ⟨tenvS2, htypeS2, hext, hsType, hsExn, hmatch2⟩
            | abort a =>
              cases a with
              | typeError => exact hmatch2.elim
              | timeoutError =>
                exact ⟨tenvS2, htypeS2, hext, hsType, hsExn, trivial⟩
              | ffiError _ =>
                exact ⟨tenvS2, htypeS2, hext, hsType, hsExn, trivial⟩
          | val tailValues =>
            dsimp only at hrun
            obtain ⟨tenvS2, htypeS2, hext2, hs2Type, hs2Exn, hmatch2⟩ :=
              htailSound (.val tailValues) final tenv tenvE tsTail tvs tenvS1
                ⟨tailRun, htenvOk, hEok, hok, hnum, hallTail, htypeS1,
                  hvalTail, tailTypes⟩
            obtain ⟨rfl, rfl⟩ := hrun
            have hext := storeTypeExtension_trans tenvS tenvS1 tenvS2 ⟨hext1, hext2⟩
            have hsType := hs2Type.trans hsType1
            have hsExn := hs2Exn.trans hsExn1
            obtain ⟨head, hvalues, hvHead⟩ := forall₂_singleton hmatch1
            subst hvalues
            have hvHead' : TypeV tvs ctMap tenvS2 head tHead :=
              expTypeV_extension hext2 hvHead
            refine ⟨tenvS2, htypeS2, hext, hsType, hsExn, ?_⟩
            exact List.Forall₂.cons hvHead' hmatch2

end Flapjack.TypeSound
