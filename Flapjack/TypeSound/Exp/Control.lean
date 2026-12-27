module

public import Flapjack.TypeSound.Exp.Common

@[expose] public section

/-! Source-expression control-flow type-soundness cases. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL

/-- Raising an expression preserves source typing. -/
theorem expSound_raise {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (expr : AstHOL.Exp)
    (ih : ExpSound ctMap s env [expr]) :
    ExpSound ctMap s env [.raise expr] := by
  intro r s' tenv tenvE ts tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, hval, htyped⟩ := hprem
  rw [evaluate] at hrun
  cases htyped with
  | cons _ _ _ tHead tsTail head tail =>
    cases tail
    cases head
    rename_i htypedR hfree
    have htvs : tvs = 0 := expTvs_zero_of_not_value hval (by simp [isValue])
    subst htvs
    have hExprTypes : TypeEs tenv (bindTvar 0 tenvE) [expr] [Texn] :=
      TypeEs.cons tenv (bindTvar 0 tenvE) expr [] Texn [] htypedR
        (TypeEs.nil tenv (bindTvar 0 tenvE))
    cases subRun : evaluate s env [expr] with
    | mk middle subResult =>
      rw [subRun] at hrun
      cases subResult with
      | err err =>
        obtain ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩ :=
          ih (.err err) middle tenv tenvE [Texn] 0 tenvS
            ⟨subRun, htenvOk, hEok, hok, hnum, hall, htypeS,
              by intro hne; exact absurd rfl hne, hExprTypes⟩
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
          ih (.val values) middle tenv tenvE [Texn] 0 tenvS
            ⟨subRun, htenvOk, hEok, hok, hnum, hall, htypeS,
              by intro hne; exact absurd rfl hne, hExprTypes⟩
        dsimp only at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨v, hvalues, hv⟩ := forall₂_singleton hmatch1
        subst hvalues
        refine ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, ?_⟩
        simpa using hv

/-- A source conditional preserves source typing. -/
theorem expSound_if {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (cond yes no : AstHOL.Exp)
    (ihBranch : ∀ (middle : State σ) (outcome : Result (List Value) Value)
      (values : List Value) (branch : AstHOL.Exp),
      evaluate s env [cond] = (middle, outcome) ∧ outcome = .val values ∧
        doIf (headValue values) yes no = some branch →
        ExpSound ctMap middle env [branch])
    (ihCond : ExpSound ctMap s env [cond]) :
    ExpSound ctMap s env [.if_ cond yes no] := by
  intro r s' tenv tenvE ts tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, hval, htyped⟩ := hprem
  rw [evaluate, (fixClockEvaluate s env [cond] []).1] at hrun
  cases htyped with
  | cons _ _ _ tHead tsTail head tail =>
    cases tail
    cases head
    rename_i hcondition hthen helse
    have htvs : tvs = 0 := expTvs_zero_of_not_value hval (by simp [isValue])
    subst htvs
    have hCondTypes : TypeEs tenv (bindTvar 0 tenvE) [cond] [Tbool] :=
      TypeEs.cons tenv (bindTvar 0 tenvE) cond [] Tbool [] hcondition
        (TypeEs.nil tenv (bindTvar 0 tenvE))
    have hNoVal : (0 : Nat) ≠ 0 → ([cond] : List AstHOL.Exp).all isValue = true := by
      intro hne
      exact absurd rfl hne
    cases condRun : evaluate s env [cond] with
    | mk middle condResult =>
      rw [condRun] at hrun
      cases condResult with
      | err err =>
        obtain ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩ :=
          ihCond (.err err) middle tenv tenvE [Tbool] 0 tenvS
            ⟨condRun, htenvOk, hEok, hok, hnum, hall, htypeS, hNoVal,
              hCondTypes⟩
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
          ihCond (.val values) middle tenv tenvE [Tbool] 0 tenvS
            ⟨condRun, htenvOk, hEok, hok, hnum, hall, htypeS, hNoVal,
              hCondTypes⟩
        dsimp only at hrun
        obtain ⟨head, hvalues, hvBool⟩ := forall₂_singleton hmatch1
        obtain ⟨b, hvEq⟩ := opTypeV_bool_shape hok.1 hok.2.1 hvBool
        have hhead : headValue values = boolValue b := by
          simp [hvalues, hvEq]
        rw [hhead, doIf_boolValue] at hrun
        dsimp only at hrun
        cases b with
        | true =>
          have hsel : doIf (headValue values) yes no = some yes := by
            rw [hhead]
            simp [doIf_boolValue]
          have hbranch := ihBranch middle (.val values) values yes
            ⟨condRun, rfl, hsel⟩
          have hall1 := expTypeAllEnv_extension hext1 hall
          have hBranchTypes : TypeEs tenv (bindTvar 0 tenvE) [yes] [tHead] :=
            TypeEs.cons tenv (bindTvar 0 tenvE) yes [] tHead [] hthen
              (TypeEs.nil tenv (bindTvar 0 tenvE))
          obtain ⟨tenvS2, htypeS2, hext2, hs2Type, hs2Exn, hmatch2⟩ :=
            hbranch r s' tenv tenvE [tHead] 0 tenvS1
              ⟨hrun, htenvOk, hEok, hok, hnum, hall1, htypeS1,
                by intro hne; exact absurd rfl hne, hBranchTypes⟩
          have hext := storeTypeExtension_trans tenvS tenvS1 tenvS2 ⟨hext1, hext2⟩
          exact ⟨tenvS2, htypeS2, hext, hs2Type.trans hsType1,
            hs2Exn.trans hsExn1, hmatch2⟩
        | false =>
          have hsel : doIf (headValue values) yes no = some no := by
            rw [hhead]
            simp [doIf_boolValue]
          have hbranch := ihBranch middle (.val values) values no
            ⟨condRun, rfl, hsel⟩
          have hall1 := expTypeAllEnv_extension hext1 hall
          have hBranchTypes : TypeEs tenv (bindTvar 0 tenvE) [no] [tHead] :=
            TypeEs.cons tenv (bindTvar 0 tenvE) no [] tHead [] helse
              (TypeEs.nil tenv (bindTvar 0 tenvE))
          obtain ⟨tenvS2, htypeS2, hext2, hs2Type, hs2Exn, hmatch2⟩ :=
            hbranch r s' tenv tenvE [tHead] 0 tenvS1
              ⟨hrun, htenvOk, hEok, hok, hnum, hall1, htypeS1,
                by intro hne; exact absurd rfl hne, hBranchTypes⟩
          have hext := storeTypeExtension_trans tenvS tenvS1 tenvS2 ⟨hext1, hext2⟩
          exact ⟨tenvS2, htypeS2, hext, hs2Type.trans hsType1,
            hs2Exn.trans hsExn1, hmatch2⟩

/-- A short-circuit logical expression preserves source typing. -/
theorem expSound_log {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (op : Lop) (first second : AstHOL.Exp)
    (ihBranch : ∀ (middle : State σ) (outcome : Result (List Value) Value)
      (values : List Value) (selection : ExpOrVal) (branch : AstHOL.Exp),
      evaluate s env [first] = (middle, outcome) ∧ outcome = .val values ∧
      doLog op (headValue values) second = some selection ∧ selection = .exp branch →
        ExpSound ctMap middle env [branch])
    (ihFirst : ExpSound ctMap s env [first]) :
    ExpSound ctMap s env [.log op first second] := by
  intro r s' tenv tenvE ts tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, hval, htyped⟩ := hprem
  rw [evaluate, (fixClockEvaluate s env [first] []).1] at hrun
  cases htyped with
  | cons _ _ _ tHead tsTail head tail =>
    cases tail
    cases head
    rename_i hfirst hsecond
    have htvs : tvs = 0 := expTvs_zero_of_not_value hval (by simp [isValue])
    subst htvs
    have hFirstTypes : TypeEs tenv (bindTvar 0 tenvE) [first] [Tbool] :=
      TypeEs.cons tenv (bindTvar 0 tenvE) first [] Tbool [] hfirst
        (TypeEs.nil tenv (bindTvar 0 tenvE))
    have hNoVal : (0 : Nat) ≠ 0 → ([first] : List AstHOL.Exp).all isValue = true := by
      intro hne
      exact absurd rfl hne
    cases firstRun : evaluate s env [first] with
    | mk middle firstResult =>
      rw [firstRun] at hrun
      cases firstResult with
      | err err =>
        obtain ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩ :=
          ihFirst (.err err) middle tenv tenvE [Tbool] 0 tenvS
            ⟨firstRun, htenvOk, hEok, hok, hnum, hall, htypeS, hNoVal,
              hFirstTypes⟩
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
          ihFirst (.val values) middle tenv tenvE [Tbool] 0 tenvS
            ⟨firstRun, htenvOk, hEok, hok, hnum, hall, htypeS, hNoVal,
              hFirstTypes⟩
        dsimp only at hrun
        obtain ⟨head, hvalues, hvBool⟩ := forall₂_singleton hmatch1
        obtain ⟨b, hvEq⟩ := opTypeV_bool_shape hok.1 hok.2.1 hvBool
        have hhead : headValue values = boolValue b := by
          simp [hvalues, hvEq]
        have hall1 := expTypeAllEnv_extension hext1 hall
        cases op with
        | andalso =>
          cases b with
          | true =>
            have hlog : doLog .andalso (headValue values) second =
                some (.exp second) := by
              rw [hhead]
              simp [doLog_boolValue]
            rw [hhead, doLog_boolValue] at hrun
            dsimp only at hrun
            have hbranch := ihBranch middle (.val values) values (.exp second) second
              ⟨firstRun, rfl, hlog, rfl⟩
            have hSecondTypes : TypeEs tenv (bindTvar 0 tenvE) [second] [Tbool] :=
              TypeEs.cons tenv (bindTvar 0 tenvE) second [] Tbool [] hsecond
                (TypeEs.nil tenv (bindTvar 0 tenvE))
            obtain ⟨tenvS2, htypeS2, hext2, hs2Type, hs2Exn, hmatch2⟩ :=
              hbranch r s' tenv tenvE [Tbool] 0 tenvS1
                ⟨hrun, htenvOk, hEok, hok, hnum, hall1, htypeS1,
                  by intro hne; exact absurd rfl hne, hSecondTypes⟩
            have hext := storeTypeExtension_trans tenvS tenvS1 tenvS2 ⟨hext1, hext2⟩
            exact ⟨tenvS2, htypeS2, hext, hs2Type.trans hsType1,
              hs2Exn.trans hsExn1, hmatch2⟩
          | false =>
            rw [hhead, doLog_boolValue] at hrun
            dsimp only at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            refine ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, ?_⟩
            exact List.Forall₂.cons
              (typeV_boolValue ctMap 0 tenvS1 false hok.2.1) List.Forall₂.nil
        | orelse =>
          cases b with
          | true =>
            rw [hhead, doLog_boolValue] at hrun
            dsimp only at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            refine ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, ?_⟩
            exact List.Forall₂.cons
              (typeV_boolValue ctMap 0 tenvS1 true hok.2.1) List.Forall₂.nil
          | false =>
            have hlog : doLog .orelse (headValue values) second =
                some (.exp second) := by
              rw [hhead]
              simp [doLog_boolValue]
            rw [hhead, doLog_boolValue] at hrun
            dsimp only at hrun
            have hbranch := ihBranch middle (.val values) values (.exp second) second
              ⟨firstRun, rfl, hlog, rfl⟩
            have hSecondTypes : TypeEs tenv (bindTvar 0 tenvE) [second] [Tbool] :=
              TypeEs.cons tenv (bindTvar 0 tenvE) second [] Tbool [] hsecond
                (TypeEs.nil tenv (bindTvar 0 tenvE))
            obtain ⟨tenvS2, htypeS2, hext2, hs2Type, hs2Exn, hmatch2⟩ :=
              hbranch r s' tenv tenvE [Tbool] 0 tenvS1
                ⟨hrun, htenvOk, hEok, hok, hnum, hall1, htypeS1,
                  by intro hne; exact absurd rfl hne, hSecondTypes⟩
            have hext := storeTypeExtension_trans tenvS tenvS1 tenvS2 ⟨hext1, hext2⟩
            exact ⟨tenvS2, htypeS2, hext, hs2Type.trans hsType1,
              hs2Exn.trans hsExn1, hmatch2⟩

/-- A source let-binding preserves source typing. -/
theorem expSound_let {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (name : Option VarN)
    (bound body : AstHOL.Exp)
    (ihBody : ∀ (middle : State σ) (outcome : Result (List Value) Value)
      (values : List Value),
      evaluate s env [bound] = (middle, outcome) ∧ outcome = .val values →
        ExpSound ctMap middle
          { env with v := nsOptBind name (headValue values) env.v } [body])
    (ihHead : ExpSound ctMap s env [bound]) :
    ExpSound ctMap s env [.let_ name bound body] := by
  intro r s' tenv tenvE ts tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, hval, htyped⟩ := hprem
  rw [evaluate, (fixClockEvaluate s env [bound] []).1] at hrun
  cases htyped with
  | cons _ _ _ tHead tsTail head tail =>
    cases tail
    cases head
    rename_i t1 hvalue hbody
    have htvs : tvs = 0 := expTvs_zero_of_not_value hval (by simp [isValue])
    subst htvs
    have hBoundTypes : TypeEs tenv (bindTvar 0 tenvE) [bound] [t1] :=
      TypeEs.cons tenv (bindTvar 0 tenvE) bound [] t1 [] hvalue
        (TypeEs.nil tenv (bindTvar 0 tenvE))
    have hNoVal : (0 : Nat) ≠ 0 → ([bound] : List AstHOL.Exp).all isValue = true := by
      intro hne
      exact absurd rfl hne
    cases boundRun : evaluate s env [bound] with
    | mk middle boundResult =>
      rw [boundRun] at hrun
      cases boundResult with
      | err err =>
        obtain ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩ :=
          ihHead (.err err) middle tenv tenvE [t1] 0 tenvS
            ⟨boundRun, htenvOk, hEok, hok, hnum, hall, htypeS, hNoVal,
              hBoundTypes⟩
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
          ihHead (.val values) middle tenv tenvE [t1] 0 tenvS
            ⟨boundRun, htenvOk, hEok, hok, hnum, hall, htypeS, hNoVal,
              hBoundTypes⟩
        dsimp only at hrun
        obtain ⟨head, hvalues, hvHead⟩ := forall₂_singleton hmatch1
        have hvHead' : TypeV 0 ctMap tenvS1 (headValue values) t1 := by
          simpa [hvalues] using hvHead
        have hfreeT1 : checkFreevars 0 [] t1 = true := by
          simpa [hnum] using
            ((typeEFreevars.1 tenv tenvE bound t1 hvalue) ⟨hEok, htenvOk.1⟩)
        have hall1 := expTypeAllEnv_extension hext1 hall
        let tenvE' := optBindName name 0 t1 tenvE
        have hEok' : tenvValExpOk tenvE' := by
          cases name with
          | none => simpa [tenvE', optBindName] using hEok
          | some n =>
            simp only [tenvE', optBindName, tenvValExpOk]
            refine ⟨?_, hEok⟩
            simpa [hnum, Nat.zero_add] using hfreeT1
        have hnum' : numTvs tenvE' = 0 := by
          cases name with
          | none => simpa [tenvE', optBindName] using hnum
          | some n => simp [tenvE', optBindName, numTvs, hnum]
        have hall' : typeAllEnv ctMap tenvS1
            { env with v := nsOptBind name (headValue values) env.v }
            { tenv with v := addTenvE tenvE' tenv.v } := by
          cases name with
          | none =>
            simpa [tenvE', optBindName, nsOptBind] using hall1
          | some n =>
            simp only [tenvE', optBindName, nsOptBind, addTenvE]
            refine ⟨hall1.1, ?_⟩
            exact nsAll2_nsBind
              (fun _ v entry => TypeV entry.1 ctMap tenvS1 v entry.2)
              n (headValue values) (0, t1) env.v (addTenvE tenvE tenv.v)
              ⟨hvHead', hall1.2⟩
        have hbody' : TypeE tenv
            (bindTvar 0 (optBindName name 0 t1 tenvE)) body tHead := by
          simpa [bindTvar_zero] using hbody
        have hBodyTypes : TypeEs tenv
            (bindTvar 0 (optBindName name 0 t1 tenvE)) [body] [tHead] :=
          TypeEs.cons tenv
            (bindTvar 0 (optBindName name 0 t1 tenvE)) body [] tHead []
            hbody' (TypeEs.nil tenv
              (bindTvar 0 (optBindName name 0 t1 tenvE)))
        have hbodySound : ExpSound ctMap middle
            { env with v := nsOptBind name (headValue values) env.v } [body] :=
          ihBody middle (.val values) values ⟨boundRun, rfl⟩
        obtain ⟨tenvS2, htypeS2, hext2, hs2Type, hs2Exn, hmatch2⟩ :=
          hbodySound r s' tenv tenvE' [tHead] 0 tenvS1
            ⟨hrun, htenvOk, hEok', hok, hnum', hall', htypeS1,
              by intro hne; exact absurd rfl hne, hBodyTypes⟩
        have hext := storeTypeExtension_trans tenvS tenvS1 tenvS2 ⟨hext1, hext2⟩
        exact ⟨tenvS2, htypeS2, hext, hs2Type.trans hsType1,
          hs2Exn.trans hsExn1, hmatch2⟩

end Flapjack.TypeSound
