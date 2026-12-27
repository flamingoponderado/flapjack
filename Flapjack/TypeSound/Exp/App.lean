module

public import Flapjack.TypeSound.Exp.Common

@[expose] public section

/-! Source application-expression type-soundness case. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL

private theorem op_of_getOpClass_funApp (op : Op)
    (h : getOpClass op = .funApp) : op = .opapp := by
  cases op with
  | thunkOp t =>
    by_cases ht : t = .forceThunk
    · simp [getOpClass, ht] at h
    · simp [getOpClass, ht] at h
  | _ => simp [getOpClass] at h ⊢

private theorem op_of_getOpClass_force (op : Op)
    (h : getOpClass op = .force) : op = .thunkOp .forceThunk := by
  cases op with
  | thunkOp t =>
    simp [getOpClass] at h ⊢
    exact h
  | _ => simp [getOpClass] at h

private theorem op_of_getOpClass_evalOp (op : Op)
    (h : getOpClass op = .evalOp) : op = .eval := by
  cases op with
  | thunkOp t =>
    by_cases ht : t = .forceThunk
    · simp [getOpClass, ht] at h
    · simp [getOpClass, ht] at h
  | _ => simp [getOpClass] at h ⊢

/-- A source application preserves source typing. -/
theorem expSound_app {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value) (op : Op) (args : List AstHOL.Exp)
    (ihFunApp : ∀ (middle : State σ) (outcome : Result (List Value) Value)
      (values : List Value) (pair : SemEnv Value × AstHOL.Exp)
      (callEnv : SemEnv Value) (body : AstHOL.Exp),
      evaluate s env args.reverse = (middle, outcome) ∧ outcome = .val values ∧
        getOpClass op = .funApp ∧ doOpApp values.reverse = some pair ∧
        pair = (callEnv, body) ∧ middle.clock ≠ 0 →
        ExpSound ctMap (decClock middle) callEnv [body])
    (ihArgs : ExpSound ctMap s env args.reverse) :
    ExpSound ctMap s env [.app op args] := by
  intro r s' tenv tenvE ts tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, hval, htyped⟩ := hprem
  rw [evaluate, (fixClockEvaluate s env args.reverse []).1] at hrun
  cases htyped with
  | cons _ _ _ tHead tsTail head tail =>
    cases tail
    have htvs : tvs = 0 := expTvs_zero_of_not_value hval (by simp [isValue])
    subst htvs
    cases head with
    | app _ _ _ tsArg _ typed operator free =>
      have hrevList : List.Forall₂ (TypeE tenv (bindTvar 0 tenvE)) args.reverse
          tsArg.reverse :=
        List.forall₂_reverse_iff.mpr
          ((typeEsListRel args tsArg tenv (bindTvar 0 tenvE)).mp typed)
      have hrevList' : List.Forall₂ (TypeE tenv tenvE) args.reverse tsArg.reverse := by
        simpa [bindTvar_zero] using hrevList
      have hrevTypes : TypeEs tenv tenvE args.reverse tsArg.reverse :=
        (typeEsListRel _ _ tenv tenvE).mpr hrevList'
      have hNoVal : (0 : Nat) ≠ 0 → args.reverse.all isValue = true :=
        fun hne => absurd rfl hne
      cases argsRun : evaluate s env args.reverse with
      | mk middle argsResult =>
        rw [argsRun] at hrun
        cases argsResult with
        | err err =>
          obtain ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩ :=
            ihArgs (.err err) middle tenv tenvE tsArg.reverse 0 tenvS
              ⟨argsRun, htenvOk, hEok, hok, hnum, hall, htypeS, hNoVal,
                hrevTypes⟩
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
            ihArgs (.val values) middle tenv tenvE tsArg.reverse 0 tenvS
              ⟨argsRun, htenvOk, hEok, hok, hnum, hall, htypeS, hNoVal,
                hrevTypes⟩
          have hrelValues : List.Forall₂ (TypeV 0 ctMap tenvS1) values
              tsArg.reverse := by
            simpa using hmatch1
          have hrelVs : List.Forall₂ (TypeV 0 ctMap tenvS1) values.reverse tsArg :=
            forall₂_reverse_target hrelValues
          dsimp only at hrun
          cases hclass : getOpClass op with
          | funApp =>
            have hop := op_of_getOpClass_funApp op hclass
            have hopType : typeOp .opapp tsArg tHead := by
              simpa [hop] using operator
            obtain ⟨callEnv, body, ctenv, ctenvE, ctenvOk, cenvEok, cnum,
                chAll, cType, hdoSome⟩ :=
              opapp_type_sound ctMap tenvS1 values.reverse tsArg tHead
                ⟨hok.1, hopType, hrelVs⟩
            rw [hclass] at hrun
            dsimp only at hrun
            rw [hdoSome] at hrun
            dsimp only at hrun
            by_cases hclock : middle.clock = 0
            · simp only [hclock, ite_true, timeoutError, Prod.mk.injEq] at hrun
              obtain ⟨rfl, rfl⟩ := hrun
              exact ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, trivial⟩
            · simp only [hclock, ite_false] at hrun
              have hrunBody : evaluate (decClock middle) callEnv [body] = (s', r) := by
                simpa using hrun
              have hBodyTypes : TypeEs ctenv (bindTvar 0 ctenvE) [body] [tHead] := by
                refine TypeEs.cons ctenv (bindTvar 0 ctenvE) body [] tHead [] ?_
                  (TypeEs.nil ctenv (bindTvar 0 ctenvE))
                simpa [bindTvar_zero] using cType
              obtain ⟨tenvS2, htypeS2, hext2, hs2Type, hs2Exn, hmatch2⟩ :=
                ihFunApp middle (.val values) values (callEnv, body) callEnv body
                  ⟨argsRun, rfl, hclass, hdoSome, rfl, hclock⟩
                  r s' ctenv ctenvE [tHead] 0 tenvS1
                  ⟨hrunBody, ctenvOk, cenvEok, hok, by simpa using cnum, chAll,
                    htypeS1, fun hne => absurd rfl hne, hBodyTypes⟩
              refine ⟨tenvS2, htypeS2, ?_, ?_, ?_, ?_⟩
              · exact storeTypeExtension_trans tenvS tenvS1 tenvS2 ⟨hext1, hext2⟩
              · exact hs2Type.trans hsType1
              · exact hs2Exn.trans hsExn1
              · exact hmatch2
          | evalOp =>
            have hop := op_of_getOpClass_evalOp op hclass
            rw [hop] at operator
            simp [typeOp] at operator
          | force =>
            have hop := op_of_getOpClass_force op hclass
            rw [hop] at operator
            simp [typeOp] at operator
          | simple =>
            have hopne : op ≠ .opapp := by
              intro h
              rw [h] at hclass
              simp [getOpClass] at hclass
            have hfree0 : checkFreevars 0 [] tHead = true := by
              simpa [bindTvar_zero, hnum] using free
            obtain ⟨tenvSImpl, store', ffi', res, hextApp, htypeStore',
                hdoApp, hmatchApp⟩ :=
              op_type_sound ctMap tenvS1 values op tsArg tHead middle.refs middle.ffi
                ⟨hok, hopne, htypeS1, operator, hfree0, hrelValues⟩
            rw [hclass] at hrun
            dsimp only at hrun
            rw [hdoApp] at hrun
            dsimp only at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            refine ⟨tenvSImpl, htypeStore', ?_, ?_, ?_, ?_⟩
            · exact storeTypeExtension_trans tenvS tenvS1 tenvSImpl ⟨hext1, hextApp⟩
            · simpa using hsType1
            · simpa using hsExn1
            · cases res with
              | val v =>
                simpa [listResult] using hmatchApp
              | err err =>
                cases err with
                | raise v =>
                  simpa [listResult] using hmatchApp
                | abort a =>
                  cases a with
                  | typeError => exact hmatchApp.elim
                  | timeoutError => exact hmatchApp.elim
                  | ffiError _ => exact trivial

end Flapjack.TypeSound
