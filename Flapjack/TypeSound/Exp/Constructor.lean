module

public import Flapjack.TypeSound.Exp.Common

@[expose] public section

/-! Source constructor-expression type-soundness case. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL

/-- A constructor application preserves source typing. -/
theorem expSound_con {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value)
    (name : Option (Ident ModN ConN)) (args : List AstHOL.Exp)
    (ih : doConCheck env.c name args.length = true →
      ExpSound ctMap s env args.reverse) :
    ExpSound ctMap s env [.con name args] := by
  intro r s' tenv tenvE ts tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, hval, htyped⟩ := hprem
  cases htyped with
  | cons _ _ _ tHead tsTail head tail =>
    cases tail
    cases head with
    | constructor localEnv cname es params id ctorArgs types free arity
        typedArgs lookup =>
      have hrevTypes : TypeEs tenv (bindTvar tvs tenvE) args.reverse
          (types.map (typeSubst (typeSubstMap (params.zip ctorArgs)))).reverse := by
        refine (typeEsListRel _ _ tenv (bindTvar tvs tenvE)).mpr ?_
        refine List.forall₂_reverse_iff.mpr ?_
        have h := (typeEsListRel args _ tenv (bindTvar tvs tenvE)).mp typedArgs
        simpa using h
      have hnoVal : tvs ≠ 0 → args.reverse.all isValue = true := by
        intro hne
        have hc := hval hne
        have hArgs : args.all isValue = true := by
          simpa [isValue, isValueList_eq_all] using hc
        rw [List.all_eq_true] at hArgs ⊢
        intro e he
        exact hArgs e (List.mem_reverse.mp he)
      obtain ⟨stamp, hcLookup, _⟩ :=
        (typeEnvConv_thm ctMap env.c tenv.c cname params types () id hall.1).1 lookup
      have hlen : args.length = types.length := by
        have hlen' := typeEsLength tenv (bindTvar tvs tenvE) args
          (types.map (typeSubst (typeSubstMap (params.zip ctorArgs)))) typedArgs
        simpa using hlen'
      have hdo : doConCheck env.c (some cname) args.length = true := by
        simp [doConCheck, hcLookup, hlen]
      have hArgsSound : ExpSound ctMap s env args.reverse := ih hdo
      cases argsRun : evaluate s env args.reverse with
      | mk middle argsResult =>
        simp only [evaluate, hdo, argsRun, ite_true] at hrun
        cases argsResult with
        | err err =>
          obtain ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩ :=
            hArgsSound (.err err) middle tenv tenvE _ tvs tenvS
              ⟨argsRun, htenvOk, hEok, hok, hnum, hall, htypeS, hnoVal, hrevTypes⟩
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
        | val vs =>
          obtain ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩ :=
            hArgsSound (.val vs) middle tenv tenvE _ tvs tenvS
              ⟨argsRun, htenvOk, hEok, hok, hnum, hall, htypeS, hnoVal, hrevTypes⟩
          have hfree : ∀ t ∈ ctorArgs,
              checkFreevars (numTvs (bindTvar tvs tenvE)) [] t = true := by
            intro t ht
            have hfreeAll : ctorArgs.all
                (checkFreevars (numTvs (bindTvar tvs tenvE)) []) = true := by
              simpa using free
            exact List.all_eq_true.mp hfreeAll t ht
          obtain ⟨v, hvbuild, hvtype⟩ :=
            buildConv_type_sound env.c cname vs tvs types ctMap tenvS1
              ctorArgs id tenv.c params tenvE args.length
              ⟨hall.1, hdo, hnum, hfree, arity, hmatch1, lookup⟩
          dsimp only at hrun
          rw [hvbuild] at hrun
          dsimp only at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, ?_⟩
          exact List.Forall₂.cons hvtype List.Forall₂.nil
    | tuple localEnv es types typedArgs =>
      have hrevTypes : TypeEs tenv (bindTvar tvs tenvE) args.reverse types.reverse := by
        refine (typeEsListRel _ _ tenv (bindTvar tvs tenvE)).mpr ?_
        refine List.forall₂_reverse_iff.mpr ?_
        have h := (typeEsListRel args _ tenv (bindTvar tvs tenvE)).mp typedArgs
        simpa using h
      have hnoVal : tvs ≠ 0 → args.reverse.all isValue = true := by
        intro hne
        have hc := hval hne
        have hArgs : args.all isValue = true := by
          simpa [isValue, isValueList_eq_all] using hc
        rw [List.all_eq_true] at hArgs ⊢
        intro e he
        exact hArgs e (List.mem_reverse.mp he)
      have hdo : doConCheck env.c none args.length = true := by
        simp [doConCheck]
      have hArgsSound : ExpSound ctMap s env args.reverse := ih hdo
      cases argsRun : evaluate s env args.reverse with
      | mk middle argsResult =>
        simp only [evaluate, hdo, argsRun, ite_true] at hrun
        cases argsResult with
        | err err =>
          obtain ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩ :=
            hArgsSound (.err err) middle tenv tenvE _ tvs tenvS
              ⟨argsRun, htenvOk, hEok, hok, hnum, hall, htypeS, hnoVal, hrevTypes⟩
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
        | val vs =>
          obtain ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, hmatch1⟩ :=
            hArgsSound (.val vs) middle tenv tenvE _ tvs tenvS
              ⟨argsRun, htenvOk, hEok, hok, hnum, hall, htypeS, hnoVal, hrevTypes⟩
          have hrel : List.Forall₂ (TypeV tvs ctMap tenvS1) vs.reverse types :=
            forall₂_reverse_target hmatch1
          have hv : TypeV tvs ctMap tenvS1 (.conv none vs.reverse) (.app types 9) :=
            TypeV.tuple tvs ctMap tenvS1 vs.reverse types
              ((typeVList_iff tvs ctMap tenvS1 vs.reverse types).mpr hrel)
          simp only [buildConv] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨tenvS1, htypeS1, hext1, hsType1, hsExn1, ?_⟩
          exact List.Forall₂.cons hv List.Forall₂.nil

end Flapjack.TypeSound
