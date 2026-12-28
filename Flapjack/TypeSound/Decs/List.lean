module

public import Flapjack.TypeSound.Decs.Common

@[expose] public section

/-! List cases of source declaration type soundness. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL
  Flapjack.EvaluateProps Flapjack.SemanticPrimitivesProps

/-- The empty declaration list preserves the type-soundness invariant. -/
theorem noCheck_nil {σ : Type} (st : State σ) (env : SemEnv Value) :
    NoCheckSound st env [] := by
  intro st' r ctMap tenvS tenv tids tenv' hrun htyped hinv
  obtain ⟨htenvOk, hgood, hcons, hall, htypeS⟩ := hinv
  have htyped' := htyped
  cases htyped' with
  | nil =>
    simp only [evaluateDecs] at hrun
    obtain ⟨hst, hr⟩ := Prod.mk.inj hrun
    subst st'
    have hr' : r = .val { v := nsEmpty, c := nsEmpty } := by
      rw [← hr]
      rfl
    clear hrun hr
    subst r
    have hNewAll : typeAllEnv ctMap tenvS { v := nsEmpty, c := nsEmpty }
        ⟨nsEmpty, nsEmpty, nsEmpty⟩ := by
      constructor
      · exact nsAll2_nsEmpty (r := typeCtor ctMap)
      · exact nsAll2_nsEmpty (r := fun (_ : Ident MlString MlString)
          (v : Value) (entry : Nat × SemanticT) => TypeV entry.1 ctMap tenvS v entry.2)
    have hAllInv : typeAllEnv ctMap tenvS
        (extendDecEnv { v := nsEmpty, c := nsEmpty } env)
        (extendDecTenv ⟨nsEmpty, nsEmpty, nsEmpty⟩ tenv) :=
      typeAllEnv_extend ctMap tenvS { v := nsEmpty, c := nsEmpty }
        ⟨nsEmpty, nsEmpty, nsEmpty⟩ env tenv ⟨hNewAll, hall⟩
    have htenvOut : tenvOk (extendDecTenv ⟨nsEmpty, nsEmpty, nsEmpty⟩ tenv) := by
      simpa [extendDecTenv, nsAppend_nsEmpty] using htenvOk
    have hValInv : typeSoundInvariant st (extendDecEnv { v := nsEmpty, c := nsEmpty } env)
        ctMap tenvS (fun _ => False) (extendDecTenv ⟨nsEmpty, nsEmpty, nsEmpty⟩ tenv) :=
      ⟨htenvOut, hgood, hcons, hAllInv, htypeS⟩
    refine ⟨ctMap, tenvS, weakCT_refl ctMap,
      ctMapTypeIds_diff_self ctMap (fun _ => False),
      storeTypeExtension_refl tenvS, hNewAll, hValInv⟩

/-- A nonempty declaration list splits into its head declaration and tail. -/
theorem noCheck_cons {σ : Type} (st : State σ) (env : SemEnv Value)
    (first second : Dec) (rest : List Dec)
    (hhead : NoCheckSound st env [first])
    (htail : ∀ (middle : State σ) (outcome : Result (SemEnv Value) Value)
      (inner : SemEnv Value),
      evaluateDecs st env [first] = (middle, outcome) ∧ outcome = .val inner →
      NoCheckSound middle (extendDecEnv inner env) (second :: rest)) :
    NoCheckSound st env (first :: second :: rest) := by
  intro st' r ctMap tenvS tenv tids tenv' hrun htyped hinv
  obtain ⟨htenvOk, hgood, hcons, hall, htypeS⟩ := hinv
  have htyped' := htyped
  cases htyped' with
  | cons _ _ _ env1 env2 ids1 ids2 head tail disjoint =>
    have hinvUnion : typeSoundInvariant st env ctMap tenvS
        (unionTypeIds ids1 ids2) tenv :=
      ⟨htenvOk, hgood, hcons, hall, htypeS⟩
    rw [evaluateDecs_cons st env first (second :: rest)] at hrun
    dsimp only at hrun
    cases hFirst : evaluateDecs st env [first] with
    | mk st1 r1 =>
      rw [hFirst] at hrun
      dsimp only at hrun
      cases r1 with
      | err e =>
        dsimp only at hrun
        obtain ⟨hst, hr⟩ := Prod.mk.inj hrun
        subst st'
        have hr' : r = .err e := hr.symm
        clear hrun hr
        subst r
        have htypedHead : TypeDs false tenv [first] ids1 env1 :=
          (typeDsSing false tenv first ids1 env1).mpr head
        have hinv1 : typeSoundInvariant st env ctMap tenvS ids1 tenv :=
          typeSoundInvariant_union st env ctMap tenvS ids1 ids2 tenv hinvUnion
        obtain ⟨ctMap1, tenvS1, hweak1, hdiff1, hext1, hcase⟩ :=
          hhead st1 (.err e) ctMap tenvS tenv ids1 env1 hFirst htypedHead hinv1
        have hdiffUnion : (ctMapTypeIds ctMap1 \ ctMapTypeIds ctMap) ⊆
            (unionTypeIds ids1 ids2 : Set Nat) :=
          fun id hid => Or.inl (hdiff1 hid)
        cases e with
        | raise err_v =>
          dsimp only at hcase
          exact ⟨ctMap1, tenvS1, hweak1, hdiffUnion, hext1, hcase.1, hcase.2⟩
        | abort a =>
          cases a with
          | typeError => exact hcase.elim
          | timeoutError =>
            exact ⟨ctMap1, tenvS1, hweak1, hdiffUnion, hext1, trivial⟩
          | ffiError ev =>
            exact ⟨ctMap1, tenvS1, hweak1, hdiffUnion, hext1, trivial⟩
      | val inner =>
        dsimp only at hrun
        cases hRest : evaluateDecs st1 (extendDecEnv inner env) (second :: rest) with
        | mk st2 r2 =>
          rw [hRest] at hrun
          dsimp only at hrun
          obtain ⟨hst, hr⟩ := Prod.mk.inj hrun
          subst st'
          have htypedHead : TypeDs false tenv [first] ids1 env1 :=
            (typeDsSing false tenv first ids1 env1).mpr head
          have hinv1 : typeSoundInvariant st env ctMap tenvS ids1 tenv :=
            typeSoundInvariant_union st env ctMap tenvS ids1 ids2 tenv hinvUnion
          obtain ⟨ctMap1, tenvS1, hweak1, hdiff1, hext1, hheadCase⟩ :=
            hhead st1 (.val inner) ctMap tenvS tenv ids1 env1 hFirst htypedHead hinv1
          dsimp only at hheadCase
          obtain ⟨hAllHead, hHeadInv⟩ := hheadCase
          obtain ⟨hHeadTenvOk, hHeadGood, hHeadCons, hHeadAll, hHeadTypeS⟩ := hHeadInv
          have hconsTail : consistentCtMap st1 ids2 ctMap1 :=
            consistentCtMap_of_rangeDiff hcons hHeadCons hdiff1 disjoint
          have hTailInv : typeSoundInvariant st1 (extendDecEnv inner env)
              ctMap1 tenvS1 ids2 (extendDecTenv env1 tenv) :=
            ⟨hHeadTenvOk, hHeadGood, hconsTail, hHeadAll, hHeadTypeS⟩
          have hTailSound : NoCheckSound st1 (extendDecEnv inner env) (second :: rest) :=
            htail st1 (.val inner) inner ⟨hFirst, rfl⟩
          obtain ⟨ctMap2, tenvS2, hweak2, hdiff2, hext2, htailCase⟩ :=
            hTailSound st2 r2 ctMap1 tenvS1 (extendDecTenv env1 tenv) ids2 env2
              hRest tail hTailInv
          have hweakTotal : weakCT ctMap2 ctMap := weakCT_trans ⟨hweak2, hweak1⟩
          have hextTotal : storeTypeExtension tenvS tenvS2 :=
            storeTypeExtension_trans tenvS tenvS1 tenvS2 ⟨hext1, hext2⟩
          have hdiffTotal : (ctMapTypeIds ctMap2 \ ctMapTypeIds ctMap) ⊆
              (unionTypeIds ids1 ids2 : Set Nat) :=
            rangeDiff_trans hdiff1 hdiff2
          have hOldAll : typeAllEnv ctMap2 tenvS2 env tenv :=
            typeAllEnv_weakening ctMap tenvS tenv env ctMap2 tenvS2
              ⟨hweakTotal, storeTypeExtension_weakS tenvS tenvS2 hextTotal, hall⟩
          cases r2 with
          | err e =>
            dsimp only [combineDecResult] at hr
            have hr' : r = .err e := hr.symm
            clear hrun hr
            subst r
            cases e with
            | raise err_v =>
              dsimp only at htailCase
              obtain ⟨hvTail, hTailErrInv⟩ := htailCase
              obtain ⟨hTailTenvOk, hTailGood, hTailCons, hTailAll, hTailTypeS⟩ :=
                hTailErrInv
              have hErrInv : typeSoundInvariant st2 env ctMap2 tenvS2
                  (fun _ => False) tenv :=
                ⟨htenvOk, hTailGood, hTailCons, hOldAll, hTailTypeS⟩
              exact ⟨ctMap2, tenvS2, hweakTotal, hdiffTotal, hextTotal,
                hvTail, hErrInv⟩
            | abort a =>
              cases a with
              | typeError => exact htailCase.elim
              | timeoutError =>
                exact ⟨ctMap2, tenvS2, hweakTotal, hdiffTotal, hextTotal, trivial⟩
              | ffiError ev =>
                exact ⟨ctMap2, tenvS2, hweakTotal, hdiffTotal, hextTotal, trivial⟩
          | val env2Run =>
            dsimp only [combineDecResult] at hr
            have hr' : r = .val (extendDecEnv env2Run inner) := hr.symm
            clear hrun hr
            subst r
            obtain ⟨hTailAll, hTailInv⟩ := htailCase
            obtain ⟨hTailTenvOk, hTailGood, hTailCons, hTailAllInv, hTailTypeS⟩ := hTailInv
            have hHeadAllWeakened : typeAllEnv ctMap2 tenvS2 inner env1 :=
              typeAllEnv_weakening ctMap1 tenvS1 env1 inner ctMap2 tenvS2
                ⟨hweak2, storeTypeExtension_weakS tenvS1 tenvS2 hext2, hAllHead⟩
            have hAllRval : typeAllEnv ctMap2 tenvS2 (extendDecEnv env2Run inner)
                (extendDecTenv env2 env1) :=
              typeAllEnv_extend ctMap2 tenvS2 env2Run env2 inner env1
                ⟨hTailAll, hHeadAllWeakened⟩
            have hAllInv : typeAllEnv ctMap2 tenvS2
                (extendDecEnv (extendDecEnv env2Run inner) env)
                (extendDecTenv (extendDecTenv env2 env1) tenv) := by
              have := typeAllEnv_extend ctMap2 tenvS2 (extendDecEnv env2Run inner)
                (extendDecTenv env2 env1) env tenv ⟨hAllRval, hOldAll⟩
              simpa [extendDecEnv_assoc, extendDecTenv_assoc] using this
            have htenvOut : tenvOk
                (extendDecTenv (extendDecTenv env2 env1) tenv) := by
              simpa [extendDecTenv_assoc] using hTailTenvOk
            have hValInv : typeSoundInvariant st2
                (extendDecEnv (extendDecEnv env2Run inner) env)
                ctMap2 tenvS2 (fun _ => False)
                (extendDecTenv (extendDecTenv env2 env1) tenv) :=
              ⟨htenvOut, hTailGood, hTailCons, hAllInv, hTailTypeS⟩
            exact ⟨ctMap2, tenvS2, hweakTotal, hdiffTotal, hextTotal,
              hAllRval, hValInv⟩

end Flapjack.TypeSound
