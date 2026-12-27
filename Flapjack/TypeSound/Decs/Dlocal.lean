module

public import Flapjack.TypeSound.Decs.Common
public import Flapjack.NamespaceProps.LiftLookup

@[expose] public section

/-! Source local declaration type soundness. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL
  Flapjack.EvaluateProps Flapjack.SemanticPrimitivesProps

/-- A local declaration preserves the type-soundness invariant, using the
soundness of its private and public declaration lists. -/
theorem noCheck_dlocal {σ : Type} (st : State σ) (env : SemEnv Value)
    (localDecs decs : List Dec)
    (hloc : NoCheckSound st env localDecs)
    (hpub : ∀ (middle : State σ) (outcome : Result (SemEnv Value) Value)
      (inner : SemEnv Value),
      evaluateDecs st env localDecs = (middle, outcome) ∧ outcome = .val inner →
      NoCheckSound middle (extendDecEnv inner env) decs) :
    NoCheckSound st env [.dlocal localDecs decs] := by
  intro st' r ctMap tenvS tenv tids tenv' hrun htyped hinv
  have typedD : TypeD false tenv (.dlocal localDecs decs) tids tenv' :=
    (typeDsSing false tenv (.dlocal localDecs decs) tids tenv').mp htyped
  obtain ⟨htenvOk, hgood, hcons, hall, htypeS⟩ := hinv
  have htenvOut : tenvOk (extendDecTenv tenv' tenv) :=
    typeDTenvOk false tenv (.dlocal localDecs decs) tids tenv' ⟨typedD, htenvOk⟩
  cases typedD with
  | local_ _ _ _ env1 _ ids1 ids2 first second disjoint =>
    have hinvUnion : typeSoundInvariant st env ctMap tenvS
        (unionTypeIds ids1 ids2) tenv :=
      ⟨htenvOk, hgood, hcons, hall, htypeS⟩
    have hinv1 : typeSoundInvariant st env ctMap tenvS ids1 tenv :=
      typeSoundInvariant_union st env ctMap tenvS ids1 ids2 tenv hinvUnion
    rw [evaluateDecs_local] at hrun
    cases hLocalRun : evaluateDecs st env localDecs with
    | mk st1 r1 =>
      rw [hLocalRun] at hrun
      dsimp only at hrun
      cases r1 with
      | err e =>
        dsimp only at hrun
        obtain ⟨hst, hr⟩ := Prod.mk.inj hrun
        subst st'
        have hr' : r = .err e := hr.symm
        clear hrun hr
        subst r
        obtain ⟨ctMap1, tenvS1, hweak1, hdiff1, hext1, hcase⟩ :=
          hloc st1 (.err e) ctMap tenvS tenv ids1 env1 hLocalRun first hinv1
        have hdiffUnion : (ctMapTypeIds ctMap1 \ ctMapTypeIds ctMap) ⊆
            (unionTypeIds ids1 ids2 : Set Nat) :=
          fun id hid => Or.inl (hdiff1 hid)
        cases e with
        | raise err_v =>
          dsimp only at hcase ⊢
          exact ⟨ctMap1, tenvS1, hweak1, hdiffUnion, hext1, hcase⟩
        | abort a =>
          cases a with
          | typeError =>
            dsimp only at hcase ⊢
          | timeoutError =>
            dsimp only at hcase ⊢
            exact ⟨ctMap1, tenvS1, hweak1, hdiffUnion, hext1, trivial⟩
          | ffiError ev =>
            dsimp only at hcase ⊢
            exact ⟨ctMap1, tenvS1, hweak1, hdiffUnion, hext1, trivial⟩
      | val inner =>
        dsimp only at hrun
        obtain ⟨ctMap1, tenvS1, hweak1, hdiff1, hext1, hcase⟩ :=
          hloc st1 (.val inner) ctMap tenvS tenv ids1 env1 hLocalRun first hinv1
        dsimp only at hcase
        obtain ⟨hInnerAll, hInnerInv⟩ := hcase
        obtain ⟨hInnerTenvOk, hInnerGood, hInnerCons, hInnerAllVal, hInnerTypeS⟩ :=
          hInnerInv
        have hconsTail : consistentCtMap st1 ids2 ctMap1 :=
          consistentCtMap_of_rangeDiff hcons hInnerCons hdiff1 disjoint
        have hTailInv : typeSoundInvariant st1 (extendDecEnv inner env)
            ctMap1 tenvS1 ids2 (extendDecTenv env1 tenv) :=
          ⟨hInnerTenvOk, hInnerGood, hconsTail, hInnerAllVal, hInnerTypeS⟩
        have hPubSound := hpub st1 (.val inner) inner ⟨hLocalRun, rfl⟩
        obtain ⟨ctMap2, tenvS2, hweak2, hdiff2, hext2, hpubCase⟩ :=
          hPubSound st' r ctMap1 tenvS1 (extendDecTenv env1 tenv) ids2 tenv'
            hrun second hTailInv
        have hweakTotal : weakCT ctMap2 ctMap := weakCT_trans ⟨hweak2, hweak1⟩
        have hextTotal : storeTypeExtension tenvS tenvS2 :=
          storeTypeExtension_trans tenvS tenvS1 tenvS2 ⟨hext1, hext2⟩
        have hdiffTotal : (ctMapTypeIds ctMap2 \ ctMapTypeIds ctMap) ⊆
            (unionTypeIds ids1 ids2 : Set Nat) :=
          rangeDiff_trans hdiff1 hdiff2
        have hOldAll : typeAllEnv ctMap2 tenvS2 env tenv :=
          typeAllEnv_weakening ctMap tenvS tenv env ctMap2 tenvS2
            ⟨hweakTotal, storeTypeExtension_weakS tenvS tenvS2 hextTotal, hall⟩
        cases r with
        | val env2 =>
          dsimp only at hpubCase
          obtain ⟨hPubAll, hPubInv⟩ := hpubCase
          obtain ⟨hPubTenvOk, hPubGood, hPubCons, hPubAllVal, hPubTypeS⟩ := hPubInv
          have hAllFinal : typeAllEnv ctMap2 tenvS2 (extendDecEnv env2 env)
              (extendDecTenv tenv' tenv) :=
            typeAllEnv_extend ctMap2 tenvS2 env2 tenv' env tenv
              ⟨hPubAll, hOldAll⟩
          have hValInv : typeSoundInvariant st' (extendDecEnv env2 env)
              ctMap2 tenvS2 (fun _ => False) (extendDecTenv tenv' tenv) :=
            ⟨htenvOut, hPubGood, hPubCons, hAllFinal, hPubTypeS⟩
          exact ⟨ctMap2, tenvS2, hweakTotal, hdiffTotal, hextTotal,
            hPubAll, hValInv⟩
        | err e =>
          cases e with
          | raise err_v =>
            dsimp only at hpubCase ⊢
            obtain ⟨hv, hPubInv⟩ := hpubCase
            obtain ⟨hPubTenvOk, hPubGood, hPubCons, hPubAllVal, hPubTypeS⟩ := hPubInv
            have hErrInv : typeSoundInvariant st' env ctMap2 tenvS2
                (fun _ => False) tenv :=
              ⟨htenvOk, hPubGood, hPubCons, hOldAll, hPubTypeS⟩
            exact ⟨ctMap2, tenvS2, hweakTotal, hdiffTotal, hextTotal,
              hv, hErrInv⟩
          | abort a =>
            cases a with
            | typeError =>
              dsimp only at hpubCase ⊢
            | timeoutError =>
              dsimp only at hpubCase ⊢
              exact ⟨ctMap2, tenvS2, hweakTotal, hdiffTotal, hextTotal, trivial⟩
            | ffiError ev =>
              dsimp only at hpubCase ⊢
              exact ⟨ctMap2, tenvS2, hweakTotal, hdiffTotal, hextTotal, trivial⟩

end Flapjack.TypeSound
