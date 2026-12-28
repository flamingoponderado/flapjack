module

public import Flapjack.TypeSound.Decs.Common
public import Flapjack.NamespaceProps.LiftLookup

@[expose] public section

/-! Source module declaration type soundness. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL
  Flapjack.EvaluateProps Flapjack.SemanticPrimitivesProps

/-- A module declaration preserves the type-soundness invariant, using the
type soundness of the module's declaration list. -/
theorem noCheck_dmod {σ : Type} (st : State σ) (env : SemEnv Value)
    (name : ModN) (decs : List Dec) (hdecs : NoCheckSound st env decs) :
    NoCheckSound st env [.dmod name decs] := by
  intro st' r ctMap tenvS tenv tids tenv' hrun htyped hinv
  have typedD : TypeD false tenv (.dmod name decs) tids tenv' :=
    (typeDsSing false tenv (.dmod name decs) tids tenv').mp htyped
  obtain ⟨htenvOk, hgood, hcons, hall, htypeS⟩ := hinv
  have htenvOut : tenvOk (extendDecTenv tenv' tenv) :=
    typeDTenvOk false tenv (.dmod name decs) tids tenv' ⟨typedD, htenvOk⟩
  have hinv' : typeSoundInvariant st env ctMap tenvS tids tenv :=
    ⟨htenvOk, hgood, hcons, hall, htypeS⟩
  cases typedD with
  | module_ _ _ _ _ newEnv typedSub =>
    simp only [evaluateDecs] at hrun
    cases hInner : evaluateDecs st env decs with
    | mk st1 r1 =>
      rw [hInner] at hrun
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
          hdecs st1 (.err e) ctMap tenvS tenv tids newEnv hInner typedSub hinv'
        cases e with
        | raise err_v =>
          dsimp only at hcase ⊢
          exact ⟨ctMap1, tenvS1, hweak1, hdiff1, hext1, hcase⟩
        | abort a =>
          cases a with
          | typeError =>
            dsimp only at hcase ⊢
          | timeoutError =>
            dsimp only at hcase ⊢
            exact ⟨ctMap1, tenvS1, hweak1, hdiff1, hext1, trivial⟩
          | ffiError ev =>
            dsimp only at hcase ⊢
            exact ⟨ctMap1, tenvS1, hweak1, hdiff1, hext1, trivial⟩
      | val inner =>
        dsimp only at hrun
        obtain ⟨hst, hr⟩ := Prod.mk.inj hrun
        subst st'
        have hr' : r = .val
            { v := nsLift name inner.v, c := nsLift name inner.c } := hr.symm
        clear hrun hr
        subst r
        obtain ⟨ctMap1, tenvS1, hweak1, hdiff1, hext1, hcase⟩ :=
          hdecs st1 (.val inner) ctMap tenvS tenv tids newEnv hInner typedSub hinv'
        dsimp only at hcase
        obtain ⟨hInnerAll, hInnerInv⟩ := hcase
        obtain ⟨hInnerTenvOk, hInnerGood, hInnerCons, hInnerAllInv, hInnerTypeS⟩ :=
          hInnerInv
        have hLiftC : nsAll2 (typeCtor ctMap1)
            (nsLift name inner.c) (nsLift name newEnv.c) := by
          rw [nsAll2_nsLift]
          exact hInnerAll.1
        have hLiftV : nsAll2 (fun (_ : Ident MlString MlString)
            (v : Value) (entry : Nat × SemanticT) =>
              TypeV entry.1 ctMap1 tenvS1 v entry.2)
            (nsLift name inner.v) (nsLift name newEnv.v) := by
          rw [nsAll2_nsLift]
          exact hInnerAll.2
        have hNewAll : typeAllEnv ctMap1 tenvS1
            { v := nsLift name inner.v, c := nsLift name inner.c }
            (tenvLift name newEnv) :=
          ⟨hLiftC, hLiftV⟩
        have hOldAll : typeAllEnv ctMap1 tenvS1 env tenv :=
          typeAllEnv_weakening ctMap tenvS tenv env ctMap1 tenvS1
            ⟨hweak1, storeTypeExtension_weakS tenvS tenvS1 hext1, hall⟩
        have hAllInv : typeAllEnv ctMap1 tenvS1
            (extendDecEnv
              { v := nsLift name inner.v, c := nsLift name inner.c } env)
            (extendDecTenv (tenvLift name newEnv) tenv) :=
          typeAllEnv_extend ctMap1 tenvS1
            { v := nsLift name inner.v, c := nsLift name inner.c }
            (tenvLift name newEnv) env tenv ⟨hNewAll, hOldAll⟩
        have hValInv : typeSoundInvariant st1
            (extendDecEnv
              { v := nsLift name inner.v, c := nsLift name inner.c } env)
            ctMap1 tenvS1 (fun _ => False)
            (extendDecTenv (tenvLift name newEnv) tenv) :=
          ⟨htenvOut, hInnerGood, hInnerCons, hAllInv, hInnerTypeS⟩
        exact ⟨ctMap1, tenvS1, hweak1, hdiff1, hext1, hNewAll, hValInv⟩

end Flapjack.TypeSound
