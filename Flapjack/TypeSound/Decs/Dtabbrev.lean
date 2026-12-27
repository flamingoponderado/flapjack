module

public import Flapjack.TypeSound.Decs.Common

@[expose] public section

/-! Source type-abbreviation declaration type soundness. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL

/-- A type-abbreviation declaration preserves the type-soundness invariant. -/
theorem noCheck_dtabbrev {σ : Type} (st : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (tvs : List TvarN) (name : TypeN)
    (typ : AstT) :
    NoCheckSound st env [.dtabbrev loc tvs name typ] := by
  intro st' r ctMap tenvS tenv tids tenv' hrun htyped hinv
  have typedD : TypeD false tenv (.dtabbrev loc tvs name typ) tids tenv' :=
    (typeDsSing false tenv (.dtabbrev loc tvs name typ) tids tenv').mp htyped
  obtain ⟨htenvOk, hgood, hcons, hall, htypeS⟩ := hinv
  have htenvOut : tenvOk (extendDecTenv tenv' tenv) :=
    typeDTenvOk false tenv (.dtabbrev loc tvs name typ) tids tenv' ⟨typedD, htenvOk⟩
  cases typedD with
  | abbreviation envT tvsD nameD typD locD free names distinct =>
    simp only [evaluateDecs] at hrun
    obtain ⟨hst, hr⟩ := Prod.mk.inj hrun
    subst st'
    have hr' : r = .val { v := nsEmpty, c := nsEmpty } := by
      rw [← hr]
      rfl
    clear hrun hr
    subst r
    have hNewAll : typeAllEnv ctMap tenvS { v := nsEmpty, c := nsEmpty }
        { v := nsEmpty, c := nsEmpty, t := nsSing name (tvs, typeNameSubst tenv.t typ) } := by
      constructor
      · exact nsAll2_nsEmpty (r := typeCtor ctMap)
      · exact nsAll2_nsEmpty (r := fun (_ : Ident MlString MlString)
          (v : Value) (entry : Nat × SemanticT) => TypeV entry.1 ctMap tenvS v entry.2)
    have hAllVal : typeAllEnv ctMap tenvS env
        (extendDecTenv
          { v := nsEmpty, c := nsEmpty,
            t := nsSing name (tvs, typeNameSubst tenv.t typ) }
          tenv) := by
      obtain ⟨hc, hv⟩ := hall
      refine ⟨?_, ?_⟩
      · simpa [typeAllEnv, extendDecTenv, nsAppend_nsEmpty] using hc
      · simpa [typeAllEnv, extendDecTenv, nsAppend_nsEmpty] using hv
    have hValInv : typeSoundInvariant st (extendDecEnv { v := nsEmpty, c := nsEmpty } env)
        ctMap tenvS (fun _ => False)
        (extendDecTenv
          { v := nsEmpty, c := nsEmpty,
            t := nsSing name (tvs, typeNameSubst tenv.t typ) }
          tenv) := by
      refine ⟨htenvOut, hgood, hcons, ?_, htypeS⟩
      simpa [extendDecEnv_empty_left] using hAllVal
    refine ⟨ctMap, tenvS, weakCT_refl ctMap,
      ctMapTypeIds_diff_self ctMap (fun _ => False),
      storeTypeExtension_refl tenvS, hNewAll, hValInv⟩

end Flapjack.TypeSound
