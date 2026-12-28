module

public import Flapjack.TypeSound.Decs.Common

@[expose] public section

/-! Source recursive-let declaration type soundness. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.SemanticPrimitivesProps Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL

/-- A recursive `let` declaration preserves the type-soundness invariant. -/
theorem noCheck_dletrec {σ : Type} (st : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs)
    (funs : List (VarN × VarN × AstHOL.Exp)) :
    NoCheckSound st env [.dletrec loc funs] := by
  intro st' r ctMap tenvS tenv tids tenv' hrun htyped hinv
  have typedD : TypeD false tenv (.dletrec loc funs) tids tenv' :=
    (typeDsSing false tenv (.dletrec loc funs) tids tenv').mp htyped
  obtain ⟨htenvOk, hgood, hcons, hall, htypeS⟩ := hinv
  have htenvOut : tenvOk (extendDecTenv tenv' tenv) :=
    typeDTenvOk false tenv (.dletrec loc funs) tids tenv' ⟨typedD, htenvOk⟩
  cases typedD with
  | recursive _ _ bindings tvs _ typed _ =>
    have hdistinctFuns : (funs.map Prod.fst).Nodup :=
      typeFunsDistinct tenv (bindVarList 0 bindings (bindTvar tvs TenvValExp.empty))
        funs bindings typed
    have hnodup : (funs.map fun (name, _, _) => name).Nodup := by
      simpa using hdistinctFuns
    have hello : funs.all (fun (_, _, expr) => everyExp (oneConCheck env.c) expr) = true := by
      have h := (typeE_conCheck ctMap env.c).2.2 tenv
        (bindVarList 0 bindings (bindTvar tvs TenvValExp.empty)) funs bindings typed hall.1
      simpa using h
    have hcond : ((funs.map fun (name, _, _) => name).Nodup &&
        funs.all (fun (_, _, expr) => everyExp (oneConCheck env.c) expr)) = true := by
      simp [hnodup, hello]
    have hrunVal : (st, .val { v := buildRecEnv funs env nsEmpty, c := nsEmpty }) =
        (st', r) := by
      simp only [evaluateDecs, hcond, ite_true] at hrun
      simpa using hrun
    obtain ⟨hst, hr⟩ := Prod.mk.inj hrunVal
    have hst' : st' = st := hst.symm
    have hr' : r = .val { v := buildRecEnv funs env nsEmpty, c := nsEmpty } := hr.symm
    subst st'
    subst r
    have hAllEmpty : typeAllEnv ctMap tenvS env
        { tenv with v := addTenvE TenvValExp.empty tenv.v } := by
      simpa [addTenvE] using hall
    have hrecRel := typeRecfunEnv funs ctMap tenvS tvs tenv TenvValExp.empty env bindings
      ⟨htenvOk, hAllEmpty, trivial, rfl, typed, hdistinctFuns⟩
    let funsMap : List (VarN × Value) :=
      funs.map fun (f, _, _) => (f, Value.recclosure env funs f)
    have hrecEnvEq : buildRecEnv funs env nsEmpty = alistToNs funsMap := by
      rw [buildRecEnv_merge funs () env nsEmpty]
      change nsAppend (alistToNs funsMap) nsEmpty = alistToNs funsMap
      exact (nsAppend_nsEmpty (alistToNs funsMap)).1
    have hVRel : nsAll2 (ModuleName := ModN) (Name := VarN)
        (fun (_ : Ident ModN VarN) (v : Value) (entry : Nat × SemanticT) =>
          TypeV entry.1 ctMap tenvS v entry.2)
        (alistToNs (ModuleName := ModN) funsMap)
        (alistToNs (ModuleName := ModN) (tenvAddTvs tvs bindings)) := by
      apply nsAll2_alistToNs
      simpa [funsMap, tenvAddTvs] using hrecRel
    have hNewAll : typeAllEnv ctMap tenvS
        { v := buildRecEnv funs env nsEmpty, c := nsEmpty }
        ⟨alistToNs (tenvAddTvs tvs bindings), nsEmpty, nsEmpty⟩ := by
      refine ⟨?_, ?_⟩
      · simpa [alistToNs] using
          (nsAll2_nsEmpty (r := typeCtor ctMap)
            (M := ModN) (N := ConN)
            (V := Nat × Stamp) (W := List MlString × List SemanticT × TypeIdent))
      · rw [hrecEnvEq]
        exact hVRel
    have hallVal : typeAllEnv ctMap tenvS
        (extendDecEnv { v := buildRecEnv funs env nsEmpty, c := nsEmpty } env)
        (extendDecTenv ⟨alistToNs (tenvAddTvs tvs bindings), nsEmpty, nsEmpty⟩ tenv) :=
      typeAllEnv_extend ctMap tenvS
        { v := buildRecEnv funs env nsEmpty, c := nsEmpty }
        ⟨alistToNs (tenvAddTvs tvs bindings), nsEmpty, nsEmpty⟩
        env tenv ⟨hNewAll, hall⟩
    have hValInv : typeSoundInvariant st
        (extendDecEnv { v := buildRecEnv funs env nsEmpty, c := nsEmpty } env)
        ctMap tenvS (fun _ => False)
        (extendDecTenv ⟨alistToNs (tenvAddTvs tvs bindings), nsEmpty, nsEmpty⟩ tenv) :=
      ⟨htenvOut, hgood, hcons, hallVal, htypeS⟩
    exact ⟨ctMap, tenvS, weakCT_refl ctMap,
      ctMapTypeIds_diff_self ctMap (fun _ => False), storeTypeExtension_refl tenvS,
      hNewAll, hValInv⟩

end Flapjack.TypeSound
