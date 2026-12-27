module

public import Flapjack.TypeSound.Exp.Common

@[expose] public section

/-! Source recursive-let type-soundness case. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL Flapjack.TypeSysProps
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
  Flapjack.HolFiniteMapExact Flapjack.TypeSoundInvariants Flapjack.EvaluateHOL
  Flapjack.SemanticPrimitivesProps

/-- A recursive let-binding preserves source typing. -/
theorem expSound_letrec {σ : Type}
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (s : State σ) (env : SemEnv Value)
    (funs : List (VarN × VarN × AstHOL.Exp)) (body : AstHOL.Exp)
    (ih : (funs.map fun (name, _, _) => name).Nodup →
      ExpSound ctMap s { env with v := buildRecEnv funs env env.v } [body]) :
    ExpSound ctMap s env [.letrec funs body] := by
  intro r s' tenv tenvE ts tvs tenvS hprem
  obtain ⟨hrun, htenvOk, hEok, hok, hnum, hall, htypeS, hval, htyped⟩ := hprem
  cases htyped with
  | cons _ _ _ tHead tsTail head tail =>
    cases tail
    have htvs : tvs = 0 := expTvs_zero_of_not_value hval (by simp [isValue])
    subst htvs
    cases head with
    | letrec _ _ _ _ bindings functions bodyTyped =>
      have hbt : bindTvar 0 tenvE = tenvE := bindTvar_zero tenvE
      rw [hbt] at functions bodyTyped
      have hdistinct : (funs.map fun (name, _, _) => name).Nodup := by
        have h := typeFunsDistinct tenv (bindVarList 0 bindings tenvE) funs bindings
          functions
        simpa using h
      have hbodySound := ih hdistinct
      have hrecEnv : buildRecEnv funs env env.v =
          nsBindList (funs.map fun (f, _, _) =>
            (f, Value.recclosure env funs f)) env.v := by
        rw [buildRecEnv_merge funs () env env.v, nsAppend_to_nsBindList]
      let tenvE' := bindVarList 0 bindings tenvE
      have htenvAdd : addTenvE tenvE' tenv.v =
          nsBindList (bindings.map fun (x, t) => (x, (0, t)))
            (addTenvE tenvE tenv.v) :=
        addTenvE_bvl 0 bindings tenvE tenv.v
      have hEok' : tenvValExpOk tenvE' :=
        tenvValExpOkBvlFuns funs bindings tenv bindings () tenvE
          ⟨by simpa [hbt] using functions, hEok⟩
      have hnum' : numTvs tenvE' = 0 := by
        rw [numTvsBindVarList]
        exact hnum
      have hrecType := typeRecfunEnv funs ctMap tenvS 0 tenv tenvE env bindings
        ⟨htenvOk, hall, hEok, hnum, by simpa [hbt] using functions, hdistinct⟩
      have hallV : nsAll2 (fun _ v entry => TypeV entry.1 ctMap tenvS v entry.2)
          (nsBindList (funs.map fun (f, _, _) =>
            (f, Value.recclosure env funs f)) env.v)
          (nsBindList (bindings.map fun (x, t) => (x, (0, t)))
            (addTenvE tenvE tenv.v)) :=
        nsAll2_nsBindList (fun _ v entry => TypeV entry.1 ctMap tenvS v entry.2)
          (funs.map fun (f, _, _) => (f, Value.recclosure env funs f))
          (bindings.map fun (x, t) => (x, (0, t))) env.v (addTenvE tenvE tenv.v)
          ⟨hrecType, hall.2⟩
      have hall' : typeAllEnv ctMap tenvS
          { env with v := buildRecEnv funs env env.v }
          { tenv with v := addTenvE tenvE' tenv.v } := by
        refine ⟨hall.1, ?_⟩
        rw [hrecEnv, htenvAdd]
        exact hallV
      have hBodyTypes : TypeEs tenv (bindTvar 0 tenvE') [body] [tHead] := by
        refine TypeEs.cons tenv (bindTvar 0 tenvE') body [] tHead [] ?_
          (TypeEs.nil tenv (bindTvar 0 tenvE'))
        simpa [tenvE', bindTvar_zero] using bodyTyped
      simp only [evaluate, hdistinct, ite_true] at hrun
      obtain ⟨tenvS2, htypeS2, hext2, hs2Type, hs2Exn, hmatch2⟩ :=
        hbodySound r s' tenv tenvE' [tHead] 0 tenvS
          ⟨hrun, htenvOk, hEok', hok, hnum', hall', htypeS,
            fun hne => absurd rfl hne, hBodyTypes⟩
      exact ⟨tenvS2, htypeS2, hext2, hs2Type, hs2Exn, hmatch2⟩

end Flapjack.TypeSound
