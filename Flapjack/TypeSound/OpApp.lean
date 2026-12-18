module

public import Flapjack.TypeSysProps.Weakening
public import Flapjack.TypeSysProps.TypingLists
public import Flapjack.TypeSysProps.ValueTypingFreevars
public import Flapjack.NamespaceProps.AlistAll2
public import Flapjack.NamespaceProps.Sub
public import Flapjack.SemanticPrimitivesProps.RecursiveFunctions
public import Flapjack.SemanticPrimitivesProps.OpApp
public import Flapjack.SemanticPrimitivesHOL.Operations

@[expose] public section

/-! Source closure application preserves typing. This is the counterpart of
`opapp_type_sound` from `typeSoundScript.sml`, whose proof needs the closure
and recursive-closure weakening lemmas (`type_v_freevars`,
`tenv_val_exp_ok_bvl_funs`, `type_recfun_env`) from the typing-lists and
weakening modules, so the declaration is kept in its own module rather than in
`TypeSound/Basic.lean`. -/
namespace Flapjack.TypeSound
open Flapjack Flapjack.TypeSystemHOL Flapjack.Basis.Pure.MlString Flapjack.HolFiniteMapExact
  Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.TypeSoundInvariants
  Flapjack.TypeSysProps Flapjack.AstHOL Flapjack.SemanticPrimitivesProps

/-- Original `opapp_type_sound` (`typeSoundScript.sml:439`): applying a typed
closure or recursive closure to a typed argument yields a typed expression
under the extended local environment. The source's three-conjunct premise is
kept as one hypothesis and its six-conjunct conclusion as one conjunction. -/
@[hol "cakeml/semantics/proofs/typeSoundScript.sml" "opapp_type_sound"
  (fmap_as_finite_support_parameters := [ctMap, tenvS])]
theorem opapp_type_sound
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent))
    (tenvS : HolFiniteMapExact Nat StoreT) (vs : List Value) (ts : List SemanticT)
    (t : SemanticT)
    (h : ctMapOk ctMap ∧ typeOp .opapp ts t ∧
      List.Forall₂ (TypeV 0 ctMap tenvS) vs ts) :
    ∃ (env : SemEnv Value) (e : AstHOL.Exp) (tenv : TypeEnv) (tenvE : TenvValExp),
      tenvOk tenv ∧ tenvValExpOk tenvE ∧ numTvs tenvE = 0 ∧
      typeAllEnv ctMap tenvS env { tenv with v := addTenvE tenvE tenv.v } ∧
      TypeE tenv tenvE e t ∧ doOpApp vs = some (env, e) := by
  obtain ⟨hok, hop, hvs⟩ := h
  rcases ts with _ | ⟨t₁, ts⟩
  · simp [typeOp] at hop
  · rcases ts with _ | ⟨t₂, ts⟩
    · simp [typeOp] at hop
    · rcases ts with _ | ⟨t₃, ts⟩
      · simp only [typeOp] at hop
        rcases vs with _ | ⟨v₁, vs⟩
        · nomatch hvs
        · rcases vs with _ | ⟨v₂, vs⟩
          · nomatch hvs
          · rcases vs with _ | ⟨v₃, vs⟩
            · cases hvs with
              | cons hvt₁ hvs₂ =>
                cases hvs₂ with
                | cons hvt₂ hvs₃ =>
                  cases hvs₃
                  rw [hop] at hvt₁
                  obtain ⟨-, -, -, -, -, -, -, hfn, -, -, -, -⟩ :=
                    primCanonicalValues 0 ctMap tenvS v₁ [t₁, t₂] t₂ t [] t
                  rcases hfn hvt₁ hok with ⟨env, n, e, rfl⟩ | ⟨env, funs, n, rfl⟩
                  · cases hvt₁ with
                    | closure _ _ _ _ tenv localEnv _ _ _ _ tenvOk localOk closed
                        constructors values free bodyType =>
                      have hbt : bindTvar 0 localEnv = localEnv := by simp [bindTvar]
                      rw [hbt] at bodyType
                      refine ⟨{ env with v := nsBind n v₂ env.v }, e, tenv,
                        .bindName n 0 t₂ localEnv, tenvOk, ?_, ?_, ?_, ?_, ?_⟩
                      · simp only [tenvValExpOk, Nat.zero_add]
                        exact ⟨by simpa [closed] using typeVFreevars 0 ctMap tenvS v₂ t₂ hvt₂,
                          localOk⟩
                      · simp only [numTvs, closed]
                      · refine ⟨constructors, ?_⟩
                        simp only [addTenvE]
                        exact nsAll2_nsBind
                          (fun _ v entry => TypeV entry.1 ctMap tenvS v entry.2) n v₂ (0, t₂)
                          env.v (addTenvE localEnv tenv.v)
                          ⟨hvt₂, (typeVEnv_iff ctMap tenvS env.v (addTenvE localEnv tenv.v)).mp
                            values⟩
                      · exact bodyType
                      · simp [doOpApp]
                  · cases hvt₁ with
                    | recclosure _ _ _ _ funs _ _ tenv localEnv bindings tenvOk localOk closed
                        constructors values typed lookup distinct member =>
                      have hbt : bindTvar 0 localEnv = localEnv := by simp [bindTvar]
                      rw [hbt] at typed
                      obtain ⟨n', e, hfind⟩ :=
                        typeFunsFindRecfun n funs bindings tenv
                          (bindVarList 0 bindings (bindTvar 0 localEnv)) (Tfn t₂ t)
                          ⟨lookup, typed⟩
                      obtain ⟨bodyType, hfree⟩ :=
                        typeRecfunLookup n funs n' e tenv
                          (bindVarList 0 bindings (bindTvar 0 localEnv)) bindings t₂ t
                          ⟨hfind, typed, lookup⟩
                      rw [hbt] at bodyType
                      have hnumB : numTvs (bindVarList 0 bindings (bindTvar 0 localEnv)) = 0 := by
                        rw [numTvsBindVarList]
                        exact closed
                      have hall : typeAllEnv ctMap tenvS env
                          { tenv with v := addTenvE (bindTvar 0 localEnv) tenv.v } :=
                        ⟨constructors,
                          (typeVEnv_iff ctMap tenvS env.v (addTenvE localEnv tenv.v)).mp values⟩
                      have hvalOkB :
                          tenvValExpOk (bindVarList 0 bindings (bindTvar 0 localEnv)) :=
                        tenvValExpOkBvlFuns funs bindings tenv bindings () localEnv
                          ⟨typed, localOk⟩
                      refine ⟨{ env with v := nsBind n' v₂ (buildRecEnv funs env env.v) }, e, tenv,
                        .bindName n' 0 t₂ (bindVarList 0 bindings (bindTvar 0 localEnv)),
                        tenvOk, ?_, ?_, ?_, ?_, ?_⟩
                      · simp only [tenvValExpOk, Nat.zero_add, hnumB]
                        refine ⟨?_, hvalOkB⟩
                        simp only [checkFreevars, checkFreevarsList, Bool.and_eq_true,
                          hnumB] at hfree
                        exact hfree.1
                      · simp only [numTvs, hnumB]
                      · refine ⟨constructors, ?_⟩
                        simp only [addTenvE]
                        have hbvl : addTenvE (bindVarList 0 bindings (bindTvar 0 localEnv)) tenv.v =
                            nsBindList (bindings.map fun (x, ty) => (x, (0, ty)))
                              (addTenvE localEnv tenv.v) :=
                          addTenvE_bvl 0 bindings (bindTvar 0 localEnv) tenv.v
                        rw [hbvl]
                        have hrec : buildRecEnv funs env env.v =
                            nsBindList (funs.map fun (f, _, _) =>
                              (f, Value.recclosure env funs f)) env.v := by
                          rw [buildRecEnv_merge funs () env env.v, nsAppend_to_nsBindList]
                        rw [hrec]
                        refine nsAll2_nsBind
                          (fun _ v entry => TypeV entry.1 ctMap tenvS v entry.2) n' v₂ (0, t₂)
                          (nsBindList (funs.map fun (f, _, _) =>
                            (f, Value.recclosure env funs f)) env.v)
                          (nsBindList (bindings.map fun (x, ty) => (x, (0, ty)))
                            (addTenvE localEnv tenv.v)) ⟨hvt₂, ?_⟩
                        exact nsAll2_nsBindList
                          (fun _ v entry => TypeV entry.1 ctMap tenvS v entry.2) _ _ env.v
                          (addTenvE localEnv tenv.v)
                          ⟨typeRecfunEnv funs ctMap tenvS 0 tenv localEnv env bindings
                            ⟨tenvOk, hall, localOk, closed, typed, distinct⟩,
                            (typeVEnv_iff ctMap tenvS env.v (addTenvE localEnv tenv.v)).mp values⟩
                      · exact bodyType
                      · simp [doOpApp, distinct, hfind]
            · cases hvs with
              | cons _ h₁ =>
                cases h₁ with
                | cons _ h₂ => cases h₂
      · simp [typeOp] at hop

/-- Canonical-map codec witness for `opapp_type_sound`'s constructor map. -/
theorem holFmapAsFiniteSupportParamWitness_opapp_type_sound_ctMap
    (ctMap : HolFiniteMapExact Stamp (List MlString × List SemanticT × TypeIdent)) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup ctMap) ctMap.finiteSupport =
      ctMap := by
  cases ctMap
  rfl

/-- Canonical-map codec witness for `opapp_type_sound`'s store typing. -/
theorem holFmapAsFiniteSupportParamWitness_opapp_type_sound_tenvS
    (tenvS : HolFiniteMapExact Nat StoreT) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup tenvS) tenvS.finiteSupport =
      tenvS := by
  cases tenvS
  rfl

end Flapjack.TypeSound
