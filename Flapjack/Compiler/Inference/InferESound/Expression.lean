module

public import Flapjack.Compiler.Inference.InferESound
public import Flapjack.Compiler.Inference.EnvRel.Relation
public import Flapjack.Compiler.Inference.EnvRel.Walkstar
public import Flapjack.TypeSysProps.TypingLists

@[expose] public section

/-! Expression-level soundness cases for `infer_e_sound`. -/
namespace Flapjack.Compiler.Inference.InferESound
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.EnvRel
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.InferProps.Structural
  Flapjack.Compiler.Inference.Unify
  Flapjack.TypeSoundInvariants
  Flapjack.Translator.Monadic.MonadBase

private theorem convertT_walkstar_app_local
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (ts : List InferT) (tc : Nat) :
    convertT (tWalkstar s (.app ts tc)) =
      .app (ts.map (fun x => convertT (tWalkstar s x))) tc := by
  rw [(tWalkstarEqn1 s 0 ts tc hw).2]
  rw [convertTEqn.2]
  simp only [List.map_map, Function.comp_def]

private theorem convertT_walkstar_appNil_local
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s) (n : Nat) :
    convertT (tWalkstar s (.app [] n)) = .app [] n := by
  rw [convertT_walkstar_app_local s hw [] n]
  simp

private theorem inferExpModelSoundLit
    (l : LocErrInfo) (ienv : Env) (lit : AstHOL.Lit) (st st' : InferState)
    (tenv : TypeEnv) (tenvE : TenvValExp) (t : InferT)
    (extraConstraints : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT)
    (h : inferExpModel l ienv (.lit lit) st = (.success t, st') ∧
      ienvOk (fun k => k < st.nextUvar) ienv ∧
      envRelSoundModel s ienv tenv tenvE ∧ tWfs st.subst ∧
      subCompletion (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s) :
    TypeE tenv tenvE (.lit lit) (convertT (tWalkstar s t)) := by
  rcases h with ⟨hrun, _, _, hw, hsub⟩
  have hwSt' : tWfs st'.subst := inferExpWfs.1 l ienv (.lit lit) st st' t ⟨hrun, hw⟩
  have hwS : tWfs s :=
    subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
      ⟨hwSt', hsub⟩
  cases lit with
  | intLit n =>
    simp only [inferExpModel, ret, Prod.mk.injEq, Exc.success.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    rw [convertT_walkstar_appNil_local s hwS 5]
    exact TypeE.intLit tenv tenvE n
  | char c =>
    simp only [inferExpModel, ret, Prod.mk.injEq, Exc.success.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    rw [convertT_walkstar_appNil_local s hwS 2]
    exact TypeE.charLit tenv tenvE c
  | strLit str =>
    simp only [inferExpModel, ret, Prod.mk.injEq, Exc.success.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    rw [convertT_walkstar_appNil_local s hwS 8]
    exact TypeE.stringLit tenv tenvE str
  | word8 w =>
    simp only [inferExpModel, ret, Prod.mk.injEq, Exc.success.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    rw [convertT_walkstar_appNil_local s hwS 12]
    exact TypeE.word8Lit tenv tenvE w
  | word64 w =>
    simp only [inferExpModel, ret, Prod.mk.injEq, Exc.success.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    rw [convertT_walkstar_appNil_local s hwS 11]
    exact TypeE.word64Lit tenv tenvE w
  | float64 w =>
    simp only [inferExpModel, ret, Prod.mk.injEq, Exc.success.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    rw [convertT_walkstar_appNil_local s hwS 14]
    exact TypeE.float64Lit tenv tenvE w

private theorem inferExpModelSoundVar
    (l : LocErrInfo) (ienv : Env) (id : Ident MlString MlString)
    (st st' : InferState) (tenv : TypeEnv) (tenvE : TenvValExp) (t : InferT)
    (extraConstraints : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT)
    (h : inferExpModel l ienv (.var id) st = (.success t, st') ∧
      ienvOk (fun k => k < st.nextUvar) ienv ∧
      envRelSoundModel s ienv tenv tenvE ∧ tWfs st.subst ∧
      subCompletion (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s) :
    TypeE tenv tenvE (.var id) (convertT (tWalkstar s t)) := by
  rcases h with ⟨hrun, _, hrel, hw, hsub0⟩
  have hwSt' : tWfs st'.subst := inferExpWfs.1 l ienv (.var id) st st' t ⟨hrun, hw⟩
  have hwS : tWfs s :=
    subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
      ⟨hwSt', hsub0⟩
  simp only [inferExpModel] at hrun
  rw [bindSuccess] at hrun
  rcases hrun with ⟨lookupPair, st1, hlook, hrest⟩
  rcases lookupPair with ⟨tvs, t0⟩
  rcases (lookupStExSuccess l (ofString "variable") id ienv.infV st (tvs, t0) st1).1 hlook with
    ⟨hns, hst1⟩
  subst st1
  rw [bindSuccess] at hrest
  rcases hrest with ⟨uvs, st2, hfresh, hret⟩
  rcases (retSuccess (state := InferState) (exception := Option Locs × MlString)
      (inferDeBruijnSubst uvs t0) st2 t st').1 hret with ⟨ht, hst2⟩
  subst st2
  obtain ⟨huvs, hst2next⟩ :=
    (nFreshUvarSuccess (ε := Option Locs × MlString) tvs st uvs st').1 hfresh
  have hnext : st'.nextUvar = st.nextUvar + tvs := by rw [hst2next]
  unfold subCompletion at hsub0
  rcases hsub0 with ⟨hpure, hcov, hcheckS⟩
  unfold envRelSoundModel at hrel
  rcases hrel with ⟨hint, hinc, hall⟩
  obtain ⟨tvs', t', hfree', hvarlook, happrox⟩ := hall id (tvs, t0) hns
  have hinstLen : (uvs.map (tWalkstar s)).length = tvs := by
    rw [List.length_map, huvs, List.length_map, List.length_range]
  have hinstChecked : ∀ x ∈ uvs.map (tWalkstar s),
      checkT (numTvs tenvE) (fun _ => False) x := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨u, hu, rfl⟩
    rw [huvs] at hu
    rw [List.mem_map] at hu
    rcases hu with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    have hlt : st.nextUvar + k < st'.nextUvar := by omega
    exact hcheckS (st.nextUvar + k) (hcov (st.nextUvar + k) hlt)
  have hwalk := tschemeApproxModelThm (unconvertT t') (numTvs tenvE) s tvs tvs' t0
    hwS happrox (uvs.map (tWalkstar s)) ⟨hinstLen, hinstChecked⟩
  rcases hwalk with ⟨subst, hlen, hchecked, heq⟩
  let args : List SemanticT := subst.map (fun x => convertT (tWalkstar s x))
  have hargLen : tvs' = args.length := by
    simp only [args, List.length_map, hlen]
  have hargFree : args.all (checkFreevars (numTvs tenvE) []) = true := by
    rw [List.all_eq_true]
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hyg : checkT (numTvs tenvE) s.domain y := hchecked y hy
    have hyw : checkT (numTvs tenvE) (fun _ => False) (tWalkstar s y) := by
      apply checkTWalkstar.1 y (numTvs tenvE) s
      refine ⟨hwS, hyg, ?_⟩
      intro uv huv
      exact hcheckS uv (by simpa [HolFiniteMapExact.domain] using huv)
    exact checkTToCheckFreevars (numTvs tenvE) (fun _ => False) _ hyw
  have hgoal : convertT (tWalkstar s t) = deBruijnSubst 0 args t' := by
    have hswap := inferDeBruijnSubstWalkstar uvs t0 s hwS
    have hwalkT : tWalkstar s t =
        tWalkstar s (inferDeBruijnSubst subst (unconvertT t')) := by
      rw [← ht, ← hswap, heq]
    calc
      convertT (tWalkstar s t)
          = convertT (tWalkstar s (inferDeBruijnSubst subst (unconvertT t'))) := by
            rw [hwalkT]
      _ = deBruijnSubst 0 (subst.map (fun x => convertT (tWalkstar s x))) t' := by
        simpa [Function.comp_def] using
          dbSubstInferSubstSwap3 t' (tvs' + numTvs tenvE) s subst ⟨hwS, hfree'⟩
      _ = deBruijnSubst 0 args t' := rfl
  rw [hgoal]
  exact TypeE.var tenv tenvE id t' args tvs' hargLen hargFree hvarlook

private theorem inferExpModelSoundRaise
    (l : LocErrInfo) (ienv : Env) (e : AstHOL.Exp)
    (st st' : InferState) (tenv : TypeEnv) (tenvE : TenvValExp) (t : InferT)
    (extraConstraints : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT)
    (ih : ∀ (st st' : InferState) (t : InferT)
      (extraConstraints : List (InferT × InferT))
      (s : HolFiniteMapExact Nat InferT),
      inferExpModel l ienv e st = (.success t, st') ∧
        ienvOk (fun k => k < st.nextUvar) ienv ∧
        envRelSoundModel s ienv tenv tenvE ∧ tWfs st.subst ∧
        subCompletion (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s →
      TypeE tenv tenvE e (convertT (tWalkstar s t)))
    (h : inferExpModel l ienv (.raise e) st = (.success t, st') ∧
      ienvOk (fun k => k < st.nextUvar) ienv ∧
      envRelSoundModel s ienv tenv tenvE ∧ tWfs st.subst ∧
      subCompletion (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s) :
    TypeE tenv tenvE (.raise e) (convertT (tWalkstar s t)) := by
  rcases h with ⟨hrun, hienv, hrel, hw, hsub0⟩
  have hwSt' : tWfs st'.subst :=
    inferExpWfs.1 l ienv (.raise e) st st' t ⟨hrun, hw⟩
  have hwS : tWfs s :=
    subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
      ⟨hwSt', hsub0⟩
  simp only [inferExpModel] at hrun
  rw [bindSuccess] at hrun
  rcases hrun with ⟨t2, st1, hrunE, hrest⟩
  rw [bindSuccess] at hrest
  rcases hrest with ⟨u, st2, hadd, hrest2⟩
  rw [bindSuccess] at hrest2
  rcases hrest2 with ⟨t1, st3, hfresh, hret⟩
  rcases (retSuccess (state := InferState) (exception := Option Locs × MlString)
      t1 st3 t st').1 hret with ⟨ht, hst3⟩
  rcases (addConstraintSuccess l t2 (.app [] 3) st1 st2 u).1 hadd with
    ⟨hu, m, huni, hst2⟩
  subst u
  rcases (freshUvarSuccess (ε := Option Locs × MlString)
      { st1 with subst := m } t1 st3).1 (by simpa [hst2] using hfresh) with
    ⟨ht1, hst3fresh⟩
  have ht' : t = .uvar st1.nextUvar := by
    rw [← ht]
    simpa using ht1
  have hst' : st' = { st1 with subst := m, nextUvar := st1.nextUvar + 1 } := by
    rw [← hst3, hst3fresh]
  have hnextEq : st'.nextUvar = st1.nextUvar + 1 := by rw [hst']
  have hsubstEq : st'.subst = m := by rw [hst']
  have hsubHead : subCompletion (numTvs tenvE) (st1.nextUvar + 1) m
      extraConstraints s := by
    simpa [hnextEq, hsubstEq] using hsub0
  have hsubE : subCompletion (numTvs tenvE) st1.nextUvar st1.subst
      ((t2, .app [] 3) :: extraConstraints) s :=
    subCompletionUnify st1 t2 (.app [] 3) m extraConstraints s
      (numTvs tenvE) ⟨huni, hsubHead⟩
  have ht1wf : tWfs st1.subst := inferExpWfs.1 l ienv e st st1 t2 ⟨hrunE, hw⟩
  have hTypeE := ih st st1 t2 ((t2, .app [] 3) :: extraConstraints) s
    ⟨hrunE, hienv, hrel, hw, hsubE⟩
  have hwm : tWfs m := tUnifyWfs st1.subst t2 (.app [] 3) m ⟨ht1wf, huni⟩
  have happly := tUnifyApply st1.subst m t2 (.app [] 3) ⟨ht1wf, huni⟩
  have hwEq : tWalkstar s t2 = tWalkstar s (.app [] 3) :=
    subCompletionApply (numTvs tenvE) st'.nextUvar m extraConstraints s
      t2 (.app [] 3) ⟨hwm, happly, by simpa [hnextEq, hsubstEq] using hsub0⟩
  rw [hwEq, convertT_walkstar_appNil_local s hwS 3] at hTypeE
  unfold subCompletion at hsubHead
  rcases hsubHead with ⟨hpure, hcov, hcheckS⟩
  have hfound : s.lookup st1.nextUvar ≠ none :=
    hcov st1.nextUvar (Nat.lt_succ_self _)
  have hchecked := hcheckS st1.nextUvar hfound
  have hfree : checkFreevars (numTvs tenvE) []
      (convertT (tWalkstar s t)) = true := by
    rw [ht']
    exact checkTToCheckFreevars (numTvs tenvE) (fun _ => False) _ hchecked
  exact TypeE.raise tenv tenvE e (convertT (tWalkstar s t)) hfree hTypeE

end Flapjack.Compiler.Inference.InferESound
