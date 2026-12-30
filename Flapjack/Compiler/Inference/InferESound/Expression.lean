module

public import Flapjack.Compiler.Inference.InferESound
public import Flapjack.Compiler.Inference.EnvRel.Relation
public import Flapjack.Compiler.Inference.EnvRel.Soundness
public import Flapjack.Compiler.Inference.EnvRel.Walkstar
public import Flapjack.Compiler.Inference.InferProps.CheckT
public import Flapjack.Compiler.Inference.InferProps.EnvMonotone
public import Flapjack.Compiler.Inference.InferProps.TypeNameCheckState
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
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.TypeSysProps
  Flapjack.Compiler.Inference.EnvRel
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.InferProps.Structural
  Flapjack.Compiler.Inference.InferProps.TypeSubstWalkstar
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

private theorem subCompletion_domain_local {tvs u : Nat}
    {s1 s : HolFiniteMapExact Nat InferT}
    {ts : List (InferT × InferT)}
    (h : subCompletion tvs u s1 ts s) :
    (∀ k, k < u → k ∈ s.domain) ∧
      (∀ uv, uv ∈ s.domain →
        checkT tvs (fun _ => False) (tWalkstar s (.uvar uv))) := by
  unfold subCompletion at h
  rcases h with ⟨_, hcov, hcheck⟩
  constructor
  · intro k hk
    have hfound := hcov k hk
    simpa [HolFiniteMapExact.domain] using hfound
  · intro uv huv
    exact hcheck uv (by simpa [HolFiniteMapExact.domain] using huv)

private theorem checkFreevars_uvar_of_subCompletion_local {tvs u : Nat}
    {s1 s : HolFiniteMapExact Nat InferT}
    {ts : List (InferT × InferT)}
    (hsub : subCompletion tvs u s1 ts s) (k : Nat) (hk : k < u) :
    checkFreevars tvs [] (convertT (tWalkstar s (.uvar k))) = true := by
  obtain ⟨hdom, hwalk⟩ := subCompletion_domain_local hsub
  have hck := hwalk k (hdom k hk)
  exact checkTToCheckFreevars tvs (fun _ => False) _ hck

private theorem checkFreevars_of_checked_at_completion_local {tvs u : Nat}
    {s1 s : HolFiniteMapExact Nat InferT}
    {ts : List (InferT × InferT)}
    (hsub : subCompletion tvs u s1 ts s) (hwS : tWfs s) (t : InferT)
    (ht : checkT tvs (fun k => k < u) t) :
    checkFreevars tvs [] (convertT (tWalkstar s t)) = true := by
  obtain ⟨hdom, hwalk⟩ := subCompletion_domain_local hsub
  have htDom : checkT tvs (fun k => k ∈ s.domain) t :=
    checkTMore5.1 t (fun k => k < u) tvs ht (fun k => k ∈ s.domain) hdom
  exact checkTToCheckFreevars tvs (fun _ => False) _
    (checkTWalkstar.1 t tvs s ⟨hwS, htDom, hwalk⟩)

private theorem subCompletion_moreVars_local {tvs n1 n2 : Nat}
    {s1 s : HolFiniteMapExact Nat InferT}
    {ts : List (InferT × InferT)}
    (h : subCompletion tvs (n1 + n2) s1 ts s) :
    subCompletion tvs n1 s1 ts s :=
  subCompletionMoreVars tvs n1 n2 s1 ts s h

private theorem checkTZeroToNumTvs_local {t : InferT} {tvs : Nat} {u : Nat → Prop}
    (h : checkT 0 u t) : checkT tvs u t := by
  have h' := checkTMore2.1 t 0 u h tvs
  simpa using h'

private theorem checkT_to_domain_local {t : InferT} {tvs u : Nat}
    {s : HolFiniteMapExact Nat InferT}
    (hdom : ∀ k, k < u → k ∈ s.domain)
    (ht : checkT tvs (fun k => k < u) t) :
    checkT tvs (fun k => k ∈ s.domain) t :=
  checkTMore5.1 t (fun k => k < u) tvs ht (fun k => k ∈ s.domain) hdom

private theorem checkT_grow_local {t : InferT} {tvs n m : Nat}
    (h : checkT tvs (fun k => k < n) t) (hle : n ≤ m) :
    checkT tvs (fun k => k < m) t :=
  checkTMore4.1 t n tvs h m hle

private theorem envRelSound_infT_local {s : HolFiniteMapExact Nat InferT}
    {ienv : Env} {tenv : TypeEnv} {tenvE : TenvValExp}
    (h : envRelSoundModel s ienv tenv tenvE) : ienv.infT = tenv.t := by
  unfold envRelSoundModel at h
  exact h.1

private theorem envRelSound_infC_local {s : HolFiniteMapExact Nat InferT}
    {ienv : Env} {tenv : TypeEnv} {tenvE : TenvValExp}
    (h : envRelSoundModel s ienv tenv tenvE) : ienv.infC = tenv.c := by
  unfold envRelSoundModel at h
  exact h.2.1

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

mutual
private theorem inferExpModelSound (l : LocErrInfo) (ienv : Env) (e : AstHOL.Exp)
    (st st' : InferState) (tenv : TypeEnv) (tenvE : TenvValExp) (t : InferT)
    (extraConstraints : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT)
    (h : inferExpModel l ienv e st = (.success t, st') ∧
      ienvOk (fun k => k < st.nextUvar) ienv ∧
      envRelSoundModel s ienv tenv tenvE ∧ tWfs st.subst ∧
      subCompletion (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s) :
    TypeE tenv tenvE e (convertT (tWalkstar s t)) := by
  cases e with
  | lit lit =>
    exact inferExpModelSoundLit l ienv lit st st' tenv tenvE t extraConstraints s h
  | var id =>
    exact inferExpModelSoundVar l ienv id st st' tenv tenvE t extraConstraints s h
  | raise e =>
    exact inferExpModelSoundRaise l ienv e st st' tenv tenvE t extraConstraints s
      (ih := fun st st' t extraConstraints s h =>
        inferExpModelSound l ienv e st st' tenv tenvE t extraConstraints s h) h
  | handle e pes =>
    rcases h with ⟨hrun, hienv, hrel, hw, hsub0⟩
    have hwSt' : tWfs st'.subst :=
      inferExpWfs.1 l ienv (.handle e pes) st st' t ⟨hrun, hw⟩
    have hwS : tWfs s :=
      subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
        ⟨hwSt', hsub0⟩
    by_cases hpes : pes = []
    · simp [inferExpModel, hpes, failwith] at hrun
    · simp only [inferExpModel, hpes, ↓reduceIte] at hrun
      rw [bindSuccess] at hrun
      rcases hrun with ⟨t1, st1, hrunE, hrest⟩
      rw [bindSuccess] at hrest
      rcases hrest with ⟨u, st2, hrunPes, hret⟩
      cases u
      rw [retSuccess] at hret
      rcases hret with ⟨rfl, rfl⟩
      obtain ⟨tsTail, hsubTail⟩ :=
        subCompletionInferPes (α := Unit) l ienv pes (.app [] 3) t1 st1 ()
          st2 (numTvs tenvE) extraConstraints s ⟨hrunPes, hsub0⟩
      have hle1 := inferExpNextUvarMono.1 l ienv e st st1 t1 hrunE
      have hienv1 : ienvOk (fun k => k < st1.nextUvar) ienv :=
        ienvOkMore st.nextUvar st1.nextUvar ienv ⟨hienv, hle1⟩
      have hw1 : tWfs st1.subst :=
        inferExpWfs.1 l ienv e st st1 t1 ⟨hrunE, hw⟩
      have htypeE := inferExpModelSound l ienv e st st1 tenv tenvE t1
        (tsTail ++ extraConstraints) s ⟨hrunE, hienv, hrel, hw, hsubTail⟩
      have htypePes := inferPesModelSound l ienv pes (.app [] 3) t1 st1 st2
        tenv tenvE extraConstraints s ⟨hrunPes, hienv1, hrel, hw1, hsub0⟩
      rw [convertT_walkstar_appNil_local s hwS 3] at htypePes
      unfold typePes at htypePes
      exact typeE_handle_source tenv tenvE e pes (convertT (tWalkstar s t1))
        htypeE hpes (fun p body hmem => htypePes p body hmem)
  | con cn es =>
    cases cn with
    | none =>
      rcases h with ⟨hrun, hienv, hrel, hw, hsub0⟩
      have hwSt' : tWfs st'.subst :=
        inferExpWfs.1 l ienv (.con none es) st st' t ⟨hrun, hw⟩
      have hwS : tWfs s :=
        subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
          ⟨hwSt', hsub0⟩
      simp only [inferExpModel] at hrun
      rw [bindSuccess] at hrun
      rcases hrun with ⟨ts, st1, hlist, hret⟩
      rw [retSuccess] at hret
      rcases hret with ⟨ht, hst1⟩
      subst t
      subst st1
      have htypeEs := inferExpListModelSound l ienv es st st' tenv tenvE ts
        extraConstraints s ⟨hlist, hienv, hrel, hw, hsub0⟩
      rw [convertT_walkstar_app_local s hwS ts 9]
      exact TypeE.tuple tenv tenvE es _ htypeEs
    | some cn =>
      rcases h with ⟨hrun, hienv, hrel, hw, hsub0⟩
      have hwSt' : tWfs st'.subst :=
        inferExpWfs.1 l ienv (.con (some cn) es) st st' t ⟨hrun, hw⟩
      have hwS : tWfs s :=
        subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
          ⟨hwSt', hsub0⟩
      simp only [inferExpModel] at hrun
      rw [bindSuccess] at hrun
      rcases hrun with ⟨v0, s1, hlook, hrest1⟩
      rcases v0 with ⟨ctorTvs, expected, tid⟩
      rw [bindSuccess] at hrest1
      rcases hrest1 with ⟨actual, s2, hlist, hrest2⟩
      rw [bindSuccess] at hrest2
      rcases hrest2 with ⟨fresh, s3, hfresh, hrest3⟩
      rw [ignoreBindSuccess] at hrest3
      rcases hrest3 with ⟨uG, s4, hguard, hrest4⟩
      rw [ignoreBindSuccess] at hrest4
      rcases hrest4 with ⟨uA, s5, hadd, hret⟩
      rw [retSuccess] at hret
      rcases hret with ⟨ht, hst5⟩
      subst t
      subst s5
      obtain ⟨hlookVal, hs1⟩ :=
        (lookupStExSuccess l (ofString "constructor") cn ienv.infC st
          (ctorTvs, expected, tid) s1).mp hlook
      rw [← hs1] at hlist
      obtain ⟨hlenAdd, huA, hnnext, hni, hpure⟩ :=
        (addConstraintsSuccess l actual
          (expected.map (inferTypeSubst (ctorTvs.zip fresh))) s4 st' uA).mp hadd
      obtain ⟨hfreshEq, hs3⟩ :=
        (nFreshUvarSuccess (ε := Option Locs × MlString) ctorTvs.length
          s2 fresh s3).mp hfresh
      obtain ⟨hguardTrue, huG, hs34⟩ :=
        (guardSuccess (decide (actual.length = expected.length)) l _
          s3 uG s4).mp hguard
      have hlenGuard : actual.length = expected.length :=
        of_decide_eq_true hguardTrue
      have hs4subst : s4.subst = s2.subst := by
        rw [← hs34, hs3]
      have hs4next : s4.nextUvar = s2.nextUvar + ctorTvs.length := by
        rw [← hs34, hs3]
      have hnextSt' : st'.nextUvar = s2.nextUvar + ctorTvs.length := by
        rw [← hnnext, hs4next]
      have hpure' : pureAddConstraints s2.subst
          (actual.zip (expected.map (inferTypeSubst (ctorTvs.zip fresh))))
          st'.subst := by
        simpa [hs4subst] using hpure
      have hfreshLen : fresh.length = ctorTvs.length := by
        rw [hfreshEq]
        simp
      have hwS2 : tWfs s2.subst :=
        inferExpWfs.2.1 l ienv es st s2 actual ⟨hlist, hw⟩
      have hsubCombined : subCompletion (numTvs tenvE) st'.nextUvar s2.subst
          ((actual.zip (expected.map (inferTypeSubst (ctorTvs.zip fresh)))) ++
            extraConstraints) s :=
        subCompletionAddConstraints s2.subst
          (actual.zip (expected.map (inferTypeSubst (ctorTvs.zip fresh))))
          st'.subst (numTvs tenvE) st'.nextUvar s extraConstraints ⟨hpure', hsub0⟩
      rw [hnextSt'] at hsubCombined
      have hsubS2 : subCompletion (numTvs tenvE) s2.nextUvar s2.subst
          ((actual.zip (expected.map (inferTypeSubst (ctorTvs.zip fresh)))) ++
            extraConstraints) s :=
        subCompletionMoreVars (numTvs tenvE) s2.nextUvar ctorTvs.length
          s2.subst _ s hsubCombined
      have htypeEs := inferExpListModelSound l ienv es st s2 tenv tenvE actual
        ((actual.zip (expected.map (inferTypeSubst (ctorTvs.zip fresh)))) ++
          extraConstraints) s ⟨hlist, hienv, hrel, hw, hsubS2⟩
      have hzipEq := pureAddConstraintsApply s2.subst
        (actual.zip (expected.map (inferTypeSubst (ctorTvs.zip fresh))))
        st'.subst ⟨hwS2, hpure'⟩
      have hfst := List.map_fst_zip (l₁ := actual)
        (l₂ := expected.map (inferTypeSubst (ctorTvs.zip fresh))) (by omega)
      have hsnd := List.map_snd_zip (l₁ := actual)
        (l₂ := expected.map (inferTypeSubst (ctorTvs.zip fresh))) (by omega)
      have hwalkAe : actual.map (tWalkstar st'.subst) =
          (expected.map (inferTypeSubst (ctorTvs.zip fresh))).map
            (tWalkstar st'.subst) := by
        have hfstMap : (actual.zip (expected.map (inferTypeSubst
              (ctorTvs.zip fresh)))).map (fun p => tWalkstar st'.subst p.1) =
            actual.map (tWalkstar st'.subst) := by
          calc
            (actual.zip (expected.map (inferTypeSubst
                (ctorTvs.zip fresh)))).map (fun p => tWalkstar st'.subst p.1)
                = ((actual.zip (expected.map (inferTypeSubst
                    (ctorTvs.zip fresh)))).map Prod.fst).map
                    (tWalkstar st'.subst) := by
                  rw [List.map_map]
                  rfl
            _ = actual.map (tWalkstar st'.subst) := by rw [hfst]
        have hsndMap : (actual.zip (expected.map (inferTypeSubst
              (ctorTvs.zip fresh)))).map (fun p => tWalkstar st'.subst p.2) =
            (expected.map (inferTypeSubst (ctorTvs.zip fresh))).map
              (tWalkstar st'.subst) := by
          calc
            (actual.zip (expected.map (inferTypeSubst
                (ctorTvs.zip fresh)))).map (fun p => tWalkstar st'.subst p.2)
                = ((actual.zip (expected.map (inferTypeSubst
                    (ctorTvs.zip fresh)))).map Prod.snd).map
                    (tWalkstar st'.subst) := by
                  rw [List.map_map]
                  rfl
            _ = (expected.map (inferTypeSubst (ctorTvs.zip fresh))).map
                  (tWalkstar st'.subst) := by rw [hsnd]
        calc
          actual.map (tWalkstar st'.subst)
              = (actual.zip (expected.map (inferTypeSubst
                  (ctorTvs.zip fresh)))).map
                  (fun p => tWalkstar st'.subst p.1) := hfstMap.symm
          _ = (actual.zip (expected.map (inferTypeSubst
                  (ctorTvs.zip fresh)))).map
                  (fun p => tWalkstar st'.subst p.2) := hzipEq
          _ = (expected.map (inferTypeSubst (ctorTvs.zip fresh))).map
                  (tWalkstar st'.subst) := hsndMap
      have hwalkS : actual.map (tWalkstar s) =
          (expected.map (inferTypeSubst (ctorTvs.zip fresh))).map
            (tWalkstar s) :=
        subCompletionApplyList (numTvs tenvE) st'.nextUvar st'.subst
          extraConstraints s actual
          (expected.map (inferTypeSubst (ctorTvs.zip fresh)))
          ⟨hwSt', hwalkAe, hsub0⟩
      have hc : ienv.infC = tenv.c := envRelSound_infC_local hrel
      have hlookTenv : nsLookup tenv.c cn = some (ctorTvs, expected, tid) := by
        rw [← hc]
        exact hlookVal
      have hctor : tenvCtorOk tenv.c := by
        rw [← hc]
        exact hienv.2.1
      have hlookForCtor : @nsLookup MlString MlString
          (List MlString × List SemanticT × TypeIdent)
          (Flapjack.TypeSysProps.instDecidableEq_flapjack MlString)
          (Flapjack.TypeSysProps.instDecidableEq_flapjack MlString)
          tenv.c cn = some (ctorTvs, expected, tid) := by
        have irrel := nsLookup_decEq_irrel (M := MlString) (N := MlString)
          (V := List MlString × List SemanticT × TypeIdent)
          Flapjack.Basis.Pure.MlString.instDecidableEqMlString
          (Flapjack.TypeSysProps.instDecidableEq_flapjack MlString)
          Flapjack.Basis.Pure.MlString.instDecidableEqMlString
          (Flapjack.TypeSysProps.instDecidableEq_flapjack MlString) tenv.c cn
        rw [hlookTenv] at irrel
        exact irrel.symm
      have hallCtor := Flapjack.TypeSysProps.tenvCtorOk_lookup tenv.c cn
        ctorTvs expected tid ⟨hctor, hlookForCtor⟩
      have hpoint : ∀ t ∈ expected,
          convertT (tWalkstar s (inferTypeSubst (ctorTvs.zip fresh) t)) =
            typeSubst (typeSubstMap (ctorTvs.zip
              (fresh.map (fun x => convertT (tWalkstar s x))))) t := by
        intro t ht
        have hfree : checkFreevars 0 ctorTvs t = true :=
          List.all_eq_true.mp hallCtor t ht
        have hswap := substInferSubstSwap.1 t ctorTvs s s2.nextUvar hwS
        have hswap' : tWalkstar s (inferTypeSubst (ctorTvs.zip fresh) t) =
            inferTypeSubst (ctorTvs.zip
              ((List.range ctorTvs.length).map
                (fun n => tWalkstar s (.uvar (s2.nextUvar + n))))) t := by
          simpa [← hfreshEq] using hswap
        have hfreshWalk : (List.range ctorTvs.length).map
            (fun n => tWalkstar s (.uvar (s2.nextUvar + n))) =
            fresh.map (fun x => tWalkstar s x) := by
          rw [hfreshEq, List.map_map]
          simp [Function.comp_def]
        rw [hswap', hfreshWalk]
        have hlenVal : ctorTvs.length =
            (fresh.map (fun x => tWalkstar s x)).length := by
          rw [List.length_map, hfreshLen]
        rw [convertTSubst.1 t ctorTvs (fresh.map (fun x => tWalkstar s x))
          ⟨hlenVal, hfree⟩]
        have hmapArgs : (fresh.map (fun x => tWalkstar s x)).map convertT =
            fresh.map (fun x => convertT (tWalkstar s x)) := by
          rw [List.map_map]
          simp [Function.comp_def]
        rw [hmapArgs, Flapjack.TypeSysProps.alistToFmapEqTypeSubstMap]
      have hconvList : actual.map (fun x => convertT (tWalkstar s x)) =
          expected.map (fun t => typeSubst (typeSubstMap (ctorTvs.zip
            (fresh.map (fun x => convertT (tWalkstar s x))))) t) := by
        calc
          actual.map (fun x => convertT (tWalkstar s x))
              = (actual.map (tWalkstar s)).map convertT := by
                rw [List.map_map]
                simp [Function.comp_def]
          _ = ((expected.map (inferTypeSubst (ctorTvs.zip fresh))).map
                (tWalkstar s)).map convertT := by rw [hwalkS]
          _ = (expected.map (inferTypeSubst (ctorTvs.zip fresh))).map
                (fun x => convertT (tWalkstar s x)) := by
                rw [List.map_map]
                simp [Function.comp_def]
          _ = expected.map (fun t => convertT (tWalkstar s
                (inferTypeSubst (ctorTvs.zip fresh) t))) := by
                rw [List.map_map]
                simp [Function.comp_def]
          _ = expected.map (fun t => typeSubst (typeSubstMap (ctorTvs.zip
                (fresh.map (fun x => convertT (tWalkstar s x))))) t) := by
                apply List.map_congr_left
                intro t ht
                exact hpoint t ht
      have hfreeArgs : (fresh.map (fun x => convertT (tWalkstar s x))).all
          (checkFreevars (numTvs tenvE) []) = true := by
        rw [List.all_eq_true]
        intro a ha
        rw [List.mem_map] at ha
        rcases ha with ⟨x, hx, rfl⟩
        rw [hfreshEq] at hx
        rw [List.mem_map] at hx
        rcases hx with ⟨j, hj, rfl⟩
        rw [List.mem_range] at hj
        exact checkFreevars_uvar_of_subCompletion_local hsub0
          (s2.nextUvar + j) (by
            rw [hnextSt']
            omega)
      have harity : ctorTvs.length =
          (fresh.map (fun x => convertT (tWalkstar s x))).length := by
        rw [List.length_map, hfreshLen]
      rw [hconvList] at htypeEs
      rw [convertT_walkstar_app_local s hwS fresh tid]
      exact TypeE.constructor tenv tenvE cn es ctorTvs tid
        (fresh.map (fun x => convertT (tWalkstar s x))) expected
        hfreeArgs harity htypeEs hlookTenv
  | fn x e =>
    rcases h with ⟨hrun, hienv, hrel, hw, hsub0⟩
    have hwSt' : tWfs st'.subst :=
      inferExpWfs.1 l ienv (.fn x e) st st' t ⟨hrun, hw⟩
    have hwS : tWfs s :=
      subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
        ⟨hwSt', hsub0⟩
    simp only [inferExpModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨t1, st1, hfresh, hrest⟩
    rw [bindSuccess] at hrest
    rcases hrest with ⟨t2, st2, hrunE, hret⟩
    rw [retSuccess] at hret
    rcases hret with ⟨ht, hst2⟩
    subst t
    subst st2
    obtain ⟨ht1eq, hs1⟩ := (freshUvarSuccess st t1 st1).mp hfresh
    have hst1next : st1.nextUvar = st.nextUvar + 1 := by rw [hs1]
    let env' : Env := { ienv with infV := nsBind x (0, t1) ienv.infV }
    let tenvE' : TenvValExp :=
      .bindName x 0 (convertT (tWalkstar s t1)) tenvE
    have hbase := ienvOkMore st.nextUvar st1.nextUvar ienv ⟨hienv, by omega⟩
    have huvarCheck : checkT 0 (fun k => k < st1.nextUvar) t1 := by
      rw [ht1eq, checkT_uvar]
      omega
    have hVal1 := ienvValOk_nsBind (fun k => k < st1.nextUvar) ienv.infV x t1
      ⟨hbase.1, huvarCheck⟩
    have hienv1 : ienvOk (fun k => k < st1.nextUvar) env' :=
      ⟨hVal1, hbase.2.1, hbase.2.2⟩
    have hw1 : tWfs st1.subst := by
      rw [hs1]
      exact hw
    have hleBody := inferExpNextUvarMono.1 l env' e st1 st' t2 hrunE
    have hlt : st.nextUvar < st'.nextUvar := by omega
    have hdomWalk := subCompletion_domain_local hsub0
    have hcheckTdom : checkT (numTvs tenvE) (fun k => k ∈ s.domain) t1 := by
      rw [ht1eq, checkT_uvar]
      exact hdomWalk.1 st.nextUvar hlt
    have hrel' := envRelSoundExtend0 s x t1 ienv tenv tenvE
      ⟨hrel, hwS, hcheckTdom, hdomWalk.2⟩
    have hnumTvs' : numTvs tenvE' = numTvs tenvE := rfl
    have hsub0' : subCompletion (numTvs tenvE') st'.nextUvar st'.subst
        extraConstraints s := by
      rw [hnumTvs']
      exact hsub0
    have htypeE := inferExpModelSound l env' e st1 st' tenv tenvE' t2
      extraConstraints s ⟨hrunE, hienv1, hrel', hw1, hsub0'⟩
    have hfree : checkFreevars (numTvs tenvE) []
        (convertT (tWalkstar s t1)) = true := by
      rw [ht1eq]
      exact checkFreevars_uvar_of_subCompletion_local hsub0 st.nextUvar hlt
    rw [convertT_walkstar_app_local s hwS [t1, t2] 4]
    simp only [List.map_cons, List.map_nil]
    exact TypeE.fn tenv tenvE x e (convertT (tWalkstar s t1))
      (convertT (tWalkstar s t2)) hfree htypeE
  | app op es =>
    rcases h with ⟨hrun, hienv, hrel, hw, hsub0⟩
    have hwSt' : tWfs st'.subst :=
      inferExpWfs.1 l ienv (.app op es) st st' t ⟨hrun, hw⟩
    have hwS : tWfs s :=
      subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
        ⟨hwSt', hsub0⟩
    simp only [inferExpModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨ts, st1, hlist, hrest⟩
    rw [bindSuccess] at hrest
    rcases hrest with ⟨t0, st2, hop, hret⟩
    rw [retSuccess] at hret
    rcases hret with ⟨ht, hst2⟩
    subst t
    subst st'
    obtain ⟨c, hsubAtSt1⟩ :=
      constrainOpSubCompletion tenvE st2 extraConstraints s l op ts st1 t0
        ⟨hsub0, hop⟩
    have hwSt1 : tWfs st1.subst :=
      inferExpWfs.2.1 l ienv es st st1 ts ⟨hlist, hw⟩
    have htypeEs := inferExpListModelSound l ienv es st st1 tenv tenvE ts c s
      ⟨hlist, hienv, hrel, hw, hsubAtSt1⟩
    have htyOp := constrainOpSound st1 tenvE st2 extraConstraints s l op ts t0
      ⟨hwSt1, hsub0, hop⟩
    have htsChecked : ∀ x ∈ ts, checkT 0 (fun k => k < st1.nextUvar) x :=
      inferExpCheckT.2.1 l ienv es st st1 ts ⟨hlist, hienv.1⟩
    have htChecked0 := constrainOpCheckT l () op ts t0 st1 st2 ⟨hop, htsChecked⟩
    have htCheckedNum : checkT (numTvs tenvE) (fun k => k < st2.nextUvar) t0 := by
      have h := checkTMore2.1 t0 0 (fun k => k < st2.nextUvar) htChecked0
        (numTvs tenvE)
      simpa using h
    have hfree := checkFreevars_of_checked_at_completion_local hsub0 hwS t0
      htCheckedNum
    exact TypeE.app tenv tenvE op es
      (ts.map (fun x => convertT (tWalkstar s x)))
      (convertT (tWalkstar s t0)) htypeEs htyOp hfree
  | log op e1 e2 =>
    rcases h with ⟨hrun, hienv, hrel, hw, hsub0⟩
    have hwSt' : tWfs st'.subst :=
      inferExpWfs.1 l ienv (.log op e1 e2) st st' t ⟨hrun, hw⟩
    have hwS : tWfs s :=
      subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
        ⟨hwSt', hsub0⟩
    simp only [inferExpModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨t1, st1, hrun1, hrest1⟩
    rw [bindSuccess] at hrest1
    rcases hrest1 with ⟨t2, st2, hrun2, hrest2⟩
    rw [ignoreBindSuccess] at hrest2
    rcases hrest2 with ⟨u1, st3, hadd1, hrest3⟩
    rw [ignoreBindSuccess] at hrest3
    rcases hrest3 with ⟨u2, st4, hadd2, hret⟩
    rw [retSuccess] at hret
    rcases hret with ⟨ht, hst4⟩
    subst t
    subst st'
    obtain ⟨_, m2, huni2, hst4eq⟩ :=
      (addConstraintSuccess l t2 (.app [] 1) st3 st4 u2).mp hadd2
    obtain ⟨_, m1, huni1, hst3eq⟩ :=
      (addConstraintSuccess l t1 (.app [] 1) st2 st3 u1).mp hadd1
    have hsubAtSt4_m : subCompletion (numTvs tenvE) st3.nextUvar m2
        extraConstraints s := by
      simpa [hst4eq] using hsub0
    have hsubAtSt3 : subCompletion (numTvs tenvE) st3.nextUvar st3.subst
        ((t2, .app [] 1) :: extraConstraints) s :=
      subCompletionUnify2 t2 (.app [] 1) st3.subst extraConstraints m2
        (numTvs tenvE) s st3.nextUvar ⟨huni2, hsubAtSt4_m⟩
    have hsubAtSt3_m1 : subCompletion (numTvs tenvE) st2.nextUvar m1
        ((t2, .app [] 1) :: extraConstraints) s := by
      simpa [hst3eq] using hsubAtSt3
    have hsubAtSt2 : subCompletion (numTvs tenvE) st2.nextUvar st2.subst
        ((t1, .app [] 1) :: (t2, .app [] 1) :: extraConstraints) s :=
      subCompletionUnify2 t1 (.app [] 1) st2.subst
        ((t2, .app [] 1) :: extraConstraints) m1 (numTvs tenvE) s
        st2.nextUvar ⟨huni1, hsubAtSt3_m1⟩
    have hle1 := inferExpNextUvarMono.1 l ienv e1 st st1 t1 hrun1
    have hienv1 := ienvOkMore st.nextUvar st1.nextUvar ienv ⟨hienv, hle1⟩
    have hw1 := inferExpWfs.1 l ienv e1 st st1 t1 ⟨hrun1, hw⟩
    let extra2 := (t1, .app [] 1) :: (t2, .app [] 1) :: extraConstraints
    have htypeE2 := inferExpModelSound l ienv e2 st1 st2 tenv tenvE t2 extra2 s
      ⟨hrun2, hienv1, hrel, hw1, hsubAtSt2⟩
    obtain ⟨ts2, hsubAtSt1⟩ :=
      subCompletionInfer l ienv e2 st1 t2 st2 (numTvs tenvE) extra2 s
        ⟨hrun2, hsubAtSt2⟩
    have htypeE1 := inferExpModelSound l ienv e1 st st1 tenv tenvE t1
      (ts2 ++ extra2) s ⟨hrun1, hienv, hrel, hw, hsubAtSt1⟩
    have hw2 := inferExpWfs.1 l ienv e2 st1 st2 t2 ⟨hrun2, hw1⟩
    have hw3 : tWfs st3.subst := by
      rw [hst3eq]
      exact tUnifyWfs st2.subst t1 (.app [] 1) m1 ⟨hw2, huni1⟩
    have hwalkM1 := tUnifyApply st2.subst m1 t1 (.app [] 1) ⟨hw2, huni1⟩
    have hwalkS1 : tWalkstar s t1 = tWalkstar s (.app [] 1) :=
      subCompletionApply (numTvs tenvE) st3.nextUvar st3.subst
        ((t2, .app [] 1) :: extraConstraints) s t1 (.app [] 1)
        ⟨hw3, by simpa [hst3eq] using hwalkM1, hsubAtSt3⟩
    rw [hwalkS1, convertT_walkstar_appNil_local s hwS 1] at htypeE1
    have hwSt4 : tWfs st4.subst := by
      rw [hst4eq]
      exact tUnifyWfs st3.subst t2 (.app [] 1) m2 ⟨hw3, huni2⟩
    have hwalkM2 := tUnifyApply st3.subst m2 t2 (.app [] 1) ⟨hw3, huni2⟩
    have hwalkS2 : tWalkstar s t2 = tWalkstar s (.app [] 1) :=
      subCompletionApply (numTvs tenvE) st4.nextUvar st4.subst extraConstraints s
        t2 (.app [] 1) ⟨hwSt4, by simpa [hst4eq] using hwalkM2, hsub0⟩
    rw [hwalkS2, convertT_walkstar_appNil_local s hwS 1] at htypeE2
    rw [convertT_walkstar_appNil_local s hwS 1]
    exact TypeE.log tenv tenvE op e1 e2 htypeE1 htypeE2
  | if_ e1 e2 e3 =>
    rcases h with ⟨hrun, hienv, hrel, hw, hsub0⟩
    have hwSt' : tWfs st'.subst :=
      inferExpWfs.1 l ienv (.if_ e1 e2 e3) st st' t ⟨hrun, hw⟩
    have hwS : tWfs s :=
      subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
        ⟨hwSt', hsub0⟩
    simp only [inferExpModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨t1, st1, hrun1, hrest1⟩
    rw [ignoreBindSuccess] at hrest1
    rcases hrest1 with ⟨u1, st2, hadd1, hrest2⟩
    rw [bindSuccess] at hrest2
    rcases hrest2 with ⟨t2, st3, hrun2, hrest3⟩
    rw [bindSuccess] at hrest3
    rcases hrest3 with ⟨t3, st4, hrun3, hrest4⟩
    rw [ignoreBindSuccess] at hrest4
    rcases hrest4 with ⟨u2, st5, hadd2, hret⟩
    rw [retSuccess] at hret
    rcases hret with ⟨ht, hst5⟩
    subst t
    subst st'
    obtain ⟨_, m1, huni1, hst2eq⟩ :=
      (addConstraintSuccess l t1 (.app [] 1) st1 st2 u1).mp hadd1
    obtain ⟨_, m2, huni2, hst5eq⟩ :=
      (addConstraintSuccess l t2 t3 st4 st5 u2).mp hadd2
    have hsubAtSt4_m : subCompletion (numTvs tenvE) st4.nextUvar m2
        extraConstraints s := by
      simpa [hst5eq] using hsub0
    have hsubAtSt4 : subCompletion (numTvs tenvE) st4.nextUvar st4.subst
        ((t2, t3) :: extraConstraints) s :=
      subCompletionUnify2 t2 t3 st4.subst extraConstraints m2
        (numTvs tenvE) s st4.nextUvar ⟨huni2, hsubAtSt4_m⟩
    have hle1 := inferExpNextUvarMono.1 l ienv e1 st st1 t1 hrun1
    have hienv1 := ienvOkMore st.nextUvar st1.nextUvar ienv ⟨hienv, hle1⟩
    have hw1 := inferExpWfs.1 l ienv e1 st st1 t1 ⟨hrun1, hw⟩
    have hw2 : tWfs st2.subst := by
      rw [hst2eq]
      exact tUnifyWfs st1.subst t1 (.app [] 1) m1 ⟨hw1, huni1⟩
    have hienv2 : ienvOk (fun k => k < st2.nextUvar) ienv := by
      have hnext : st2.nextUvar = st1.nextUvar := by rw [hst2eq]
      simpa [hnext] using hienv1
    have hle2 := inferExpNextUvarMono.1 l ienv e2 st2 st3 t2 hrun2
    have hienv3 := ienvOkMore st2.nextUvar st3.nextUvar ienv ⟨hienv2, hle2⟩
    have hw3 := inferExpWfs.1 l ienv e2 st2 st3 t2 ⟨hrun2, hw2⟩
    have htypeE3 := inferExpModelSound l ienv e3 st3 st4 tenv tenvE t3
      ((t2, t3) :: extraConstraints) s ⟨hrun3, hienv3, hrel, hw3, hsubAtSt4⟩
    have hw4 := inferExpWfs.1 l ienv e3 st3 st4 t3 ⟨hrun3, hw3⟩
    have hw5 : tWfs st5.subst := by
      rw [hst5eq]
      exact tUnifyWfs st4.subst t2 t3 m2 ⟨hw4, huni2⟩
    have hwalkM2 := tUnifyApply st4.subst m2 t2 t3 ⟨hw4, huni2⟩
    have hwalkEq2 : tWalkstar s t2 = tWalkstar s t3 :=
      subCompletionApply (numTvs tenvE) st5.nextUvar st5.subst extraConstraints s
        t2 t3 ⟨hw5, by simpa [hst5eq] using hwalkM2, hsub0⟩
    rw [← hwalkEq2] at htypeE3
    obtain ⟨ts3, hsubAtSt3⟩ :=
      subCompletionInfer l ienv e3 st3 t3 st4 (numTvs tenvE)
        ((t2, t3) :: extraConstraints) s ⟨hrun3, hsubAtSt4⟩
    let extra2 := ts3 ++ ((t2, t3) :: extraConstraints)
    have htypeE2 := inferExpModelSound l ienv e2 st2 st3 tenv tenvE t2 extra2 s
      ⟨hrun2, hienv2, hrel, hw2, hsubAtSt3⟩
    obtain ⟨ts2, hsubAtSt2⟩ :=
      subCompletionInfer l ienv e2 st2 t2 st3 (numTvs tenvE) extra2 s
        ⟨hrun2, hsubAtSt3⟩
    have hsubAtSt1_m : subCompletion (numTvs tenvE) st1.nextUvar m1
        (ts2 ++ extra2) s := by
      simpa [hst2eq] using hsubAtSt2
    have hsubAtSt1 : subCompletion (numTvs tenvE) st1.nextUvar st1.subst
        ((t1, .app [] 1) :: (ts2 ++ extra2)) s :=
      subCompletionUnify2 t1 (.app [] 1) st1.subst (ts2 ++ extra2) m1
        (numTvs tenvE) s st1.nextUvar ⟨huni1, hsubAtSt1_m⟩
    have htypeE1 := inferExpModelSound l ienv e1 st st1 tenv tenvE t1
      ((t1, .app [] 1) :: (ts2 ++ extra2)) s
      ⟨hrun1, hienv, hrel, hw, hsubAtSt1⟩
    have hwalkM1 := tUnifyApply st1.subst m1 t1 (.app [] 1) ⟨hw1, huni1⟩
    have hwalkS1 : tWalkstar s t1 = tWalkstar s (.app [] 1) :=
      subCompletionApply (numTvs tenvE) st2.nextUvar st2.subst
        (ts2 ++ extra2) s t1 (.app [] 1)
        ⟨hw2, by simpa [hst2eq] using hwalkM1, hsubAtSt2⟩
    rw [hwalkS1, convertT_walkstar_appNil_local s hwS 1] at htypeE1
    exact TypeE.if_ tenv tenvE e1 e2 e3 (convertT (tWalkstar s t2))
      htypeE1 htypeE2 htypeE3
  | mat e pes =>
    rcases h with ⟨hrun, hienv, hrel, hw, hsub0⟩
    have hwSt' : tWfs st'.subst :=
      inferExpWfs.1 l ienv (.mat e pes) st st' t ⟨hrun, hw⟩
    have hwS : tWfs s :=
      subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
        ⟨hwSt', hsub0⟩
    by_cases hpes : pes = []
    · simp [inferExpModel, hpes, failwith] at hrun
    · simp only [inferExpModel, hpes, ↓reduceIte] at hrun
      rw [bindSuccess] at hrun
      rcases hrun with ⟨t1, st1, hrunE, hrest1⟩
      rw [bindSuccess] at hrest1
      rcases hrest1 with ⟨t2, st2, hfresh, hrest2⟩
      rw [bindSuccess] at hrest2
      rcases hrest2 with ⟨u, st3, hrunPes, hret⟩
      cases u
      rw [retSuccess] at hret
      rcases hret with ⟨rfl, rfl⟩
      obtain ⟨ht2eq, hs2⟩ := (freshUvarSuccess st1 t2 st2).mp hfresh
      have hst2subst : st2.subst = st1.subst := by rw [hs2]
      have hst2next : st2.nextUvar = st1.nextUvar + 1 := by rw [hs2]
      obtain ⟨tsPes, hsubPes⟩ :=
        subCompletionInferPes (α := Unit) l ienv pes t1 t2 st2 ()
          st3 (numTvs tenvE) extraConstraints s ⟨hrunPes, hsub0⟩
      have hsubAtSt1 : subCompletion (numTvs tenvE) st1.nextUvar st1.subst
          (tsPes ++ extraConstraints) s := by
        have h' : subCompletion (numTvs tenvE) (st1.nextUvar + 1) st1.subst
            (tsPes ++ extraConstraints) s := by
          simpa [hst2subst, hst2next] using hsubPes
        exact subCompletionMoreVars (numTvs tenvE) st1.nextUvar 1 st1.subst _ s h'
      have htypeE := inferExpModelSound l ienv e st st1 tenv tenvE t1
        (tsPes ++ extraConstraints) s ⟨hrunE, hienv, hrel, hw, hsubAtSt1⟩
      have hleE := inferExpNextUvarMono.1 l ienv e st st1 t1 hrunE
      have hienv2 := ienvOkMore st.nextUvar st2.nextUvar ienv ⟨hienv, by omega⟩
      have hw1 := inferExpWfs.1 l ienv e st st1 t1 ⟨hrunE, hw⟩
      have hw2 : tWfs st2.subst := by simpa [hst2subst] using hw1
      have htypePes := inferPesModelSound l ienv pes t1 t2 st2 st3 tenv tenvE
        extraConstraints s ⟨hrunPes, hienv2, hrel, hw2, hsub0⟩
      unfold typePes at htypePes
      have hbranches : ∀ p body, (p, body) ∈ pes → ∃ bindings,
          (patBindings p).Nodup ∧
            TypeP (numTvs tenvE) tenv p (convertT (tWalkstar s t1)) bindings ∧
            TypeE tenv (bindVarList 0 bindings tenvE) body
              (convertT (tWalkstar s t2)) :=
        fun p body hmem => htypePes p body hmem
      exact typeE_match_source tenv tenvE e pes
        (convertT (tWalkstar s t1)) (convertT (tWalkstar s t2))
        htypeE hpes hbranches
  | let_ x e1 e2 =>
    rcases h with ⟨hrun, hienv, hrel, hw, hsub0⟩
    have hwSt' : tWfs st'.subst :=
      inferExpWfs.1 l ienv (.let_ x e1 e2) st st' t ⟨hrun, hw⟩
    have hwS : tWfs s :=
      subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
        ⟨hwSt', hsub0⟩
    simp only [inferExpModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨t1, st1, hrun1, hrest⟩
    rw [bindSuccess] at hrest
    rcases hrest with ⟨t2, st2, hrun2, hret⟩
    rw [retSuccess] at hret
    rcases hret with ⟨ht, hst2⟩
    subst t
    subst st'
    let env' : Env :=
      { ienv with infV := nsOptBind x (0, t1) ienv.infV }
    let tenvE' : TenvValExp :=
      optBindName x 0 (convertT (tWalkstar s t1)) tenvE
    have hle1 := inferExpNextUvarMono.1 l ienv e1 st st1 t1 hrun1
    have hbase := ienvOkMore st.nextUvar st1.nextUvar ienv ⟨hienv, hle1⟩
    have ht1Check := inferExpCheckT.1 l ienv e1 st st1 t1 ⟨hrun1, hienv.1⟩
    have hValOpt := ienvValOk_nsOptBind (fun k => k < st1.nextUvar)
      ienv.infV x t1 ⟨hbase.1, ht1Check⟩
    have hienv1 : ienvOk (fun k => k < st1.nextUvar) env' :=
      ⟨hValOpt, hbase.2.1, hbase.2.2⟩
    have hw1 := inferExpWfs.1 l ienv e1 st st1 t1 ⟨hrun1, hw⟩
    have hdomWalk := subCompletion_domain_local hsub0
    have hle2 := inferExpNextUvarMono.1 l env' e2 st1 st2 t2 hrun2
    have hdomPred : ∀ k, k < st1.nextUvar → k ∈ s.domain :=
      fun k hk => hdomWalk.1 k (by omega)
    have ht1CheckDom : checkT (numTvs tenvE) (fun k => k ∈ s.domain) t1 :=
      checkT_to_domain_local hdomPred (checkTZeroToNumTvs_local ht1Check)
    have hrel' : envRelSoundModel s env' tenv tenvE' := by
      cases x with
      | none =>
        simp only [env', tenvE', nsOptBind, optBindName]
        exact hrel
      | some name =>
        have hrelExt := envRelSoundExtend0 s name t1 ienv tenv tenvE
          ⟨hrel, hwS, ht1CheckDom, hdomWalk.2⟩
        simpa [env', tenvE', nsOptBind, optBindName] using hrelExt
    have hnumTvs' : numTvs tenvE' = numTvs tenvE := by
      cases x with
      | none => simp [tenvE', optBindName]
      | some name => simp [tenvE', optBindName, numTvs]
    have hsub0' : subCompletion (numTvs tenvE') st2.nextUvar st2.subst
        extraConstraints s := by
      rw [hnumTvs']
      exact hsub0
    have htypeE2 := inferExpModelSound l env' e2 st1 st2 tenv tenvE' t2
      extraConstraints s ⟨hrun2, hienv1, hrel', hw1, hsub0'⟩
    obtain ⟨ts2, hsubAtSt1'⟩ :=
      subCompletionInfer l env' e2 st1 t2 st2 (numTvs tenvE') extraConstraints s
        ⟨hrun2, hsub0'⟩
    have hsubAtSt1 : subCompletion (numTvs tenvE) st1.nextUvar st1.subst
        (ts2 ++ extraConstraints) s := by
      rw [hnumTvs'] at hsubAtSt1'
      exact hsubAtSt1'
    have htypeE1 := inferExpModelSound l ienv e1 st st1 tenv tenvE t1
      (ts2 ++ extraConstraints) s ⟨hrun1, hienv, hrel, hw, hsubAtSt1⟩
    exact TypeE.let_ tenv tenvE x e1 e2 (convertT (tWalkstar s t1))
      (convertT (tWalkstar s t2)) htypeE1 htypeE2
  | letrec funs e =>
    rcases h with ⟨hrun, hienv, hrel, hw, hsub0⟩
    have hwSt' : tWfs st'.subst :=
      inferExpWfs.1 l ienv (.letrec funs e) st st' t ⟨hrun, hw⟩
    have hwS : tWfs s :=
      subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
        ⟨hwSt', hsub0⟩
    simp only [inferExpModel] at hrun
    rw [ignoreBindSuccess] at hrun
    rcases hrun with ⟨uD, stD, hDups, hrest⟩
    rw [bindSuccess] at hrest
    rcases hrest with ⟨uvars, st1, hfresh, hrest2⟩
    rw [bindSuccess] at hrest2
    rcases hrest2 with ⟨env', stR, hretEnv, hrest3⟩
    rw [bindSuccess] at hrest3
    rcases hrest3 with ⟨funsTs, st2, hfuns, hrest4⟩
    rw [ignoreBindSuccess] at hrest4
    rcases hrest4 with ⟨uA, st3, hadd, hrest5⟩
    rw [bindSuccess] at hrest5
    rcases hrest5 with ⟨tHead, st4, hrunE, hret⟩
    rw [retSuccess] at hret
    rcases hret with ⟨ht, hst4⟩
    subst t
    subst st'
    obtain ⟨hstD, hnodup⟩ :=
      (checkDups_success l
        (fun n => MlString.concat [ofString "Duplicate function name ",
          n, ofString " in mutually recursive function definition"])
        (funs.map Prod.fst) st uD stD).mp hDups
    subst stD
    obtain ⟨huvarsEq, hst1eq⟩ :=
      (nFreshUvarSuccess (ε := Option Locs × MlString) funs.length st
        uvars st1).mp hfresh
    obtain ⟨hvalEnv, hstateR⟩ :=
      (retSuccess (nsAppend (alistToNs (List.zipWith
          (fun entry uvar => (entry.1, (0, uvar))) funs uvars)) ienv.infV)
        st1 env' stR).mp hretEnv
    subst env'
    subst stR
    let newInfV := nsAppend (alistToNs (List.zipWith
        (fun entry uvar => (entry.1, (0, uvar))) funs uvars)) ienv.infV
    let envFull : Env := { ienv with infV := newInfV }
    have hfuns' : inferFunsModel l envFull funs st1 =
        (.success funsTs, st2) := hfuns
    have hrunE' : inferExpModel l envFull e st3 =
        (.success tHead, st4) := hrunE
    obtain ⟨hlen, huA, hnnext, hni, hpure⟩ :=
      (addConstraintsSuccess l uvars funsTs st2 st3 uA).mp hadd
    obtain ⟨tsE, hsubAtSt3⟩ :=
      subCompletionInfer l envFull e st3 tHead st4 (numTvs tenvE)
        extraConstraints s ⟨hrunE', hsub0⟩
    have hsubAfterConstraints : subCompletion (numTvs tenvE) st3.nextUvar
        st2.subst ((uvars.zip funsTs) ++ (tsE ++ extraConstraints)) s :=
      subCompletionAddConstraints st2.subst (uvars.zip funsTs) st3.subst
        (numTvs tenvE) st3.nextUvar s (tsE ++ extraConstraints)
        ⟨hpure, hsubAtSt3⟩
    rw [← hnnext] at hsubAfterConstraints
    let extraFuns := (uvars.zip funsTs) ++ (tsE ++ extraConstraints)
    have hsubAtSt2 : subCompletion (numTvs tenvE) st2.nextUvar st2.subst
        extraFuns s := hsubAfterConstraints
    have hst1next : st1.nextUvar = st.nextUvar + funs.length := by rw [hst1eq]
    have hleFresh : st.nextUvar ≤ st1.nextUvar := by omega
    have hbase := ienvOkMore st.nextUvar st1.nextUvar ienv ⟨hienv, hleFresh⟩
    have huvarsChecked : ∀ y ∈ uvars,
        checkT 0 (fun k => k < st1.nextUvar) y := by
      intro y hy
      rw [huvarsEq] at hy
      rw [List.mem_map] at hy
      rcases hy with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      rw [checkT_uvar]
      omega
    have hValFull := ienvValOk_appendZipWith (fun k => k < st1.nextUvar)
      funs uvars ienv.infV ⟨hbase.1, huvarsChecked⟩
    have hienvFull : ienvOk (fun k => k < st1.nextUvar) envFull :=
      ⟨hValFull, hbase.2.1, hbase.2.2⟩
    have hwSt1 : tWfs st1.subst := by
      rw [hst1eq]
      exact hw
    have hwSt2 : tWfs st2.subst :=
      inferExpWfs.2.2.2 l envFull funs st1 st2 funsTs ⟨hfuns', hwSt1⟩
    have hwSt3 : tWfs st3.subst :=
      pureAddConstraintsWfs st2.subst (uvars.zip funsTs) st3.subst
        ⟨hpure, hwSt2⟩
    have hleFuns :=
      inferExpNextUvarMono.2.2.2 l envFull funs st1 st2 funsTs hfuns'
    have hleBody := inferExpNextUvarMono.1 l envFull e st3 st4 tHead hrunE'
    have hleFinal : st.nextUvar + funs.length ≤ st4.nextUvar := by omega
    have hsub0dom := subCompletion_domain_local hsub0
    have hsubset : {k : Nat | k < st.nextUvar + funs.length} ⊆ s.domain :=
      fun k hk => hsub0dom.1 k (lt_of_lt_of_le hk hleFinal)
    have hrelFull0 := envRelESoundLetrecMerge0 funs ienv tenv tenvE s
      st.nextUvar ⟨hwS, hsub0dom.2, hsubset, hrel⟩
    have hzipEq := pureAddConstraintsApply st2.subst (uvars.zip funsTs) st3.subst
      ⟨hwSt2, hpure⟩
    have hfstZip := List.map_fst_zip (l₁ := uvars) (l₂ := funsTs) (by omega)
    have hsndZip := List.map_snd_zip (l₁ := uvars) (l₂ := funsTs) (by omega)
    have hwalkZipEq : uvars.map (tWalkstar st3.subst) =
        funsTs.map (tWalkstar st3.subst) := by
      calc
        uvars.map (tWalkstar st3.subst)
            = ((uvars.zip funsTs).map Prod.fst).map (tWalkstar st3.subst) := by
              rw [hfstZip]
        _ = (uvars.zip funsTs).map
              (fun p : InferT × InferT => tWalkstar st3.subst p.1) := by
              rw [List.map_map]
              rfl
        _ = (uvars.zip funsTs).map
              (fun p : InferT × InferT => tWalkstar st3.subst p.2) := hzipEq
        _ = ((uvars.zip funsTs).map Prod.snd).map (tWalkstar st3.subst) := by
              rw [List.map_map]
              rfl
        _ = funsTs.map (tWalkstar st3.subst) := by rw [hsndZip]
    have hwalkEqFuns : uvars.map (tWalkstar s) = funsTs.map (tWalkstar s) :=
      subCompletionApplyList (numTvs tenvE) st3.nextUvar st3.subst
        (tsE ++ extraConstraints) s uvars funsTs
        ⟨hwSt3, hwalkZipEq, hsubAtSt3⟩
    have hmapWalkUvars : uvars.map (tWalkstar s) =
        (List.range funs.length).map
          (fun n => tWalkstar s (.uvar (st.nextUvar + n))) := by
      rw [huvarsEq, List.map_map]
      rfl
    have hrangeEq : (List.range funs.length).map
        (fun n => convertT (tWalkstar s (.uvar (st.nextUvar + n)))) =
        funsTs.map (fun ty => convertT (tWalkstar s ty)) := by
      calc
        (List.range funs.length).map (fun n =>
              convertT (tWalkstar s (.uvar (st.nextUvar + n))))
            = (uvars.map (tWalkstar s)).map convertT := by
              rw [hmapWalkUvars, List.map_map]
              rfl
        _ = (funsTs.map (tWalkstar s)).map convertT := by rw [hwalkEqFuns]
        _ = funsTs.map (fun ty => convertT (tWalkstar s ty)) := by
              rw [List.map_map]
              rfl
    have hbindingsEq := letrecLemma funs funsTs s st hrangeEq
    rw [← huvarsEq] at hrelFull0
    rw [hbindingsEq] at hrelFull0
    let bindings : List (MlString × SemanticT) :=
      List.zipWith (fun entry ty => (entry.1, convertT (tWalkstar s ty)))
        funs funsTs
    let tenvE' : TenvValExp := bindVarList 0 bindings tenvE
    have hrelFull : envRelSoundModel s envFull tenv tenvE' := hrelFull0
    have hnumTvs' : numTvs tenvE' = numTvs tenvE :=
      Flapjack.TypeSysProps.numTvsBindVarList 0 bindings tenvE
    have hsubAtSt2' : subCompletion (numTvs tenvE') st2.nextUvar st2.subst
        extraFuns s := by
      rw [hnumTvs']
      exact hsubAtSt2
    have htypeFuns := inferFunsModelSound l envFull funs st1 st2 tenv tenvE'
      funsTs extraFuns s
      ⟨hfuns', hienvFull, hrelFull, hwSt1, hsubAtSt2', hnodup⟩
    have hleToSt3 : st1.nextUvar ≤ st3.nextUvar := by omega
    have hienvSt3 : ienvOk (fun k => k < st3.nextUvar) envFull :=
      ienvOkMore st1.nextUvar st3.nextUvar envFull ⟨hienvFull, hleToSt3⟩
    have hsub0' : subCompletion (numTvs tenvE') st4.nextUvar st4.subst
        extraConstraints s := by
      rw [hnumTvs']
      exact hsub0
    have htypeBody := inferExpModelSound l envFull e st3 st4 tenv tenvE'
      tHead extraConstraints s
      ⟨hrunE', hienvSt3, hrelFull, hwSt3, hsub0'⟩
    exact TypeE.letrec tenv tenvE funs e (convertT (tWalkstar s tHead))
      bindings htypeFuns htypeBody
  | tannot e typ =>
    rcases h with ⟨hrun, hienv, hrel, hw, hsub0⟩
    have hwSt' : tWfs st'.subst :=
      inferExpWfs.1 l ienv (.tannot e typ) st st' t ⟨hrun, hw⟩
    have hwS : tWfs s :=
      subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
        ⟨hwSt', hsub0⟩
    simp only [inferExpModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨t', st1, hrunE, hrest1⟩
    rw [bindSuccess] at hrest1
    rcases hrest1 with ⟨t'', st2, hcheck, hrest2⟩
    rw [ignoreBindSuccess] at hrest2
    rcases hrest2 with ⟨u, st3, hadd, hret⟩
    rw [retSuccess] at hret
    rcases hret with ⟨ht, hst3⟩
    subst t
    subst st'
    obtain ⟨hs12, htypEq, hfreeAst, hnames⟩ :=
      (typeNameCheckSubstSuccess.1 typ l _ ienv.infT [] t'' st1 st2).mp hcheck
    subst st2
    obtain ⟨_, m, huni, hst3eq⟩ :=
      (addConstraintSuccess l t' (inferTypeSubst [] t'') st1 st3 u).mp hadd
    have hinfT : ienv.infT = tenv.t := envRelSound_infT_local hrel
    rw [hinfT] at htypEq
    have hnames' : checkTypeNames tenv.t typ = true := by
      rw [← hinfT]
      exact hnames
    have habbrev : tenvAbbrevOk tenv.t := by
      rw [← hinfT]
      exact hienv.2.2
    have hfreePaint : checkFreevars 0 [] (typeNameSubst tenv.t typ) = true :=
      Flapjack.TypeSysProps.checkFreevarsTypeNameSubst [] typ 0 tenv.t
        ⟨habbrev, hnames', hfreeAst⟩
    have hsubAtSt3_m : subCompletion (numTvs tenvE) st1.nextUvar m
        extraConstraints s := by
      simpa [hst3eq] using hsub0
    have hsubAtSt1 : subCompletion (numTvs tenvE) st1.nextUvar st1.subst
        ((t', inferTypeSubst [] t'') :: extraConstraints) s :=
      subCompletionUnify2 t' (inferTypeSubst [] t'') st1.subst extraConstraints m
        (numTvs tenvE) s st1.nextUvar ⟨huni, hsubAtSt3_m⟩
    have htypeE := inferExpModelSound l ienv e st st1 tenv tenvE t'
      ((t', inferTypeSubst [] t'') :: extraConstraints) s
      ⟨hrunE, hienv, hrel, hw, hsubAtSt1⟩
    have hw1 := inferExpWfs.1 l ienv e st st1 t' ⟨hrunE, hw⟩
    have hwSt3 : tWfs st3.subst := by
      rw [hst3eq]
      exact tUnifyWfs st1.subst t' (inferTypeSubst [] t'') m ⟨hw1, huni⟩
    have hwalkM := tUnifyApply st1.subst m t' (inferTypeSubst [] t'')
      ⟨hw1, huni⟩
    have hwalkEq : tWalkstar s t' =
        tWalkstar s (inferTypeSubst [] t'') :=
      subCompletionApply (numTvs tenvE) st3.nextUvar st3.subst extraConstraints s
        t' (inferTypeSubst [] t'') ⟨hwSt3, by simpa [hst3eq] using hwalkM, hsub0⟩
    have htannEq : convertT (tWalkstar s t') = typeNameSubst tenv.t typ := by
      rw [hwalkEq, htypEq]
      rw [tWalkstarNoVars 0 (inferTypeSubst [] (typeNameSubst tenv.t typ)) s
        ⟨hwS, inferTypeSubstEmptyCheck.1 _ hfreePaint⟩]
      rw [(inferTypeSubstNil 0).1 (typeNameSubst tenv.t typ) hfreePaint]
      exact checkFreevarsEmptyConvertUnconvertId _ 0 hfreePaint
    rw [htannEq] at htypeE
    rw [htannEq]
    exact TypeE.annotation tenv tenvE e typ hfreeAst hnames' htypeE
  | lannot e newLoc =>
    rcases h with ⟨hrun, hienv, hrel, hw, hsub0⟩
    simp only [inferExpModel] at hrun
    have htypeE := inferExpModelSound { l with loc := some newLoc } ienv e st st'
      tenv tenvE t extraConstraints s ⟨hrun, hienv, hrel, hw, hsub0⟩
    exact TypeE.location tenv tenvE e newLoc (convertT (tWalkstar s t)) htypeE
termination_by sizeOf e

private theorem inferExpListModelSound (l : LocErrInfo) (ienv : Env)
    (es : List AstHOL.Exp) (st st' : InferState) (tenv : TypeEnv)
    (tenvE : TenvValExp) (ts : List InferT)
    (extraConstraints : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT)
    (h : inferExpListModel l ienv es st = (.success ts, st') ∧
      ienvOk (fun k => k < st.nextUvar) ienv ∧
      envRelSoundModel s ienv tenv tenvE ∧ tWfs st.subst ∧
      subCompletion (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s) :
    TypeEs tenv tenvE es (ts.map (fun x => convertT (tWalkstar s x))) := by
  cases es with
  | nil =>
    rcases h with ⟨hrun, _, _, _, _⟩
    simp only [inferExpListModel, ret, Prod.mk.injEq, Exc.success.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact TypeEs.nil tenv tenvE
  | cons e es =>
    rcases h with ⟨hrun, hienv, hrel, hw, hsub0⟩
    have hwSt' : tWfs st'.subst :=
      inferExpWfs.2.1 l ienv (e :: es) st st' ts ⟨hrun, hw⟩
    have hwS : tWfs s :=
      subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
        ⟨hwSt', hsub0⟩
    simp only [inferExpListModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨t, st1, hrunE, hrest⟩
    rw [bindSuccess] at hrest
    rcases hrest with ⟨tsTail, st2, hrunTail, hret⟩
    rw [retSuccess] at hret
    rcases hret with ⟨hts, hst2⟩
    subst ts
    subst st'
    obtain ⟨tsTailC, hsubAtSt1⟩ :=
      subCompletionInferEs l ienv es st1 tsTail st2 (numTvs tenvE)
        extraConstraints s ⟨hrunTail, hsub0⟩
    have hleE := inferExpNextUvarMono.1 l ienv e st st1 t hrunE
    have hienv1 := ienvOkMore st.nextUvar st1.nextUvar ienv ⟨hienv, hleE⟩
    have hw1 := inferExpWfs.1 l ienv e st st1 t ⟨hrunE, hw⟩
    have htypeE := inferExpModelSound l ienv e st st1 tenv tenvE t
      (tsTailC ++ extraConstraints) s ⟨hrunE, hienv, hrel, hw, hsubAtSt1⟩
    have htypeTail := inferExpListModelSound l ienv es st1 st2 tenv tenvE tsTail
      extraConstraints s ⟨hrunTail, hienv1, hrel, hw1, hsub0⟩
    exact TypeEs.cons tenv tenvE e es (convertT (tWalkstar s t))
      (tsTail.map (fun x => convertT (tWalkstar s x))) htypeE htypeTail
termination_by sizeOf es

private theorem inferPesModelSound (l : LocErrInfo) (ienv : Env)
    (pes : List (Pat × AstHOL.Exp)) (t1 t2 : InferT)
    (st st' : InferState) (tenv : TypeEnv) (tenvE : TenvValExp)
    (extraConstraints : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT)
    (h : inferPesModel l ienv pes t1 t2 st = (.success (), st') ∧
      ienvOk (fun k => k < st.nextUvar) ienv ∧
      envRelSoundModel s ienv tenv tenvE ∧ tWfs st.subst ∧
      subCompletion (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s) :
    typePes (numTvs tenvE) 0 tenv tenvE pes
      (convertT (tWalkstar s t1)) (convertT (tWalkstar s t2)) := by
  cases hpesEq : pes with
  | nil =>
    unfold typePes
    intro p body hmem
    simp at hmem
  | cons pe pesTail =>
    rcases pe with ⟨p, e⟩
    rw [hpesEq] at h
    rcases h with ⟨hrun, hienv, hrel, hw, hsub0⟩
    have hwSt' : tWfs st'.subst :=
      inferExpWfs.2.2.1 l ienv ((p, e) :: pesTail) t1 t2 st st' ⟨hrun, hw⟩
    have hwS : tWfs s :=
      subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
        ⟨hwSt', hsub0⟩
    simp only [inferPesModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨vPat, stP, hpat, hrest1⟩
    rcases vPat with ⟨t1', bindings⟩
    rw [ignoreBindSuccess] at hrest1
    rcases hrest1 with ⟨uD, stD, hdups, hrest2⟩
    rw [bindSuccess] at hrest2
    rcases hrest2 with ⟨u1, stA, hadd1, hrest3⟩
    rw [bindSuccess] at hrest3
    rcases hrest3 with ⟨t2', stE, hrunE, hrest4⟩
    rw [bindSuccess] at hrest4
    rcases hrest4 with ⟨u2, stB, hadd2, hrest5⟩
    rw [bindSuccess] at hrest5
    rcases hrest5 with ⟨uT, stT, htail, hret⟩
    cases uT
    rw [retSuccess] at hret
    rcases hret with ⟨huT, hstT⟩
    subst stT
    have hsub0dom := subCompletion_domain_local hsub0
    obtain ⟨hstD, hnodupBindings⟩ :=
      (checkDups_success l
        (fun n => MlString.concat [ofString "Duplicate variable ",
          n, ofString " in pattern"]) (bindings.map Prod.fst) stP uD stD).mp hdups
    subst stD
    obtain ⟨_, m1, huni1, hstAeq⟩ :=
      (addConstraintSuccess l t1 t1' stP stA u1).mp hadd1
    obtain ⟨_, m2, huni2, hstBeq⟩ :=
      (addConstraintSuccess l t2 t2' stE stB u2).mp hadd2
    let env' : Env :=
      { ienv with infV := nsAppend (alistToNs (bindings.map
          (fun entry => (entry.1, (0, entry.2))))) ienv.infV }
    obtain ⟨tsTail, hsubAtStB_tail⟩ :=
      subCompletionInferPes (α := Unit) l ienv pesTail t1 t2 stB () st'
        (numTvs tenvE) extraConstraints s ⟨htail, hsub0⟩
    have hsubAtStE_m : subCompletion (numTvs tenvE) stE.nextUvar m2
        (tsTail ++ extraConstraints) s := by
      simpa [hstBeq] using hsubAtStB_tail
    have hsubAtStE : subCompletion (numTvs tenvE) stE.nextUvar stE.subst
        ((t2, t2') :: (tsTail ++ extraConstraints)) s :=
      subCompletionUnify2 t2 t2' stE.subst (tsTail ++ extraConstraints) m2
        (numTvs tenvE) s stE.nextUvar ⟨huni2, hsubAtStE_m⟩
    obtain ⟨tsE, hsubAtStA_e⟩ :=
      subCompletionInfer l env' e stA t2' stE (numTvs tenvE)
        ((t2, t2') :: (tsTail ++ extraConstraints)) s ⟨hrunE, hsubAtStE⟩
    have hsubAtStA_m1 : subCompletion (numTvs tenvE) stP.nextUvar m1
        (tsE ++ ((t2, t2') :: (tsTail ++ extraConstraints))) s := by
      simpa [hstAeq] using hsubAtStA_e
    have hsubAtStP : subCompletion (numTvs tenvE) stP.nextUvar stP.subst
        ((t1, t1') :: (tsE ++ ((t2, t2') :: (tsTail ++ extraConstraints)))) s :=
      subCompletionUnify2 t1 t1' stP.subst
        (tsE ++ ((t2, t2') :: (tsTail ++ extraConstraints))) m1
        (numTvs tenvE) s stP.nextUvar ⟨huni1, hsubAtStA_m1⟩
    have hrelC : ienv.infC = tenv.c := envRelSound_infC_local hrel
    have hrelT : ienv.infT = tenv.t := envRelSound_infT_local hrel
    have hctorTenv : tenvCtorOk tenv.c := by
      rw [← hrelC]
      exact hienv.2.1
    have habbrevTenv : tenvAbbrevOk tenv.t := by
      rw [← hrelT]
      exact hienv.2.2
    have hpatType := inferPSound.1 l ienv p st t1' tenv bindings stP
      (numTvs tenvE)
      ((t1, t1') :: (tsE ++ ((t2, t2') :: (tsTail ++ extraConstraints)))) s
      ⟨hpat, hw, hctorTenv, hrelC, hrelT, habbrevTenv, hsubAtStP⟩
    have hnodupPat : (patBindings p).Nodup := by
      rw [inferPatternBindings.1 l ienv p st t1' bindings stP hpat]
      exact hnodupBindings
    have hpatChecks :=
      (inferPatternCheckT.1 l ienv p st t1' bindings stP hpat).1
    have hlePat := inferPatternNextUvarMono.1 l ienv p st t1' bindings stP hpat
    have hstA_next : stA.nextUvar = stP.nextUvar := by rw [hstAeq]
    have hleToStA : st.nextUvar ≤ stA.nextUvar := by omega
    have hbaseA := ienvOkMore st.nextUvar stA.nextUvar ienv ⟨hienv, hleToStA⟩
    have hbindingsStA : ∀ entry ∈ bindings,
        checkT 0 (fun k => k < stA.nextUvar) entry.2 := by
      intro entry hentry
      rw [hstA_next]
      exact hpatChecks entry hentry
    have hValEnv' := ienvValOk_nsAppendBindings (fun k => k < stA.nextUvar)
      ienv.infV bindings ⟨hbaseA.1, hbindingsStA⟩
    have hienvEnv'A : ienvOk (fun k => k < stA.nextUvar) env' :=
      ⟨hValEnv', hbaseA.2.1, hbaseA.2.2⟩
    have hwPat := inferPatternWfs.1 l ienv p st t1' bindings stP ⟨hw, hpat⟩
    have hwA : tWfs stA.subst := by
      rw [hstAeq]
      exact tUnifyWfs stP.subst t1 t1' m1 ⟨hwPat, huni1⟩
    have hwE := inferExpWfs.1 l env' e stA stE t2' ⟨hrunE, hwA⟩
    have hstB_next : stB.nextUvar = stE.nextUvar := by rw [hstBeq]
    have hleE := inferExpNextUvarMono.1 l env' e stA stE t2' hrunE
    have hleTail := inferExpNextUvarMono.2.2.1 l ienv pesTail t1 t2 stB st'
      htail
    have hlePfinal : stP.nextUvar ≤ st'.nextUvar := by omega
    have hdomPredP : ∀ k, k < stP.nextUvar → k ∈ s.domain :=
      fun k hk => hsub0dom.1 k (by omega)
    have hbindChecked : ∀ entry ∈ bindings,
        checkT 0 (fun k => k ∈ s.domain) entry.2 := by
      intro entry hentry
      exact checkTMore5.1 entry.2 (fun k => k < stP.nextUvar) 0
        (hpatChecks entry hentry) (fun k => k ∈ s.domain) hdomPredP
    have hrelMerge := envRelSoundMerge0 s ienv bindings tenv tenvE
      ⟨hwS, hsub0dom.2, hbindChecked, hrel⟩
    let tenvEBind := bindVarList 0 (convertEnv s bindings) tenvE
    have hnumEBind : numTvs tenvEBind = numTvs tenvE :=
      Flapjack.TypeSysProps.numTvsBindVarList 0 (convertEnv s bindings) tenvE
    have hsubAtStE_num : subCompletion (numTvs tenvEBind) stE.nextUvar
        stE.subst ((t2, t2') :: (tsTail ++ extraConstraints)) s := by
      rw [hnumEBind]
      exact hsubAtStE
    have htypeBody := inferExpModelSound l env' e stA stE tenv tenvEBind t2'
      ((t2, t2') :: (tsTail ++ extraConstraints)) s
      ⟨hrunE, hienvEnv'A, hrelMerge, hwA, hsubAtStE_num⟩
    have hwalkM2 := tUnifyApply stE.subst m2 t2 t2' ⟨hwE, huni2⟩
    have hwStB : tWfs stB.subst := by
      rw [hstBeq]
      exact tUnifyWfs stE.subst t2 t2' m2 ⟨hwE, huni2⟩
    have hwalkS2 : tWalkstar s t2 = tWalkstar s t2' :=
      subCompletionApply (numTvs tenvE) stB.nextUvar stB.subst
        (tsTail ++ extraConstraints) s t2 t2'
        ⟨hwStB, by simpa [hstBeq] using hwalkM2, hsubAtStB_tail⟩
    rw [← hwalkS2] at htypeBody
    have hwalkM1 := tUnifyApply stP.subst m1 t1 t1' ⟨hwPat, huni1⟩
    have hwalkS1 : tWalkstar s t1 = tWalkstar s t1' :=
      subCompletionApply (numTvs tenvE) stA.nextUvar stA.subst
        (tsE ++ ((t2, t2') :: (tsTail ++ extraConstraints))) s t1 t1'
        ⟨hwA, by simpa [hstAeq] using hwalkM1, hsubAtStA_e⟩
    rw [← hwalkS1] at hpatType
    have hleToStB : st.nextUvar ≤ stB.nextUvar := by omega
    have hienvStB := ienvOkMore st.nextUvar stB.nextUvar ienv ⟨hienv, hleToStB⟩
    have htypeTail := inferPesModelSound l ienv pesTail t1 t2 stB st' tenv tenvE
      extraConstraints s ⟨htail, hienvStB, hrel, hwStB, hsub0⟩
    exact (typePes_cons (numTvs tenvE) 0 tenv tenvE p e pesTail
      (convertT (tWalkstar s t1)) (convertT (tWalkstar s t2))).2
      ⟨hnodupPat, ⟨convertEnv s bindings, hpatType, htypeBody⟩, htypeTail⟩
termination_by sizeOf pes
decreasing_by
  all_goals rw [hpesEq]
  all_goals simp_wf
  omega

private theorem inferFunsModelSound (l : LocErrInfo) (ienv : Env)
    (funs : List (VarN × VarN × AstHOL.Exp)) (st st' : InferState)
    (tenv : TypeEnv) (tenvE : TenvValExp) (ts : List InferT)
    (extraConstraints : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT)
    (h : inferFunsModel l ienv funs st = (.success ts, st') ∧
      ienvOk (fun k => k < st.nextUvar) ienv ∧
      envRelSoundModel s ienv tenv tenvE ∧ tWfs st.subst ∧
      subCompletion (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s ∧
      (funs.map Prod.fst).Nodup) :
    TypeFuns tenv tenvE funs
      (funs.zipWith (fun entry t => (entry.1, convertT (tWalkstar s t))) ts) := by
  cases hfunsEq : funs with
  | nil =>
    rw [hfunsEq] at h
    rcases h with ⟨hrun, _, _, _, _, _⟩
    simp only [inferFunsModel, ret, Prod.mk.injEq, Exc.success.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    simp only [List.zipWith_nil_left]
    exact TypeFuns.nil tenv tenvE
  | cons entry funsTail =>
    rcases entry with ⟨f, x, e⟩
    rw [hfunsEq] at h
    rcases h with ⟨hrun, hienv, hrel, hw, hsub0, hnodup⟩
    have hwSt' : tWfs st'.subst :=
      inferExpWfs.2.2.2 l ienv ((f, x, e) :: funsTail) st st' ts ⟨hrun, hw⟩
    have hwS : tWfs s :=
      subCompletionWfs (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s
        ⟨hwSt', hsub0⟩
    simp only [inferFunsModel] at hrun
    rw [bindSuccess] at hrun
    rcases hrun with ⟨uvar, st1, hfresh, hrest1⟩
    rw [bindSuccess] at hrest1
    rcases hrest1 with ⟨tHead, st2, hrunE, hrest2⟩
    rw [bindSuccess] at hrest2
    rcases hrest2 with ⟨tsTail, st3, hfuns, hret⟩
    rw [retSuccess] at hret
    rcases hret with ⟨hts, hst3⟩
    subst ts
    subst st3
    obtain ⟨huvarEq, hs1⟩ := (freshUvarSuccess st uvar st1).mp hfresh
    have hst1next : st1.nextUvar = st.nextUvar + 1 := by rw [hs1]
    let env' : Env := { ienv with infV := nsBind x (0, uvar) ienv.infV }
    let localEnv' : TenvValExp :=
      .bindName x 0 (convertT (tWalkstar s uvar)) tenvE
    have hwSt1 : tWfs st1.subst := by
      rw [hs1]
      exact hw
    have hleE := inferExpNextUvarMono.1 l env' e st1 st2 tHead hrunE
    have hienvSt2 : ienvOk (fun k => k < st2.nextUvar) ienv :=
      ienvOkMore st.nextUvar st2.nextUvar ienv ⟨hienv, by omega⟩
    have hwSt2 := inferExpWfs.1 l env' e st1 st2 tHead ⟨hrunE, hwSt1⟩
    have hnodupTail : (funsTail.map Prod.fst).Nodup :=
      (List.nodup_cons.mp hnodup).2
    have htypeTail := inferFunsModelSound l ienv funsTail st2 st' tenv tenvE
      tsTail extraConstraints s
      ⟨hfuns, hienvSt2, hrel, hwSt2, hsub0, hnodupTail⟩
    obtain ⟨tsTailC, hsubAtSt2_tail⟩ :=
      subCompletionInferFuns l ienv funsTail st2 tsTail st' (numTvs tenvE)
        extraConstraints s ⟨hfuns, hsub0⟩
    have hbase1 := ienvOkMore st.nextUvar st1.nextUvar ienv ⟨hienv, by omega⟩
    have huvarCheck : checkT 0 (fun k => k < st1.nextUvar) uvar := by
      rw [huvarEq, checkT_uvar]
      omega
    have hVal1 := ienvValOk_nsBind (fun k => k < st1.nextUvar) ienv.infV x uvar
      ⟨hbase1.1, huvarCheck⟩
    have hienv1 : ienvOk (fun k => k < st1.nextUvar) env' :=
      ⟨hVal1, hbase1.2.1, hbase1.2.2⟩
    have hleTail := inferExpNextUvarMono.2.2.2 l ienv funsTail st2 st' tsTail
      hfuns
    have hlt : st.nextUvar < st'.nextUvar := by omega
    have hdomWalk := subCompletion_domain_local hsub0
    have hcheckTdom : checkT (numTvs tenvE) (fun k => k ∈ s.domain) uvar := by
      rw [huvarEq, checkT_uvar]
      exact hdomWalk.1 st.nextUvar hlt
    have hrelEnv' := envRelSoundExtend0 s x uvar ienv tenv tenvE
      ⟨hrel, hwS, hcheckTdom, hdomWalk.2⟩
    have hnumLocal : numTvs localEnv' = numTvs tenvE := rfl
    have hsubAtSt2_num : subCompletion (numTvs localEnv') st2.nextUvar
        st2.subst (tsTailC ++ extraConstraints) s := by
      rw [hnumLocal]
      exact hsubAtSt2_tail
    have htypeHead := inferExpModelSound l env' e st1 st2 tenv localEnv'
      tHead (tsTailC ++ extraConstraints) s
      ⟨hrunE, hienv1, hrelEnv', hwSt1, hsubAtSt2_num⟩
    have huvarWalkCheck : checkT (numTvs tenvE) (fun _ => False)
        (tWalkstar s uvar) := by
      rw [huvarEq]
      exact hdomWalk.2 st.nextUvar (hdomWalk.1 st.nextUvar hlt)
    have htHeadChecked0 :=
      inferExpCheckT.1 l env' e st1 st2 tHead ⟨hrunE, hienv1.1⟩
    have htHeadCheckedNum : checkT (numTvs tenvE)
        (fun k => k < st2.nextUvar) tHead :=
      checkTZeroToNumTvs_local (tvs := numTvs tenvE) htHeadChecked0
    have hdomPredSt2 : ∀ k, k < st2.nextUvar → k ∈ s.domain :=
      fun k hk => hdomWalk.1 k (by omega)
    have htHeadDom := checkT_to_domain_local hdomPredSt2 htHeadCheckedNum
    have htHeadWalkCheck :=
      checkTWalkstar.1 tHead (numTvs tenvE) s ⟨hwS, htHeadDom, hdomWalk.2⟩
    have hclosedApp : checkT (numTvs tenvE) (fun _ => False)
        (.app [tWalkstar s uvar, tWalkstar s tHead] 4) := by
      rw [checkT_app]
      simp only [checkTList_cons, checkTList_nil, and_true]
      exact ⟨huvarWalkCheck, htHeadWalkCheck⟩
    have hfreeRaw := checkTToCheckFreevars (numTvs tenvE)
      (fun _ => False) _ hclosedApp
    have hfree : checkFreevars (numTvs tenvE) []
        (.app [convertT (tWalkstar s uvar),
          convertT (tWalkstar s tHead)] 4) = true := by
      simpa [convertTEqn.2] using hfreeRaw
    let bindingsTail : List (MlString × SemanticT) :=
      List.zipWith (fun entry ty => (entry.1, convertT (tWalkstar s ty)))
        funsTail tsTail
    have htypeTail' : TypeFuns tenv tenvE funsTail bindingsTail := htypeTail
    have hnotmem : f ∉ funsTail.map Prod.fst :=
      (List.nodup_cons.mp hnodup).1
    have hmapFst := Flapjack.TypeSysProps.typeFunsMapFst funsTail tenv tenvE
      bindingsTail htypeTail'
    have hnotin : f ∉ bindingsTail.map Prod.fst := by
      rw [← hmapFst]
      exact hnotmem
    have hunique : bindingsTail.lookup f = none := by
      rw [List.lookup_eq_none_iff]
      intro p hp
      have hmem : p.1 ∈ bindingsTail.map Prod.fst :=
        List.mem_map.mpr ⟨p, hp, rfl⟩
      have hne : f ≠ p.1 := by
        intro h
        apply hnotin
        rw [h]
        exact hmem
      simpa [bne_iff_ne] using hne
    rw [List.zipWith_cons_cons]
    rw [convertT_walkstar_app_local s hwS [uvar, tHead] 4]
    simp only [List.map_cons, List.map_nil]
    exact TypeFuns.cons tenv tenvE f x e funsTail bindingsTail
      (convertT (tWalkstar s uvar)) (convertT (tWalkstar s tHead))
      hfree htypeHead htypeTail' hunique
termination_by sizeOf funs
decreasing_by
  all_goals rw [hfunsEq]
  all_goals simp_wf
  omega
end

namespace ExpressionWitness

/-- Same-module relation witness for the `InferState.subst` field. -/
private theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

end ExpressionWitness

/-- Canonical map parameter witness for `infer_e_sound`'s `s`. -/
theorem holFmapAsFiniteSupportParamWitness_inferESound_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- Original `infer_e_sound`: successful expression inference produces
declarative typing after constraint completion. The constraint-unification
models use `tUnifyModel` and `tWalkstar`, equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice. This theorem carries HOL's `tWfs st.subst`
premise and completion implies well-formedness of the final `s`. Length note:
HOL proof is 657 lines (562-1218); the Lean module is 1647 lines including the
mutual case lemmas, shared helpers and assembly (about 2.5x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eSoundScript.sml" "infer_e_sound"
  (fmap_as_finite_support_relation := [InferState.subst, s])]
theorem inferESound :
    (∀ (l : LocErrInfo) (ienv : Env) (e : AstHOL.Exp) (st st' : InferState)
      (tenv : TypeEnv) (tenvE : TenvValExp) (t : InferT)
      (extraConstraints : List (InferT × InferT))
      (s : HolFiniteMapExact Nat InferT),
      inferExpModel l ienv e st = (.success t, st') ∧
        ienvOk (fun k => k < st.nextUvar) ienv ∧
        envRelSoundModel s ienv tenv tenvE ∧ tWfs st.subst ∧
        subCompletion (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s →
      TypeE tenv tenvE e (convertT (tWalkstar s t))) ∧
    (∀ (l : LocErrInfo) (ienv : Env) (es : List AstHOL.Exp)
      (st st' : InferState) (tenv : TypeEnv) (tenvE : TenvValExp)
      (ts : List InferT) (extraConstraints : List (InferT × InferT))
      (s : HolFiniteMapExact Nat InferT),
      inferExpListModel l ienv es st = (.success ts, st') ∧
        ienvOk (fun k => k < st.nextUvar) ienv ∧
        envRelSoundModel s ienv tenv tenvE ∧ tWfs st.subst ∧
        subCompletion (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s →
      TypeEs tenv tenvE es (ts.map (fun x => convertT (tWalkstar s x)))) ∧
    (∀ (l : LocErrInfo) (ienv : Env)
      (pes : List (AstHOL.Pat × AstHOL.Exp)) (t1 t2 : InferT)
      (st st' : InferState) (tenv : TypeEnv) (tenvE : TenvValExp)
      (extraConstraints : List (InferT × InferT))
      (s : HolFiniteMapExact Nat InferT),
      inferPesModel l ienv pes t1 t2 st = (.success (), st') ∧
        ienvOk (fun k => k < st.nextUvar) ienv ∧
        envRelSoundModel s ienv tenv tenvE ∧ tWfs st.subst ∧
        subCompletion (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s →
      typePes (numTvs tenvE) 0 tenv tenvE pes
        (convertT (tWalkstar s t1)) (convertT (tWalkstar s t2))) ∧
    ∀ (l : LocErrInfo) (ienv : Env)
      (funs : List (VarN × VarN × AstHOL.Exp))
      (st st' : InferState) (tenv : TypeEnv) (tenvE : TenvValExp)
      (extraConstraints : List (InferT × InferT))
      (s : HolFiniteMapExact Nat InferT) (ts : List InferT),
      inferFunsModel l ienv funs st = (.success ts, st') ∧
        ienvOk (fun k => k < st.nextUvar) ienv ∧
        envRelSoundModel s ienv tenv tenvE ∧ tWfs st.subst ∧
        subCompletion (numTvs tenvE) st'.nextUvar st'.subst extraConstraints s ∧
        (funs.map Prod.fst).Nodup →
      TypeFuns tenv tenvE funs
        (funs.zipWith (fun entry t => (entry.1, convertT (tWalkstar s t))) ts) := by
  constructor
  · intro l ienv e st st' tenv tenvE t extraConstraints s h
    exact inferExpModelSound l ienv e st st' tenv tenvE t extraConstraints s h
  constructor
  · intro l ienv es st st' tenv tenvE ts extraConstraints s h
    exact inferExpListModelSound l ienv es st st' tenv tenvE ts extraConstraints s h
  constructor
  · intro l ienv pes t1 t2 st st' tenv tenvE extraConstraints s h
    exact inferPesModelSound l ienv pes t1 t2 st st' tenv tenvE extraConstraints s h
  · intro l ienv funs st st' tenv tenvE extraConstraints s ts h
    exact inferFunsModelSound l ienv funs st st' tenv tenvE ts extraConstraints s h

end Flapjack.Compiler.Inference.InferESound
