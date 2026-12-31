module

public import Flapjack.Compiler.Inference.InferComplete.DeclarationCommon

@[expose] public section

/-! The recursive `Dletrec` case of canonical declaration completeness. -/

namespace Flapjack.Compiler.Inference.InferComplete

open Flapjack Flapjack.AstHOL Flapjack.Misc.Location Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString Flapjack.TypeSystemHOL
  Flapjack.TypeSoundInvariants Flapjack.TypeSysProps
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.Infer.TypeDefinitions
  Flapjack.Compiler.Inference.Infer.Generalise
  Flapjack.Compiler.Inference.Infer.Declaration
  Flapjack.Compiler.Inference.Infer.Substitution
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Structural
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.InferProps.Generalise
  Flapjack.Compiler.Inference.InferEComplete
  Flapjack.Compiler.Inference.InferESound
  Flapjack.Compiler.Inference.InferSound
  Flapjack.Compiler.Inference.EnvRel
  Flapjack.Compiler.Inference.TypeEDeterm
  Flapjack.Compiler.Inference.TypeDCanon
  Flapjack.Compiler.Inference.Unify
  Flapjack.Translator.Monadic.MonadBase

local instance : Nonempty InferT := ⟨.uvar 0⟩

theorem inferDCompleteCanonLetrec (n : Nat) (env : TypeEnv)
    (funs : List (MlString × MlString × AstHOL.Exp))
    (bindings : List (MlString × SemanticT)) (tvs : Nat) (loc : Locs)
    (typed : TypeFuns env (bindVarList 0 bindings (bindTvar tvs .empty)) funs bindings)
    (principal : ∀ (tvs' : Nat) (bindings' : List (MlString × SemanticT)),
      TypeFuns env (bindVarList 0 bindings' (bindTvar tvs' .empty)) funs bindings' ∧
        (∀ entry ∈ bindings', setTidsSubset (fun id => id < n) entry.2) →
        every2 tschemeInst ((tenvAddTvs tvs' bindings').map Prod.snd)
          ((tenvAddTvs tvs bindings).map Prod.snd)) :
    declGoal n env (.dletrec loc funs) 0
      ⟨alistToNs (tenvAddTvs tvs bindings), nsEmpty, nsEmpty⟩ := by
  intro ienv st1 h
  rcases h with ⟨hrel, htids, hnext, hstart⟩
  rcases hrel with ⟨hiok, htenvOk, hdom, hrelSound, hrelComplete⟩
  have hiokParts := hiok
  unfold ienvOk at hiokParts
  rcases hiokParts with ⟨hvalOk, hctor, habbrev⟩
  have hrelSoundParts := hrelSound
  unfold envRelSoundModel at hrelSoundParts
  rcases hrelSoundParts with ⟨hinfT, hinfC, _⟩
  let l : LocErrInfo := ⟨some loc, ienv.infT⟩
  let outTarget : TypeEnv :=
    ⟨alistToNs (tenvAddTvs tvs bindings), nsEmpty, nsEmpty⟩
  have hfunsMapFst : funs.map Prod.fst = bindings.map Prod.fst :=
    Flapjack.TypeSysProps.typeFunsMapFst funs env
      (bindVarList 0 bindings (bindTvar tvs .empty)) bindings typed
  have hnodupFuns : (funs.map (fun p => p.1)).Nodup :=
    Flapjack.TypeSysProps.typeFunsDistinct env
      (bindVarList 0 bindings (bindTvar tvs .empty)) funs bindings typed
  have hlenFB : funs.length = bindings.length := by
    simpa using congrArg List.length hfunsMapFst
  obtain ⟨funsTs, stF, stF', csA, sAlt, hrunFuns,
    hnuF, hniF, hpureF, hcsAlt, hsubAlt, hdomAlt, hEqBind⟩ :=
    inferFunsComplete ienv env bindings tvs funs l st1
      ⟨hiok, htenvOk, hrelComplete, typed⟩
  let uvars : List InferT := (List.range funs.length).map InferT.uvar
  let stU : InferState :=
    { nextUvar := (initInferState st1).nextUvar + funs.length,
      subst := (initInferState st1).subst,
      nextId := (initInferState st1).nextId }
  let envFVal := nsAppend (alistToNs (List.zipWith
    (fun entry uvar => (entry.1, ((0 : Nat), uvar))) funs uvars)) ienv.infV
  let envF : Env := { ienv with infV := envFVal }
  have hrunFuns' : inferFunsModel l envF funs stU = (.success funsTs, stF) := by
    simpa only [envF, envFVal, uvars, stU] using hrunFuns
  let zipBindings : List (MlString × InferT) := (funs.map Prod.fst).zip uvars
  let stAdd : InferState := { stF with subst := stF'.subst }
  let tsInput : List InferT := uvars.map (tWalkstar stF'.subst)
  have hUvarsLen : uvars.length = funs.length := by
    simp only [uvars, List.length_map, List.length_range]
  have hInit : initState (ε := Option Locs × MlString) st1 =
      (.success (), initInferState st1) := rfl
  have hNext : getNextUvar (ε := Option Locs × MlString) (initInferState st1) =
      (.success 0, initInferState st1) := rfl
  have hfresh : freshUvars (ε := Option Locs × MlString) funs.length
      (initInferState st1) = (.success uvars, stU) := by
    rw [nFreshUvarSuccess]
    constructor
    · simp only [uvars, initInferState_nextUvar, Nat.zero_add]
    · simp only [stU, initInferState_nextUvar, Nat.zero_add]
  have hdups : checkDups l
      (fun n => MlString.concat [ofString "Duplicate function name ", n,
        ofString " a mutually recursive function definition"])
      (funs.map Prod.fst) st1 = (.success (), st1) :=
    (checkDups_success (state := InferState) l
      (fun n => MlString.concat [ofString "Duplicate function name ", n,
        ofString " a mutually recursive function definition"])
      (funs.map Prod.fst) st1 () st1).2 ⟨rfl, hnodupFuns⟩
  have hretEnv : ret (state := InferState) (exception := Option Locs × MlString)
      envFVal stU = (.success envFVal, stU) := by
    simp only [ret]
  have hlenFunsTs : funs.length = funsTs.length :=
    inferFunsLength l envF funs funsTs stU stF hrunFuns'
  have hlenUVFT : uvars.length = funsTs.length := by
    rw [hUvarsLen, hlenFunsTs]
  have hrangeUV : (List.range funs.length).map
      (fun k => InferT.uvar ((initInferState st1).nextUvar + k)) = uvars := by
    simp only [uvars, initInferState_nextUvar, Nat.zero_add]
  have hpureStF' : pureAddConstraints stF.subst (uvars.zip funsTs) stF'.subst := by
    rw [hrangeUV] at hpureF
    exact hpureF
  have hwStU : tWfs stU.subst := by
    simpa only [stU] using tWfs_initInferState st1
  have hwStF : tWfs stF.subst :=
    inferExpWfs.2.2.2 l envF funs stU stF funsTs ⟨hrunFuns', hwStU⟩
  have hwalkPairsStF' : uvars.map (tWalkstar stF'.subst) =
      funsTs.map (tWalkstar stF'.subst) := by
    have hp := pureAddConstraintsApply stF.subst (uvars.zip funsTs) stF'.subst
      ⟨hwStF, hpureStF'⟩
    rw [mapZipFst (fun t => tWalkstar stF'.subst t) uvars funsTs hlenUVFT,
      mapZipSnd (fun t => tWalkstar stF'.subst t) uvars funsTs hlenUVFT] at hp
    exact hp
  have hwAlt : tWfs stF'.subst :=
    pureAddConstraintsWfs stF.subst (uvars.zip funsTs) stF'.subst
      ⟨hpureStF', hwStF⟩
  have hwalkEqAltList : uvars.map (tWalkstar sAlt) =
      funsTs.map (tWalkstar sAlt) :=
    subCompletionApplyList tvs stF'.nextUvar stF'.subst csA sAlt uvars funsTs
      ⟨hwAlt, hwalkPairsStF', hsubAlt⟩
  have hbindingsConv : convertEnv sAlt zipBindings = bindings := by
    have hconvZip : convertEnv sAlt zipBindings =
        List.zipWith (fun entry t => (entry.1, convertT (tWalkstar sAlt t)))
          funs funsTs :=
      (zipFunsConvertEq funs uvars funsTs sAlt hUvarsLen
        (by simpa using hlenFunsTs.symm) hwalkEqAltList).symm
    rw [hconvZip]
    apply List.ext_getElem
    · simp only [List.length_zipWith]
      rw [← hlenFunsTs, min_self, hlenFB]
    · intro i hiZip hiB
      have hiF : i < funs.length := List.lt_length_left_of_zipWith hiZip
      have hiT : i < funsTs.length := List.lt_length_right_of_zipWith hiZip
      have hname : (funs[i]'hiF).1 = (bindings[i]'hiB).1 := by
        have h := congrArg (fun l : List MlString => l[i]?) hfunsMapFst
        rw [List.getElem?_map, List.getElem?_map,
          List.getElem?_eq_getElem hiF, List.getElem?_eq_getElem hiB] at h
        simp only [Option.map_some, Option.some.injEq] at h
        exact h
      have htype : convertT (tWalkstar sAlt (funsTs[i]'hiT)) =
          (bindings[i]'hiB).2 := by
        have h := congrArg (fun l : List SemanticT => l[i]?) hEqBind
        rw [List.getElem?_map, List.getElem?_map,
          List.getElem?_eq_getElem hiB, List.getElem?_eq_getElem hiT] at h
        simp only [Option.map_some, Option.some.injEq] at h
        exact h.symm
      simp only [List.getElem_zipWith]
      exact Prod.ext hname htype
  have hpureAdd : pureAddConstraints stF.subst (uvars.zip funsTs) stAdd.subst := by
    simpa only [stAdd] using hpureStF'
  have haddRun : addConstraintsModel l uvars funsTs stF = (.success (), stAdd) :=
    (addConstraintsSuccess l uvars funsTs stF stAdd ()).2
      ⟨hlenUVFT, rfl, rfl, rfl, hpureAdd⟩
  have hApplyRun : applySubstList (error := Option Locs × MlString)
      uvars stAdd = (.success tsInput, stAdd) := by
    refine (applySubstListSuccess (ε := Option Locs × MlString)
      uvars stAdd tsInput stAdd).2 ⟨rfl, ?_⟩
    simp only [tsInput, stAdd]
  generalize hgen :
    generaliseListMap 0 0 HolFiniteMapExact.holEmpty tsInput = result
  rcases result with ⟨numGen, sGen, ts'⟩
  let outIenv : Env :=
    ⟨alistToNs (List.zipWith
        (fun entry t => (entry.1, (numGen, t))) funs ts'),
      nsEmpty, nsEmpty⟩
  let out : TypeEnv :=
    ⟨alistToNs (zipBindings.map
        (fun entry => (entry.1, (tvs, convertT (tWalkstar sAlt entry.2))))),
      nsEmpty, nsEmpty⟩
  have hOutEq : out = outTarget := by
    simp only [out, outTarget, tenvAddTvs]
    rw [← hbindingsConv]
    simp only [convertEnv, List.map_map, Function.comp_def]
  have hgenMap : generaliseListMap 0 0 HolFiniteMapExact.holEmpty
      (uvars.map (tWalkstar stF'.subst)) = (numGen, sGen, ts') := by
    simpa only [tsInput] using hgen
  have hleFuns : funs.length ≤ stF'.nextUvar := by
    have h := inferExpNextUvarMono.2.2.2 l envF funs stU stF funsTs hrunFuns'
    have hnu : stF.nextUvar = stF'.nextUvar := hnuF
    simpa [stU, initInferState_nextUvar, hnu] using h
  have huvarsCheck : ∀ y ∈ uvars,
      checkT 0 (fun k => k < stF'.nextUvar) y := by
    intro y hy
    simp only [uvars, List.mem_map, List.mem_range] at hy
    rcases hy with ⟨i, hi, rfl⟩
    rw [checkT_uvar]
    omega
  have hGenResult := generaliseComplete (TC_unit := 0) 0 stF'.subst uvars
    numGen sGen ts' stF'.nextUvar (fun id => id < n)
    ⟨hgenMap, hwAlt, hcsAlt, huvarsCheck⟩
  obtain ⟨ec1, lastSub, htsOut, hwLast, hsubcomp, hinfTids⟩ := hGenResult
  have hsubcomp' : subCompletion numGen stF'.nextUvar stF'.subst ec1 lastSub := by
    simpa using hsubcomp
  have hOutIenvEq : (⟨alistToNs (zipBindings.map
      (fun entry => (entry.1, (numGen, tWalkstar lastSub entry.2)))),
      nsEmpty, nsEmpty⟩ : Env) = outIenv := by
    have hzipOut : List.zipWith
        (fun entry t => (entry.1, (numGen, t))) funs ts' =
        zipBindings.map
          (fun entry => (entry.1, (numGen, tWalkstar lastSub entry.2))) := by
      rw [htsOut]
      exact zipFunsOut funs uvars lastSub numGen hUvarsLen
    unfold outIenv
    simp only [hzipOut]
  have hframe : inferDeclModel ienv (.dletrec loc funs) st1 =
      (.success outIenv, stAdd) := by
    simp only [inferDeclModel]
    dsimp only [l, outIenv]
    rw [ignoreBindSuccess]
    refine ⟨(), st1, hdups, ?_⟩
    rw [bindSuccess]
    refine ⟨(), initInferState st1, hInit, ?_⟩
    rw [bindSuccess]
    refine ⟨0, initInferState st1, hNext, ?_⟩
    rw [bindSuccess]
    refine ⟨uvars, stU, hfresh, ?_⟩
    rw [bindSuccess]
    refine ⟨envFVal, stU, hretEnv, ?_⟩
    rw [bindSuccess]
    refine ⟨funsTs, stF, hrunFuns', ?_⟩
    rw [bindSuccess]
    refine ⟨(), stAdd, haddRun, ?_⟩
    rw [bindSuccess]
    refine ⟨tsInput, stAdd, hApplyRun, ?_⟩
    simp only [hgen]
    rfl
  have hndZip : (zipBindings.map Prod.fst).Nodup := by
    have hmap := mapZipFst (fun x : MlString => x) (funs.map Prod.fst) uvars
      (by simpa only [List.length_map] using hUvarsLen.symm)
    have hzipName : zipBindings.map Prod.fst = funs.map Prod.fst := by
      change List.map (fun p : MlString × InferT => p.1)
          ((funs.map Prod.fst).zip uvars) = funs.map Prod.fst
      simpa only [List.map_id'] using hmap
    rw [hzipName]
    exact hnodupFuns
  have hcheckInfZip : ∀ e ∈ zipBindings,
      checkT numGen (fun _ => False) (tWalkstar lastSub e.2) := by
    intro e he
    exact finalSubCheckedLocal numGen stF'.nextUvar e.2 stF'.subst ec1 lastSub
      hsubcomp' hwLast (huvarsCheck e.2 (List.of_mem_zip he).2)
  have hcheckDeclZip : ∀ e ∈ zipBindings,
      checkT tvs (fun _ => False) (tWalkstar sAlt e.2) := by
    intro e he
    have hu : e.2 ∈ uvars := (List.of_mem_zip he).2
    simp only [uvars, List.mem_map, List.mem_range] at hu
    rcases hu with ⟨i, hi, hpi⟩
    rw [← hpi]
    have hiDom : i ∈ sAlt.domain := by
      rw [hdomAlt]
      simp only [Set.mem_ofPred_eq]
      omega
    have hlook : sAlt.lookup i ≠ none := by
      simpa [HolFiniteMapExact.domain] using hiDom
    simpa using hsubAlt.2.2 i hlook
  let baseTids : Nat → Prop := fun id => id < n
  have hprim : primTids true baseTids := startTypeIdPrimTidsCount n hstart
  have hzero : baseTids 0 := by
    simp only [baseTids]
    have hs := hstart
    unfold Infer.startTypeId at hs
    omega
  have hinitSub : infSetTidsSubst baseTids (initInferState st1).subst := by
    rw [initInferState_subst]
    simpa [HolFiniteMapExact.holEmpty] using infSetTidsSubstEmpty (α := Nat) baseTids
  have hienvFSet : infSetTidsIenv baseTids envF := by
    have hl : ∀ entry ∈ List.zipWith
        (fun entry uvar => (entry.1, ((0 : Nat), uvar))) funs uvars,
        infSetTidsSubset baseTids entry.2.2 := by
      intro entry hentry
      obtain ⟨_x, _hx, y, hy, hz⟩ :=
        memZipWithPair (fun entry uvar => (entry.1, ((0 : Nat), uvar)))
          funs uvars entry hentry
      rw [hz]
      have hy' := hy
      simp only [uvars, List.mem_map] at hy'
      rcases hy' with ⟨i, _hi, hpi⟩
      rw [← hpi]
      exact infSetTidsSubsetUvar baseTids i
    have h := infSetTidsIenvAlistV htids
      (List.zipWith (fun entry uvar => (entry.1, ((0 : Nat), uvar))) funs uvars) hl
    simpa only [envF, envFVal] using h
  have hFunsSet := (inferEInfSetTids baseTids).2.2.2 l envF funs stU funsTs
    stF hrunFuns' ⟨hprim, hienvFSet, by simpa only [stU] using hinitSub,
      hwStU⟩
  have hPureSet : infSetTidsSubst baseTids stF'.subst := by
    refine pureAddConstraintsSetTids stF.subst (uvars.zip funsTs) stF'.subst
      baseTids ⟨hwStF, ?_, ?_, hFunsSet.2, hpureStF'⟩
    · intro t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      have ha : p.1 ∈ uvars := (List.of_mem_zip hp).1
      simp only [uvars, List.mem_map] at ha
      rcases ha with ⟨i, _hi, hpi⟩
      rw [← hpi]
      exact infSetTidsSubsetUvar baseTids i
    · intro t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      exact hFunsSet.1 p.2 (List.of_mem_zip hp).2
  have hSubLastSet : infSetTidsSubst baseTids lastSub :=
    hinfTids ⟨hzero, hPureSet⟩
  have hnumBindTenv : Flapjack.TypeSystemHOL.numTvs
      (bindTvar numGen TenvValExp.empty) = numGen := by
    simpa [Flapjack.TypeSystemHOL.numTvs] using
      (bindTvar_rewrites.2.1 numGen TenvValExp.empty)
  let bindingsSem : List (MlString × SemanticT) := convertEnv lastSub zipBindings
  let tenvV : TenvValExp := bindVarList 0 bindingsSem (bindTvar numGen .empty)
  have hrelSoundExt : envRelSoundModel HolFiniteMapExact.holEmpty ienv env
      (bindTvar numGen .empty) :=
    envRelSoundExtendTvs HolFiniteMapExact.holEmpty ienv env () numGen
      ⟨tWfsEmpty, hrelSound⟩
  have hrelSoundLast : envRelSoundModel lastSub ienv env
      (bindTvar numGen .empty) :=
    envRelESoundEmptyTo lastSub ienv env (bindTvar numGen .empty)
      ⟨hwLast, hiok, hrelSoundExt⟩
  have hgroundLast : ∀ uv, uv ∈ lastSub.domain →
      checkT (Flapjack.TypeSystemHOL.numTvs (bindTvar numGen TenvValExp.empty))
        (fun _ => False) (tWalkstar lastSub (.uvar uv)) := by
    intro uv huv
    rw [hnumBindTenv]
    have hlook : lastSub.lookup uv ≠ none := by
      simpa [HolFiniteMapExact.domain] using huv
    exact hsubcomp'.2.2 uv hlook
  have hbindCheckLast : ∀ p ∈ zipBindings,
      checkT 0 (fun k => k ∈ lastSub.domain) p.2 := by
    intro p hp
    have hp2 : p.2 ∈ uvars := (List.of_mem_zip hp).2
    simp only [uvars, List.mem_map, List.mem_range] at hp2
    rcases hp2 with ⟨i, hi, hpi⟩
    rw [← hpi, checkT_uvar]
    change lastSub.lookup i ≠ none
    exact hsubcomp'.2.1 i (by omega)
  have hmerge := envRelSoundMerge0 lastSub ienv zipBindings env
    (bindTvar numGen .empty)
    ⟨hwLast, hgroundLast, hbindCheckLast, hrelSoundLast⟩
  have hmapEnv : zipBindings.map
      (fun p : MlString × InferT => (p.1, ((0 : Nat), p.2))) =
      List.zipWith (fun entry uvar => (entry.1, ((0 : Nat), uvar))) funs uvars :=
    zipBindings_mapFst funs uvars hUvarsLen
  have hmergeEnv : envRelSoundModel lastSub envF env tenvV := by
    simpa only [envF, envFVal, tenvV, bindingsSem, hmapEnv] using hmerge
  have hnumTenvV : Flapjack.TypeSystemHOL.numTvs tenvV = numGen := by
    have h1 := Flapjack.TypeSysProps.numTvsBindVarList 0 bindingsSem
      (bindTvar numGen TenvValExp.empty)
    exact h1.trans hnumBindTenv
  have hsubNu : subCompletion numGen stF.nextUvar stF'.subst ec1 lastSub := by
    rw [hnuF]
    exact hsubcomp'
  have hcomb := subCompletionAddConstraints stF.subst (uvars.zip funsTs)
    stF'.subst numGen stF.nextUvar lastSub ec1 ⟨hpureStF', hsubNu⟩
  have hsubFuns : subCompletion (Flapjack.TypeSystemHOL.numTvs tenvV)
      stF.nextUvar stF.subst ((uvars.zip funsTs) ++ ec1) lastSub := by
    rw [hnumTenvV]
    exact hcomb
  have hiokOld : ienvOk (fun k => k < stU.nextUvar) ienv :=
    ienvOk_of_false (n := stU.nextUvar) hiok
  have huvarsCheckStU : ∀ y ∈ uvars,
      checkT 0 (fun k => k < stU.nextUvar) y := by
    intro y hy
    simp only [uvars, List.mem_map, List.mem_range] at hy
    rcases hy with ⟨i, hi, rfl⟩
    rw [checkT_uvar]
    have hstU : stU.nextUvar = funs.length := by
      simp only [stU, initInferState_nextUvar, Nat.zero_add]
    rw [hstU]
    exact hi
  have hvalOld : ienvValOk (fun k => k < stU.nextUvar) ienv.infV := hiokOld.1
  have hValFull := ienvValOk_appendZipWith (fun k => k < stU.nextUvar)
    funs uvars ienv.infV ⟨hvalOld, huvarsCheckStU⟩
  have hienvStart : ienvOk (fun k => k < stU.nextUvar) envF := by
    refine ⟨?_, hiokOld.2.1, hiokOld.2.2⟩
    simpa only [envF, envFVal] using hValFull
  have hTypeFunsRaw := inferESound.2.2.2 l envF funs stU stF env tenvV
    ((uvars.zip funsTs) ++ ec1) lastSub funsTs
    ⟨hrunFuns', hienvStart, hmergeEnv, hwStU, hsubFuns, hnodupFuns⟩
  have hwalkEqLastList : uvars.map (tWalkstar lastSub) =
      funsTs.map (tWalkstar lastSub) :=
    subCompletionApplyList numGen stF'.nextUvar stF'.subst ec1 lastSub uvars funsTs
      ⟨hwAlt, hwalkPairsStF', hsubcomp'⟩
  have hzipConvLast : List.zipWith
      (fun entry t => (entry.1, convertT (tWalkstar lastSub t))) funs funsTs =
      convertEnv lastSub zipBindings :=
    zipFunsConvertEq funs uvars funsTs lastSub hUvarsLen
      (by simpa using hlenFunsTs.symm) hwalkEqLastList
  have hTypeFuns : TypeFuns env tenvV funs bindingsSem := by
    have h := hTypeFunsRaw
    rw [hzipConvLast] at h
    exact h
  have hBound : ∀ entry ∈ bindingsSem,
      setTidsSubset baseTids entry.2 := by
    intro entry hentry
    dsimp only [bindingsSem] at hentry
    simp only [convertEnv, List.mem_map] at hentry
    rcases hentry with ⟨pair, hpairMem, hpairEq⟩
    rcases pair with ⟨pairName, orig⟩
    rcases hpairEq with ⟨rfl, rfl⟩
    have huVar : orig ∈ uvars := (List.of_mem_zip hpairMem).2
    have hbindSub : infSetTidsSubset baseTids orig := by
      have hu := huVar
      simp only [uvars, List.mem_map] at hu
      rcases hu with ⟨i, _hi, hpi⟩
      rw [← hpi]
      exact infSetTidsSubsetUvar baseTids i
    have hwalkSet : infSetTidsSubset baseTids (tWalkstar lastSub orig) :=
      tWalkstarSetTids lastSub orig (tWalkstar lastSub orig) baseTids
        ⟨hwLast, hSubLastSet, hbindSub, rfl⟩
    intro id hid
    have hidUn : infSetTids (tWalkstar lastSub orig) id := by
      have htmp := hid
      rw [← infSetTidsUnconvert (convertT (tWalkstar lastSub orig))] at htmp
      have hunconv := checkTEmptyUnconvertConvertId (tWalkstar lastSub orig)
        numGen (finalSubCheckedLocal numGen stF'.nextUvar orig stF'.subst
          ec1 lastSub hsubcomp' hwLast (huvarsCheck orig huVar))
      rw [hunconv] at htmp
      exact htmp
    exact hwalkSet id hidUn
  have hinstSound : ∀ e ∈ zipBindings,
      tschemeInst (numGen, convertT (tWalkstar lastSub e.2))
        (tvs, convertT (tWalkstar sAlt e.2)) := by
    have hprincipal := principal numGen bindingsSem ⟨hTypeFuns, hBound⟩
    dsimp only [bindingsSem] at hprincipal
    rw [mapSndTenvAddTvsConvertEnv numGen lastSub zipBindings,
      ← hbindingsConv, mapSndTenvAddTvsConvertEnv tvs sAlt zipBindings] at hprincipal
    intro e he
    exact every2MapMember hprincipal e he
  have hwSAlt : tWfs sAlt :=
    subCompletionWfs tvs stF'.nextUvar stF'.subst csA sAlt ⟨hwAlt, hsubAlt⟩
  have hgroundSAlt : ∀ uv, uv ∈ sAlt.domain →
      checkT tvs (fun _ => False) (tWalkstar sAlt (.uvar uv)) := by
    intro uv huv
    have hlook : sAlt.lookup uv ≠ none := by
      simpa [HolFiniteMapExact.domain] using huv
    exact hsubAlt.2.2 uv hlook
  have hwalkOrigDomAlt : ∀ orig ∈ uvars,
      checkT 0 (fun x => x ∈ sAlt.domain) (tWalkstar stF'.subst orig) := by
    intro orig horig
    have hUnionS := checkSMore3 stF'.subst (fun k => k < stF'.nextUvar) 0
      hcsAlt (fun v => v < stF'.nextUvar ∨ v ∈ stF'.subst.domain)
      (fun v hv => Or.inl hv)
    have hUnionT := checkTMore5.1 orig (fun k => k < stF'.nextUvar) 0
      (huvarsCheck orig horig)
      (fun v => v < stF'.nextUvar ∨ v ∈ stF'.subst.domain)
      (fun v hv => Or.inl hv)
    have hcheck := tWalkstarCheck stF'.subst orig 0
      (fun k => k < stF'.nextUvar) ⟨hwAlt, hUnionS, hUnionT⟩
    have hpred : (fun k => k < stF'.nextUvar) = (fun x => x ∈ sAlt.domain) := by
      funext k
      rw [hdomAlt]
      simp
    simpa only [hpred] using hcheck
  have hwalkOrigVarsAlt : ∀ orig ∈ uvars,
      ∀ x, tVars (tWalkstar stF'.subst orig) x → x ∈ sAlt.domain := by
    intro orig horig x hx
    have hE := hwalkOrigDomAlt orig horig
    have hx' : x ∈ Set.ofPred (tVars (tWalkstar stF'.subst orig)) := by
      simpa only [Set.mem_ofPred_eq] using hx
    have hres := (checkTTVars 0 (fun v => v ∈ sAlt.domain)
      (tWalkstar stF'.subst orig) hE) hx'
    simpa only [Set.mem_ofPred_eq] using hres
  have hgenEmpty := generaliseSubstEmpty 0
    (uvars.map (tWalkstar stF'.subst)) numGen sGen ts' hgenMap
  have htsInfer : ts' =
      (uvars.map (tWalkstar stF'.subst)).map (inferSubst sGen) :=
    hgenEmpty.2.2.2
  have hmapWalk : uvars.map (tWalkstar lastSub) =
      uvars.map (fun orig => inferSubst sGen (tWalkstar stF'.subst orig)) := by
    rw [← htsOut, htsInfer]
    simp only [List.map_map, Function.comp_def]
  have htsGenPoint : ∀ orig ∈ uvars,
      tWalkstar lastSub orig = inferSubst sGen (tWalkstar stF'.subst orig) :=
    map_eq_imp_forall_mem hmapWalk
  have hFrangeEmpty : holFrange (HolFiniteMapExact.empty : HolFiniteMapExact Nat Nat) ⊆
      {v : Nat | v < 0} := by
    intro v hv
    simp [holFrange, HolFiniteMapExact.empty, HolFiniteMapExact.domain] at hv
  have hEmptyCheck : ∀ x, x ∈ ([] : List InferT) →
      checkT tvs (fun _ => False) x := by
    intro x hx
    cases hx
  have hEmptyMap : ∀ x,
      x ∈ (HolFiniteMapExact.empty : HolFiniteMapExact Nat Nat).domain →
      holEl (holFapply (HolFiniteMapExact.empty : HolFiniteMapExact Nat Nat) x)
          ([] : List InferT) = tWalkstar sAlt (.uvar x) := by
    intro x hx
    simp [HolFiniteMapExact.empty, HolFiniteMapExact.domain] at hx
  have hgenAlt : generaliseListMap 0 0 HolFiniteMapExact.holEmpty
      (uvars.map (tWalkstar stF'.subst)) =
      (numGen, sGen, uvars.map (tWalkstar lastSub)) := by
    rw [← htsOut]
    exact hgenMap
  have hwalkVarsListAlt : ∀ t ∈ uvars.map (tWalkstar stF'.subst),
      ∀ x, tVars t x → x ∈ sAlt.domain := by
    intro t ht x hx
    rw [List.mem_map] at ht
    rcases ht with ⟨orig, horig, rfl⟩
    exact hwalkOrigVarsAlt orig horig x hx
  have hwalkCheckListAlt : ∀ t ∈ uvars.map (tWalkstar stF'.subst),
      checkT 0 (fun x => x ∈ sAlt.domain) t := by
    intro t ht
    rw [List.mem_map] at ht
    rcases ht with ⟨orig, horig, rfl⟩
    exact hwalkOrigDomAlt orig horig
  obtain ⟨subst', hsubstLen, hsubstCheck, hsubstMap⟩ :=
    (generaliseSubstExist sAlt tvs ⟨hwSAlt, hgroundSAlt⟩).2
      (uvars.map (tWalkstar stF'.subst))
      [] 0 HolFiniteMapExact.empty numGen sGen
      (uvars.map (tWalkstar lastSub))
      ⟨by simp, hFrangeEmpty, hEmptyCheck, hwalkVarsListAlt, hwalkCheckListAlt,
        hEmptyMap, hgenAlt⟩
  have hrangeGen : ∀ k v, sGen.lookup k = some v → v < subst'.length := by
    intro k v hk
    have hmem : k ∈ sGen.domain := by
      change sGen.lookup k ≠ none
      simp [hk]
    obtain ⟨tv, hlook, hlt⟩ := hgenEmpty.2.1 k hmem
    rw [hk] at hlook
    simp only [Option.some.injEq] at hlook
    subst tv
    have hlt' : v < numGen := by simpa using hlt
    simpa [hsubstLen] using hlt'
  have hsubmapStAlt : stF'.subst.submap sAlt :=
    (pureAddConstraintsSuccess stF'.subst csA sAlt ⟨hwAlt, hsubAlt.1⟩).1
  have hdbEqOf : ∀ orig ∈ uvars,
      inferDeBruijnSubst subst' (inferSubst sGen (tWalkstar stF'.subst orig)) =
        tWalkstar sAlt orig := by
    intro orig hu
    have hvarEq : ∀ x, tVars (tWalkstar stF'.subst orig) x →
        holEl ((sGen.lookup x).getD 0) subst' = tWalkstar sAlt (.uvar x) := by
      intro x hx
      have hxDom : x ∈ sGen.domain := by
        rw [hgenEmpty.1]
        exact ⟨tWalkstar stF'.subst orig, List.mem_map.mpr ⟨orig, hu, rfl⟩, hx⟩
      have hrel := hsubstMap x hxDom
      cases hlk : sGen.lookup x with
      | none =>
        have hnot : x ∉ sGen.domain := by
          simp [HolFiniteMapExact.domain, hlk]
        exact absurd hxDom hnot
      | some v =>
        simpa [hlk, Flapjack.holFapply, List.nil_append] using hrel
    have hvarMem : ∀ x, tVars (tWalkstar stF'.subst orig) x → x ∈ sGen.domain := by
      intro x hx
      rw [hgenEmpty.1]
      exact ⟨tWalkstar stF'.subst orig, List.mem_map.mpr ⟨orig, hu, rfl⟩, hx⟩
    have hdb := (inferDeBruijnSubstInferSubstWalkstar sGen subst' ()
      (fun x => x ∈ sAlt.domain) sAlt ⟨hrangeGen, hwSAlt⟩).1
      (tWalkstar stF'.subst orig)
      ⟨hvarEq, hwalkOrigDomAlt orig hu, hvarMem⟩
    have hback : tWalkstar sAlt (tWalkstar stF'.subst orig) = tWalkstar sAlt orig :=
      (tWalkstarSubmap stF'.subst sAlt orig ⟨hsubmapStAlt, hwSAlt⟩).symm
    rw [hback] at hdb
    exact hdb
  have hinstComplete : ∀ e ∈ zipBindings,
      tschemeInst (tvs, convertT (tWalkstar sAlt e.2))
        (numGen, convertT (tWalkstar lastSub e.2)) := by
    intro entry hentry
    rcases entry with ⟨ename, orig⟩
    have hu : orig ∈ uvars := (List.of_mem_zip hentry).2
    have htsPoint := htsGenPoint orig hu
    have hcheckInfOrig : checkT numGen (fun _ => False)
        (inferSubst sGen (tWalkstar stF'.subst orig)) := by
      rw [← htsPoint]
      exact hcheckInfZip (ename, orig) hentry
    have hdeBruijn := (deBruijnSubstConvert numGen subst').1
      (inferSubst sGen (tWalkstar stF'.subst orig)) hcheckInfOrig
    have hdbEq := hdbEqOf orig hu
    have hwalkEq := hdeBruijn.trans (congrArg convertT hdbEq)
    rw [htsPoint]
    simp only [tschemeInst]
    refine ⟨subst'.map convertT, ?_, ?_, ?_, ?_⟩
    · simp [hsubstLen]
    · exact checkTToCheckFreevars numGen (fun _ => False)
        (inferSubst sGen (tWalkstar stF'.subst orig)) hcheckInfOrig
    · rw [List.all_eq_true]
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact checkTToCheckFreevars tvs (fun _ => False) y (hsubstCheck y hy)
    · exact hwalkEq
  have hcommon := envRelOutputSoundComplete zipBindings hndZip
    lastSub sAlt numGen tvs hcheckInfZip hcheckDeclZip hinstSound hinstComplete
  dsimp only at hcommon
  rcases hcommon with ⟨hSoundOut, hCompleteOut, hPathOut⟩
  have hiokOut : ienvOk (fun _ => False) outIenv :=
    inferDeclCheck.1 (.dletrec loc funs) ienv st1 stAdd outIenv ⟨hframe, hiok⟩
  have hcanon : TypeDCanon n env (.dletrec loc funs) 0 outTarget :=
    TypeDCanon.recursive n env funs bindings tvs loc typed principal
  have htenvOut : tenvOk outTarget :=
    typeDCanonTenvOk.1 n env _ 0 outTarget hcanon htenvOk
  have hrelOut : envRelModel out outIenv := by
    refine ⟨hiokOut, ?_, ?_, ?_, ?_⟩
    · rw [hOutEq]
      exact htenvOut
    · intro path
      rw [← hOutIenvEq]
      exact hPathOut path
    · simpa only [← hOutIenvEq] using hSoundOut
    · simpa only [← hOutIenvEq] using hCompleteOut
  have hstNext : stAdd.nextId = st1.nextId + 0 := by
    have hFunsNextId := inferExpNextIdConst.2.2.2 l envF funs stU stF funsTs hrunFuns'
    dsimp only [stAdd]
    rw [← hFunsNextId]
    dsimp only [stU]
    simp only [initInferState, Nat.add_zero]
  refine ⟨outIenv, stAdd, ?_, hstNext, hframe⟩
  change envRelModel outTarget outIenv
  rw [← hOutEq]
  exact hrelOut

end Flapjack.Compiler.Inference.InferComplete
