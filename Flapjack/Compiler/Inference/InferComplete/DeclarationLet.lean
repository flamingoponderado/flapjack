module

public import Flapjack.Compiler.Inference.InferComplete.DeclarationCommon

@[expose] public section

/-! The polynomial `Dlet` case of canonical declaration completeness. -/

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

theorem inferDCompleteCanonLet (n : Nat) (tvs : Nat) (env : TypeEnv)
    (p : Pat) (e : AstHOL.Exp) (t : SemanticT)
    (bindings : List (MlString × SemanticT)) (loc : Locs)
    (value : isValue e = true) (distinct : (patBindings p).Nodup)
    (pattern : TypeP tvs env p t bindings)
    (expression : TypeE env (bindTvar tvs .empty) e t)
    (principal : ∀ tvs' bindings' t',
      TypeP tvs' env p t' bindings' ∧
        TypeE env (bindTvar tvs' .empty) e t' ∧
        (∀ entry ∈ bindings', setTidsSubset (fun id => id < n) entry.2) →
        every2 tschemeInst ((tenvAddTvs tvs' bindings').map Prod.snd)
          ((tenvAddTvs tvs bindings).map Prod.snd)) :
    declGoal n env (.dlet loc p e) 0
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
  have hctorTenv : tenvCtorOk env.c := by
    rw [← hinfC]
    exact hctor
  have habbrevTenv : tenvAbbrevOk env.t := by
    rw [← hinfT]
    exact habbrev
  let l : LocErrInfo := ⟨some loc, ienv.infT⟩
  let outTarget : TypeEnv :=
    ⟨alistToNs (tenvAddTvs tvs bindings), nsEmpty, nsEmpty⟩
  have hrelCompleteBind : envRelCompleteModel HolFiniteMapExact.holEmpty
      ienv env (bindTvar tvs .empty) :=
    envRelCompleteBind ienv env tvs hrelComplete
  obtain ⟨tE, tP, newBindings, stE, stP, sUnify, csP, s0,
    hrunE, hrunP, hunify, hsubP, hdomP, htP, htE, hwUnify,
    hcheckNew0, hconvNew⟩ :=
    inferPEComplete ienv env tvs p t bindings e l st1
      ⟨hiok, hrelCompleteBind, distinct, pattern, expression⟩
  have hpatNames : newBindings.map Prod.fst = patBindings p :=
    (inferPatternBindings.1 l ienv p stE tP newBindings stP hrunP).symm
  have hnewDistinct : (newBindings.map Prod.fst).Nodup := by
    rw [hpatNames]
    exact distinct
  have hInit : initState (ε := Option Locs × MlString) st1 =
      (.success (), initInferState st1) := rfl
  have hNext : getNextUvar (ε := Option Locs × MlString) (initInferState st1) =
      (.success 0, initInferState st1) := rfl
  have hiokInit : ienvOk (fun k => k < (initInferState st1).nextUvar) ienv :=
    ienvOk_of_false (n := (initInferState st1).nextUvar) hiok
  have hvalInit : ienvValOk (fun k => k < (initInferState st1).nextUvar)
      ienv.infV := hiokInit.1
  have hwInit : tWfs (initInferState st1).subst := tWfs_initInferState st1
  have hcsInit : checkS 0 (fun k => k < (initInferState st1).nextUvar)
      (initInferState st1).subst := checkS_initInferState st1
  have hExpCheckT := inferExpCheckT.1 l ienv e (initInferState st1) stE tE
    ⟨hrunE, hvalInit⟩
  have hwE := inferExpWfs.1 l ienv e (initInferState st1) stE tE
    ⟨hrunE, hwInit⟩
  have hcsE := inferExpCheckS.1 l ienv e (initInferState st1) stE tE 0
    ⟨hrunE, hwInit, hiokInit, hcsInit⟩
  have hPatNext := inferPatternNextUvarMono.1 l ienv p stE tP newBindings stP hrunP
  have hPatCheck := inferPatternCheckT.1 l ienv p stE tP newBindings stP hrunP
  have hwP := inferPatternWfs.1 l ienv p stE tP newBindings stP
    ⟨hwE, hrunP⟩
  have hcsP := inferPatternCheckS.1 l ienv p stE tP newBindings stP 0
    ⟨hrunP, hwE, hctor, habbrev, hcsE⟩
  have hT1 : checkT 0 (fun k => k < stP.nextUvar) tE :=
    checkTMore4.1 tE stE.nextUvar 0 hExpCheckT stP.nextUvar hPatNext
  have hT2 : checkT 0 (fun k => k < stP.nextUvar) tP := hPatCheck.2
  have hwM : tWfs sUnify :=
    tUnifyWfs stP.subst tE tP sUnify ⟨hwP, hunify⟩
  have hcsM : checkS 0 (fun k => k < stP.nextUvar) sUnify :=
    tUnifyCheckS stP.subst 0 (fun k => k < stP.nextUvar) tE tP sUnify
      ⟨hunify, hwP, hcsP, hT1, hT2⟩
  let sC : InferState := { stP with subst := sUnify }
  let tsInput : List InferT :=
    (newBindings.map Prod.snd).map (tWalkstar sUnify)
  let hdups : checkDups l
      (fun name => MlString.concat [ofString "Duplicate variable ", name,
        ofString " in the left-hand side of a definition"])
      (newBindings.map Prod.fst) stP = (.success (), stP) :=
    (checkDups_success (state := InferState) l
      (fun name => MlString.concat [ofString "Duplicate variable ", name,
        ofString " in the left-hand side of a definition"])
      (newBindings.map Prod.fst) stP () stP).2 ⟨rfl, hnewDistinct⟩
  have hCon : addConstraintModel l tE tP stP = (.success (), sC) :=
    (addConstraintSuccess l tE tP stP sC ()).2 ⟨rfl, sUnify, hunify, rfl⟩
  have hApply : applySubstList (error := Option Locs × MlString)
      (newBindings.map Prod.snd) sC = (.success tsInput, sC) := by
    refine (applySubstListSuccess (ε := Option Locs × MlString)
      (newBindings.map Prod.snd) sC tsInput sC).2 ⟨rfl, ?_⟩
    rfl
  generalize hgen :
    generaliseListMap 0 0 HolFiniteMapExact.holEmpty tsInput = result
  rcases result with ⟨numTvs, sGen, ts'⟩
  let outIenv : Env :=
    ⟨alistToNs (List.zip (newBindings.map Prod.fst)
        (ts'.map (fun t => (numTvs, t)))),
      nsEmpty, nsEmpty⟩
  let out : TypeEnv :=
    ⟨alistToNs (newBindings.map
        (fun entry => (entry.1, (tvs, convertT (tWalkstar s0 entry.2))))),
      nsEmpty, nsEmpty⟩
  have hOutEq : out = outTarget := by
    simp only [out, outTarget, tenvAddTvs]
    rw [← hconvNew]
    simp only [convertEnv, List.map_map, Function.comp_def]
  have hgenMap : generaliseListMap 0 0 HolFiniteMapExact.holEmpty
      ((newBindings.map Prod.snd).map (tWalkstar sUnify)) =
      (numTvs, sGen, ts') := by
    simpa only [tsInput] using hgen
  have hall : ∀ t ∈ newBindings.map Prod.snd,
      checkT 0 (fun k => k < stP.nextUvar) t := by
    intro t ht
    rw [List.mem_map] at ht
    rcases ht with ⟨entry, hentry, rfl⟩
    exact hPatCheck.1 entry hentry
  have hGenResult := generaliseComplete (TC_unit := 0) 0 sUnify
    (newBindings.map Prod.snd) numTvs sGen ts' stP.nextUvar (fun id => id < n)
    ⟨hgenMap, hwM, hcsM, hall⟩
  obtain ⟨ec1, lastSub, htsOut, hwLast, hsubcomp, hinfTids⟩ := hGenResult
  have hsubcomp' : subCompletion numTvs stP.nextUvar sUnify ec1 lastSub := by
    simpa using hsubcomp
  have hcheckInf : ∀ e ∈ newBindings,
      checkT numTvs (fun _ => False) (tWalkstar lastSub e.2) := by
    intro e he
    exact finalSubCheckedLocal numTvs stP.nextUvar e.2 sUnify ec1 lastSub
      hsubcomp' hwLast (hPatCheck.1 e he)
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
  have hExpSet := (inferEInfSetTids baseTids).1 l ienv e (initInferState st1)
    tE stE hrunE ⟨hprim, htids, hinitSub, hwInit⟩
  have hPatSet := (inferPInfSetTids baseTids).1 l ienv p stE tP
    newBindings stP hrunP ⟨hprim, htids, hExpSet.2, hwE⟩
  have hUnifySet := (tUnifySetTids baseTids).1 stP.subst tE tP hwP sUnify
    ⟨hPatSet.2.2, hExpSet.1, hPatSet.1, hunify⟩
  have hSubLastSet : infSetTidsSubst baseTids lastSub :=
    hinfTids ⟨hzero, hUnifySet⟩
  have hwalkOrigDom : ∀ orig ∈ newBindings.map Prod.snd,
      checkT 0 (fun x => x ∈ s0.domain) (tWalkstar sUnify orig) := by
    intro orig horig
    have hOrig : checkT 0 (fun k => k < stP.nextUvar) orig := by
      rw [List.mem_map] at horig
      rcases horig with ⟨entry, hentry, rfl⟩
      exact hPatCheck.1 entry hentry
    have hUnionS : checkS 0
        (fun v => v < stP.nextUvar ∨ v ∈ sUnify.domain) sUnify :=
      checkSMore3 sUnify (fun k => k < stP.nextUvar) 0 hcsM
        (fun v => v < stP.nextUvar ∨ v ∈ sUnify.domain)
        (fun v hv => Or.inl hv)
    have hUnionT : checkT 0
        (fun v => v < stP.nextUvar ∨ v ∈ sUnify.domain) orig :=
      checkTMore5.1 orig (fun k => k < stP.nextUvar) 0 hOrig
        (fun v => v < stP.nextUvar ∨ v ∈ sUnify.domain)
        (fun v hv => Or.inl hv)
    have hcheck := tWalkstarCheck sUnify orig 0 (fun k => k < stP.nextUvar)
      ⟨hwM, hUnionS, hUnionT⟩
    have hpred : (fun k => k < stP.nextUvar) = (fun x => x ∈ s0.domain) := by
      funext k
      rw [hdomP]
      simp
    simpa only [hpred] using hcheck
  have hwalkOrigVars : ∀ orig ∈ newBindings.map Prod.snd,
      ∀ x, tVars (tWalkstar sUnify orig) x → x ∈ s0.domain := by
    intro orig horig x hx
    have hE := hwalkOrigDom orig horig
    have hx' : x ∈ Set.ofPred (tVars (tWalkstar sUnify orig)) := by
      simpa only [Set.mem_ofPred_eq] using hx
    have hres := (checkTTVars 0 (fun v => v ∈ s0.domain)
      (tWalkstar sUnify orig) hE) hx'
    simpa only [Set.mem_ofPred_eq] using hres
  have hwS0 : tWfs s0 :=
    pureAddConstraintsWfs sUnify csP s0 ⟨hsubP.1, hwM⟩
  have hgroundS0 : ∀ uv, uv ∈ s0.domain →
      checkT tvs (fun _ => False) (tWalkstar s0 (.uvar uv)) := by
    intro uv huv
    exact hsubP.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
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
          ([] : List InferT) = tWalkstar s0 (.uvar x) := by
    intro x hx
    simp [HolFiniteMapExact.empty, HolFiniteMapExact.domain] at hx
  have hgenAlt : generaliseListMap 0 0 HolFiniteMapExact.holEmpty
      ((newBindings.map Prod.snd).map (tWalkstar sUnify)) =
      (numTvs, sGen, (newBindings.map Prod.snd).map (tWalkstar lastSub)) := by
    rw [← htsOut]
    exact hgenMap
  have hwalkVarsList : ∀ t ∈ (newBindings.map Prod.snd).map (tWalkstar sUnify),
      ∀ x, tVars t x → x ∈ s0.domain := by
    intro t ht x hx
    rw [List.mem_map] at ht
    rcases ht with ⟨orig, horig, rfl⟩
    exact hwalkOrigVars orig horig x hx
  have hwalkCheckList : ∀ t ∈ (newBindings.map Prod.snd).map (tWalkstar sUnify),
      checkT 0 (fun x => x ∈ s0.domain) t := by
    intro t ht
    rw [List.mem_map] at ht
    rcases ht with ⟨orig, horig, rfl⟩
    exact hwalkOrigDom orig horig
  obtain ⟨subst', hsubstLen, hsubstCheck, hsubstMap⟩ :=
    (generaliseSubstExist s0 tvs ⟨hwS0, hgroundS0⟩).2
      ((newBindings.map Prod.snd).map (tWalkstar sUnify))
      [] 0 HolFiniteMapExact.empty numTvs sGen
      ((newBindings.map Prod.snd).map (tWalkstar lastSub))
      ⟨by simp, hFrangeEmpty, hEmptyCheck, hwalkVarsList, hwalkCheckList,
        hEmptyMap, hgenAlt⟩
  have hgenEmpty := generaliseSubstEmpty 0
    ((newBindings.map Prod.snd).map (tWalkstar sUnify)) numTvs sGen ts' hgenMap
  have htsInfer : ts' =
      ((newBindings.map Prod.snd).map (tWalkstar sUnify)).map (inferSubst sGen) :=
    hgenEmpty.2.2.2
  have hmapWalk : (newBindings.map Prod.snd).map (tWalkstar lastSub) =
      ((newBindings.map Prod.snd).map (tWalkstar sUnify)).map (inferSubst sGen) := by
    rw [← htsOut]
    exact htsInfer
  have hrangeGen : ∀ k v, sGen.lookup k = some v → v < subst'.length := by
    intro k v hk
    have hmem : k ∈ sGen.domain := by
      change sGen.lookup k ≠ none
      simp [hk]
    obtain ⟨tv, hlook, hlt⟩ := hgenEmpty.2.1 k hmem
    rw [hk] at hlook
    simp only [Option.some.injEq] at hlook
    subst tv
    have hlt' : v < numTvs := by simpa using hlt
    simpa [hsubstLen] using hlt'
  have hmapWalk' : (newBindings.map Prod.snd).map (tWalkstar lastSub) =
      (newBindings.map Prod.snd).map
        (fun orig => inferSubst sGen (tWalkstar sUnify orig)) := by
    rw [hmapWalk]
    simp only [List.map_map, Function.comp_def]
  have htsGenPoint : ∀ orig ∈ newBindings.map Prod.snd,
      tWalkstar lastSub orig = inferSubst sGen (tWalkstar sUnify orig) :=
    map_eq_imp_forall_mem hmapWalk'
  have hdbEqOf : ∀ orig ∈ newBindings.map Prod.snd,
      inferDeBruijnSubst subst' (inferSubst sGen (tWalkstar sUnify orig)) =
        tWalkstar s0 orig := by
    intro orig horig
    have hvarEq : ∀ x, tVars (tWalkstar sUnify orig) x →
        holEl ((sGen.lookup x).getD 0) subst' = tWalkstar s0 (.uvar x) := by
      intro x hx
      have hxDom : x ∈ sGen.domain := by
        rw [hgenEmpty.1]
        exact ⟨tWalkstar sUnify orig, List.mem_map.mpr ⟨orig, horig, rfl⟩, hx⟩
      have hrel := hsubstMap x hxDom
      cases hlk : sGen.lookup x with
      | none =>
        have hnot : x ∉ sGen.domain := by
          simp [HolFiniteMapExact.domain, hlk]
        exact absurd hxDom hnot
      | some v =>
        simpa [hlk, Flapjack.holFapply, List.nil_append] using hrel
    have hvarMem : ∀ x, tVars (tWalkstar sUnify orig) x → x ∈ sGen.domain := by
      intro x hx
      rw [hgenEmpty.1]
      exact ⟨tWalkstar sUnify orig, List.mem_map.mpr ⟨orig, horig, rfl⟩, hx⟩
    have hdb := (inferDeBruijnSubstInferSubstWalkstar sGen subst' ()
      (fun x => x ∈ s0.domain) s0 ⟨hrangeGen, hwS0⟩).1
      (tWalkstar sUnify orig)
      ⟨hvarEq, hwalkOrigDom orig horig, hvarMem⟩
    have hsubmapS0 : sUnify.submap s0 :=
      (pureAddConstraintsSuccess sUnify csP s0 ⟨hwM, hsubP.1⟩).1
    have hback : tWalkstar s0 (tWalkstar sUnify orig) = tWalkstar s0 orig :=
      (tWalkstarSubmap sUnify s0 orig ⟨hsubmapS0, hwS0⟩).symm
    rw [hback] at hdb
    exact hdb
  have hcheckFinalMem : ∀ orig ∈ newBindings.map Prod.snd,
      checkT numTvs (fun _ => False) (tWalkstar lastSub orig) := by
    intro orig horig
    rw [List.mem_map] at horig
    rcases horig with ⟨entry, hentry, rfl⟩
    exact hcheckInf entry hentry
  have hcheckOrig0 : ∀ e ∈ newBindings,
      checkT tvs (fun _ => False) (tWalkstar s0 e.2) := hcheckNew0
  have hinstComplete : ∀ e ∈ newBindings,
      tschemeInst (tvs, convertT (tWalkstar s0 e.2))
        (numTvs, convertT (tWalkstar lastSub e.2)) := by
    intro entry hentry
    rcases entry with ⟨ename, orig⟩
    have horig : orig ∈ newBindings.map Prod.snd :=
      List.mem_map.mpr ⟨(ename, orig), hentry, rfl⟩
    have htsPoint := htsGenPoint orig horig
    have hcheckInfOrig : checkT numTvs (fun _ => False)
        (inferSubst sGen (tWalkstar sUnify orig)) := by
      rw [← htsPoint]
      exact hcheckInf (ename, orig) hentry
    have hdeBruijn := (deBruijnSubstConvert numTvs subst').1
      (inferSubst sGen (tWalkstar sUnify orig)) hcheckInfOrig
    have hdbEq := hdbEqOf orig horig
    have hwalkEq := hdeBruijn.trans (congrArg convertT hdbEq)
    rw [htsPoint]
    simp only [tschemeInst]
    refine ⟨subst'.map convertT, ?_, ?_, ?_, ?_⟩
    · simp [hsubstLen]
    · exact checkTToCheckFreevars numTvs (fun _ => False)
        (inferSubst sGen (tWalkstar sUnify orig)) hcheckInfOrig
    · rw [List.all_eq_true]
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact checkTToCheckFreevars tvs (fun _ => False) y (hsubstCheck y hy)
    · exact hwalkEq
  have hinstSound : ∀ e ∈ newBindings,
      tschemeInst (numTvs, convertT (tWalkstar lastSub e.2))
        (tvs, convertT (tWalkstar s0 e.2)) := by
    have hwalkUnify : tWalkstar sUnify tE = tWalkstar sUnify tP :=
      tUnifyApply stP.subst sUnify tE tP ⟨hwP, hunify⟩
    have hwalkEqLast : tWalkstar lastSub tE = tWalkstar lastSub tP :=
      subCompletionApply numTvs stP.nextUvar sUnify ec1 lastSub tE tP
        ⟨hwM, hwalkUnify, hsubcomp'⟩
    obtain ⟨csPat, hcsPat⟩ :=
      inferPatternConstraints.1 l ienv p stE tP newBindings stP hrunP
    have hpureRest : pureAddConstraints stP.subst ((tE, tP) :: ec1) lastSub := by
      simp only [pureAddConstraints]
      exact ⟨sUnify, hunify, hsubcomp'.1⟩
    have hpureCombined : pureAddConstraints stE.subst
        (csPat ++ ((tE, tP) :: ec1)) lastSub :=
      (pureAddConstraintsAppend stE.subst csPat lastSub ((tE, tP) :: ec1)).2
        ⟨stP.subst, hcsPat, hpureRest⟩
    have hsubE : subCompletion numTvs stE.nextUvar stE.subst
        (csPat ++ ((tE, tP) :: ec1)) lastSub := by
      refine ⟨hpureCombined, ?_, hsubcomp'.2.2⟩
      intro k hk
      exact hsubcomp'.2.1 k (by omega)
    have hrelSoundExt : envRelSoundModel HolFiniteMapExact.holEmpty ienv env
        (bindTvar numTvs .empty) :=
      envRelSoundExtendTvs HolFiniteMapExact.holEmpty ienv env () numTvs
        ⟨tWfsEmpty, hrelSound⟩
    have hrelSoundLast : envRelSoundModel lastSub ienv env
        (bindTvar numTvs .empty) :=
      envRelESoundEmptyTo lastSub ienv env (bindTvar numTvs .empty)
        ⟨hwLast, hiok, hrelSoundExt⟩
    have hnumBindTenv : Flapjack.TypeSystemHOL.numTvs
        (bindTvar numTvs TenvValExp.empty) = numTvs := by
      simpa [Flapjack.TypeSystemHOL.numTvs] using
        (bindTvar_rewrites.2.1 numTvs TenvValExp.empty)
    have hExpType : TypeE env (bindTvar numTvs .empty) e
        (convertT (tWalkstar lastSub tE)) := by
      refine inferESound.1 l ienv e (initInferState st1) stE env
        (bindTvar numTvs .empty) tE (csPat ++ ((tE, tP) :: ec1)) lastSub ?_
      refine ⟨hrunE, hiokInit, hrelSoundLast, hwInit, ?_⟩
      rw [hnumBindTenv]
      exact hsubE
    have hsubPextra : subCompletion numTvs stP.nextUvar stP.subst
        ((tE, tP) :: ec1) lastSub := by
      refine ⟨hpureRest, hsubcomp'.2.1, hsubcomp'.2.2⟩
    have hpatType : TypeP numTvs env p (convertT (tWalkstar lastSub tP))
        (convertEnv lastSub newBindings) :=
      inferPSound.1 l ienv p stE tP env newBindings stP numTvs
        ((tE, tP) :: ec1) lastSub
        ⟨hrunP, hwE, hctorTenv, hinfC, hinfT, habbrevTenv, hsubPextra⟩
    have hTypeP : TypeP numTvs env p
        (convertT (tWalkstar lastSub tE)) (convertEnv lastSub newBindings) := by
      rw [hwalkEqLast]
      exact hpatType
    have hBound : ∀ entry ∈ convertEnv lastSub newBindings,
        setTidsSubset baseTids entry.2 := by
      intro entry hentry
      rcases entry with ⟨entryName, entryTy⟩
      simp only [convertEnv, List.mem_map] at hentry
      rcases hentry with ⟨pair, hpairMem, hpairEq⟩
      rcases pair with ⟨pairName, orig⟩
      simp only [Prod.mk.injEq] at hpairEq
      rcases hpairEq with ⟨rfl, rfl⟩
      have hbindSet := hPatSet.2.1 (pairName, orig) hpairMem
      have hwalkSet : infSetTidsSubset baseTids (tWalkstar lastSub orig) :=
        tWalkstarSetTids lastSub orig (tWalkstar lastSub orig) baseTids
          ⟨hwLast, hSubLastSet, hbindSet, rfl⟩
      intro id hid
      have hidUn : infSetTids (tWalkstar lastSub orig) id := by
        have htmp := hid
        rw [← infSetTidsUnconvert (convertT (tWalkstar lastSub orig))] at htmp
        have hunconv := checkTEmptyUnconvertConvertId
          (tWalkstar lastSub orig) numTvs
          (hcheckInf (pairName, orig) hpairMem)
        rw [hunconv] at htmp
        exact htmp
      exact hwalkSet id hidUn
    have hprincipal := principal numTvs (convertEnv lastSub newBindings)
      (convertT (tWalkstar lastSub tE)) ⟨hTypeP, hExpType, hBound⟩
    rw [mapSndTenvAddTvsConvertEnv numTvs lastSub newBindings,
      ← hconvNew, mapSndTenvAddTvsConvertEnv tvs s0 newBindings] at hprincipal
    intro entry hentry
    exact every2MapMember hprincipal entry hentry
  have hframe : inferDeclModel ienv (.dlet loc p e) st1 =
      (.success ((⟨alistToNs (newBindings.map
          (fun entry => (entry.1, (numTvs, tWalkstar lastSub entry.2)))),
        nsEmpty, nsEmpty⟩ : Env)), sC) := by
    simp only [inferDeclModel]
    dsimp only [l, sC]
    rw [bindSuccess]
    refine ⟨(), initInferState st1, hInit, ?_⟩
    rw [bindSuccess]
    refine ⟨0, initInferState st1, hNext, ?_⟩
    rw [bindSuccess]
    refine ⟨tE, stE, hrunE, ?_⟩
    rw [bindSuccess]
    refine ⟨(tP, newBindings), stP, hrunP, ?_⟩
    rw [ignoreBindSuccess]
    refine ⟨(), stP, hdups, ?_⟩
    rw [bindSuccess]
    refine ⟨(), sC, hCon, ?_⟩
    rw [bindSuccess]
    refine ⟨tsInput, sC, hApply, ?_⟩
    simp only [hgen]
    have hdec : decide (numTvs = 0 ∨ isValue e = true) = true := by
      simp [value]
    rw [hdec]
    have hzip : List.zip (newBindings.map Prod.fst)
        (ts'.map (fun t => (numTvs, t))) =
        newBindings.map
          (fun entry => (entry.1, (numTvs, tWalkstar lastSub entry.2))) := by
      rw [htsOut]
      exact zipWalkOutput newBindings lastSub numTvs
    rw [hzip]
    rfl
  have hOutIenvEq : (⟨alistToNs (newBindings.map
      (fun entry => (entry.1, (numTvs, tWalkstar lastSub entry.2)))),
      nsEmpty, nsEmpty⟩ : Env) = outIenv := by
    have hzip : List.zip (newBindings.map Prod.fst)
        (ts'.map (fun t => (numTvs, t))) =
        newBindings.map
          (fun entry => (entry.1, (numTvs, tWalkstar lastSub entry.2))) := by
      rw [htsOut]
      exact zipWalkOutput newBindings lastSub numTvs
    unfold outIenv
    rw [hzip]
  have hrunDlet : inferDeclModel ienv (.dlet loc p e) st1 =
      (.success outIenv, sC) := by
    rw [hframe, hOutIenvEq]
  have hcommon := envRelOutputSoundComplete newBindings hnewDistinct
    lastSub s0 numTvs tvs hcheckInf hcheckNew0 hinstSound hinstComplete
  dsimp only at hcommon
  rcases hcommon with ⟨hSoundOut, hCompleteOut, hPathOut⟩
  have hiokOut : ienvOk (fun _ => False) outIenv := by
    have htmp : ienvOk (fun _ => False)
        (⟨alistToNs (newBindings.map
          (fun entry => (entry.1, (numTvs, tWalkstar lastSub entry.2)))),
          nsEmpty, nsEmpty⟩ : Env) :=
      inferDeclCheck.1 (.dlet loc p e) ienv st1 sC _ ⟨hframe, hiok⟩
    rwa [hOutIenvEq] at htmp
  have hcanon : TypeDCanon n env (.dlet loc p e) 0 outTarget :=
    TypeDCanon.value n tvs env p e t bindings loc value distinct pattern
      expression principal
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
  have hstNext : sC.nextId = st1.nextId + 0 := by
    have hExpNextId := inferExpNextIdConst.1 l ienv e
      (initInferState st1) stE tE hrunE
    have hPatNextId := inferPatternNextIdConst.1 l ienv p stE tP
      newBindings stP hrunP
    dsimp only [sC]
    rw [← hPatNextId, ← hExpNextId]
    simp only [initInferState, Nat.add_zero]
  refine ⟨outIenv, sC, ?_, hstNext, hrunDlet⟩
  change envRelModel outTarget outIenv
  rw [← hOutEq]
  exact hrelOut

end Flapjack.Compiler.Inference.InferComplete
