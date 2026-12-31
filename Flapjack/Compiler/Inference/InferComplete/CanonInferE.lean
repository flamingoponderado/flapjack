module

public import Flapjack.Compiler.Inference.TypeEDeterm.Determinism
public import Flapjack.Compiler.Inference.InferProps.InfTidsInferE
public import Flapjack.Compiler.Inference.InferProps.InfTidsInferP
public import Flapjack.Compiler.Inference.InferProps.InfTidsBounds
public import Flapjack.Compiler.Inference.TypeDCanon

@[expose] public section

/-! Canonical determinism applied to expression and pattern inference. -/

namespace Flapjack.Compiler.Inference.InferComplete
open Flapjack Flapjack.AstHOL Flapjack.Misc.Location
  Flapjack.Basis.Pure.MlString Flapjack.TypeSystemHOL Flapjack.NamespaceHOL
  Flapjack.TypeSoundInvariants
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Unify
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Structural
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.InferEComplete
  Flapjack.Compiler.Inference.InferESound
  Flapjack.Compiler.Inference.EnvRel
  Flapjack.Compiler.Inference.TypeEDeterm
  Flapjack.TypeSysProps
  Flapjack.Translator.Monadic.MonadBase

/-- Same-module relation witness for the `InferState.subst` field. -/
private theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
      (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- Converted binding environments of the canonical-completion substitutions
carry only type identifiers below the canonical bound. -/
private theorem convertEnvSetTids {α : Type}
    (s1 : HolFiniteMapExact Nat InferT) (bindings : List (α × InferT))
    (tids : Nat → Prop) (nextUvar : Nat)
    (hw : tWfs s1) (hsub : infSetTidsSubst tids s1)
    (hbind : ∀ entry ∈ bindings, infSetTidsSubset tids entry.2)
    (hcheckS1 : checkS 0 (fun k => k < nextUvar) s1)
    (hcov1 : ∀ k, k < nextUvar → s1.lookup k ≠ none)
    (hcheckT : ∀ entry ∈ bindings, checkT 0 (fun k => k < nextUvar) entry.2) :
    ∀ entry ∈ convertEnv s1 bindings,
      setTidsSubset tids entry.2 := by
  intro entry hentry
  simp only [convertEnv, List.mem_map] at hentry
  rcases hentry with ⟨orig, horig, rfl⟩
  have hclosed : checkT 0 (fun _ => False) (tWalkstar s1 orig.2) := by
    refine tWalkstarCheck s1 orig.2 0 (fun _ => False) ⟨hw, ?_, ?_⟩
    · refine checkSMore3 s1 (fun k => k < nextUvar) 0 hcheckS1
        (fun v => False ∨ v ∈ s1.domain) ?_
      intro v hv
      exact Or.inr (hcov1 v hv)
    · refine checkTMore5.1 orig.2 (fun k => k < nextUvar) 0
        (hcheckT orig horig) (fun v => False ∨ v ∈ s1.domain) ?_
      intro v hv
      exact Or.inr (hcov1 v hv)
  have hwalkSub := tWalkstarSetTids s1 orig.2 (tWalkstar s1 orig.2) tids
    ⟨hw, hsub, hbind orig horig, rfl⟩
  have hunconv := checkTEmptyUnconvertConvertId (tWalkstar s1 orig.2) 0 hclosed
  intro id hid
  rw [← infSetTidsUnconvert (convertT (tWalkstar s1 orig.2))] at hid
  rw [hunconv] at hid
  exact hwalkSub id hid

/-- Original `type_pe_determ_canon_infer_e`: if pattern/expression inference
runs from the initial state unify to `s`, the expression environment is sound
and bounded by the canonical start identifier, and the pattern/expression pair
is canonically deterministic, then every pattern binding is closed after
walking under `s`. The inference models and walkstar are equal to HOL's
definitions for well-formed substitutions only, and this theorem carries no
`t_wfs` premise, as in HOL, and runs start from `init_infer_state`.
Length note: HOL is 256 lines from the Theorem line through QED (309-564). The
Lean theorem is 371 lines and this module totals 459 lines including helpers
and the witness (about 1.8x). -/
@[hol "cakeml/compiler/inference/proofs/inferCompleteScript.sml"
  "type_pe_determ_canon_infer_e"
  (fmap_as_finite_support_relation := [InferState.subst, s])]
theorem typePeDetermCanonInferE (loc : LocErrInfo) (ienv : Env) (p : Pat)
    (e : AstHOL.Exp) (st st' : InferState) (t t' : InferT)
    (new_bindings : List (MlString × InferT)) (s : HolFiniteMapExact Nat InferT)
    (tenv : TypeEnv) (ss : InferState)
    (h : (new_bindings.map Prod.fst).Nodup ∧
      envRelSoundModel HolFiniteMapExact.holEmpty ienv tenv .empty ∧
      ienvOk (fun _ => False) ienv ∧
      Infer.startTypeId ≤ ss.nextId ∧
      infSetTidsIenv (fun id => id < ss.nextId) ienv ∧
      inferExpModel loc ienv e (initInferState ss) = (.success t, st) ∧
      inferPatternModel loc ienv p st = (.success (t', new_bindings), st') ∧
      tUnifyModel st'.subst t t' = some s ∧
      TypeDCanon.typePeDetermCanon ss.nextId tenv .empty p e) :
    ∀ entry ∈ new_bindings,
      checkT 0 (fun _ => False) (tWalkstar s entry.2) := by
  rcases h with ⟨hdistinct, hrel, hiok, hstart, htids, hrunE, hrunP, hunify, hcanon⟩
  classical
  have hiok' := hiok
  unfold ienvOk at hiok'
  rcases hiok' with ⟨hvalOk, hctorOk, habbrevOk⟩
  have hrel' := hrel
  unfold envRelSoundModel at hrel'
  rcases hrel' with ⟨hinfT, hinfC, _hrelAll⟩
  have hctor : tenvCtorOk tenv.c := by
    rw [← hinfC]
    exact hctorOk
  have habbrev : tenvAbbrevOk tenv.t := by
    rw [← hinfT]
    exact habbrevOk
  have hiokInit : ienvOk (fun k => k < (initInferState ss).nextUvar) ienv := by
    unfold ienvOk
    refine ⟨?_, hctorOk, habbrevOk⟩
    unfold ienvValOk at hvalOk ⊢
    intro id entry found
    exact checkTMore5.1 entry.2 (fun _ => False) entry.1 (hvalOk id entry found)
      (fun k => k < (initInferState ss).nextUvar) (fun _ hv => hv.elim)
  have hvalInit : ienvValOk (fun k => k < (initInferState ss).nextUvar) ienv.infV := by
    rcases hiokInit with ⟨hval, _, _⟩
    exact hval
  have hwInit : tWfs (initInferState ss).subst := tWfs_initInferState ss
  have hcheckS_init : checkS 0 (fun k => k < (initInferState ss).nextUvar)
      (initInferState ss).subst := by
    intro uv hlook
    simp [initInferState, HolFiniteMapExact.holEmpty, HolFiniteMapExact.empty]
      at hlook
  have hwSt : tWfs st.subst :=
    inferExpWfs.1 loc ienv e (initInferState ss) st t ⟨hrunE, hwInit⟩
  have hwSt' : tWfs st'.subst :=
    inferPatternWfs.1 loc ienv p st t' new_bindings st' ⟨hwSt, hrunP⟩
  have hwS : tWfs s := tUnifyWfs st'.subst t t' s ⟨hwSt', hunify⟩
  have hwalkS : tWalkstar s t = tWalkstar s t' :=
    (tUnifyModelSound st'.subst t t' s ⟨hwSt', hunify⟩).2.2
  have hcheckS_st : checkS 0 (fun k => k < st.nextUvar) st.subst :=
    inferExpCheckS.1 loc ienv e (initInferState ss) st t 0
      ⟨hrunE, hwInit, hiokInit, hcheckS_init⟩
  have hcheckS_st' : checkS 0 (fun k => k < st'.nextUvar) st'.subst :=
    inferPatternCheckS.1 loc ienv p st t' new_bindings st' 0
      ⟨hrunP, hwSt, hctorOk, habbrevOk, hcheckS_st⟩
  have hleUvar : st.nextUvar ≤ st'.nextUvar :=
    inferPatternNextUvarMono.1 loc ienv p st t' new_bindings st' hrunP
  have hcheckT_t_base : checkT 0 (fun k => k < st.nextUvar) t :=
    inferExpCheckT.1 loc ienv e (initInferState ss) st t ⟨hrunE, hvalInit⟩
  have hcheckT_t : checkT 0 (fun k => k < st'.nextUvar) t :=
    checkTMore4.1 t st.nextUvar 0 hcheckT_t_base st'.nextUvar hleUvar
  have hcheckT_t' : checkT 0 (fun k => k < st'.nextUvar) t' :=
    (inferPatternCheckT.1 loc ienv p st t' new_bindings st' hrunP).2
  have hcheckS_s : checkS 0 (fun k => k < st'.nextUvar) s :=
    tUnifyCheckS st'.subst 0 (fun k => k < st'.nextUvar) t t' s
      ⟨hunify, hwSt', hcheckS_st', hcheckT_t, hcheckT_t'⟩
  let keys : List Nat := ((Finset.range st'.nextUvar).filter
    (fun k => s.lookup k = none)).toList
  have hkeysMem : ∀ k, k ∈ keys ↔ k < st'.nextUvar ∧ s.lookup k = none := by
    intro k
    simp only [keys, Finset.mem_toList, Finset.mem_filter, Finset.mem_range]
  have hkeysNodup : keys.Nodup := Finset.nodup_toList _
  let s1 : HolFiniteMapExact Nat InferT :=
    s.updateListEq (keys.map (fun k => (k, InferT.app [] TboolNum)))
  let s2 : HolFiniteMapExact Nat InferT :=
    s.updateListEq (keys.map (fun k => (k, InferT.app [] TintNum)))
  have hdata1 : subCompletion 0 st'.nextUvar s
      (keys.map (fun k => (.uvar k, InferT.app [] TboolNum))) s1 ∧
      tWfs s1 ∧
      (∀ k, k < st'.nextUvar → s1.lookup k ≠ none) ∧
      (∀ k ∈ keys, s1.lookup k = some (InferT.app [] TboolNum)) ∧
      (∀ k, k ∉ keys → s1.lookup k = s.lookup k) := by
    simpa only [s1] using subCompletionConstEntries s st'.nextUvar TboolNum hwS
      keys hkeysNodup hkeysMem hcheckS_s
  have hdata2 : subCompletion 0 st'.nextUvar s
      (keys.map (fun k => (.uvar k, InferT.app [] TintNum))) s2 ∧
      tWfs s2 ∧
      (∀ k, k < st'.nextUvar → s2.lookup k ≠ none) ∧
      (∀ k ∈ keys, s2.lookup k = some (InferT.app [] TintNum)) ∧
      (∀ k, k ∉ keys → s2.lookup k = s.lookup k) := by
    simpa only [s2] using subCompletionConstEntries s st'.nextUvar TintNum hwS
      keys hkeysNodup hkeysMem hcheckS_s
  rcases hdata1 with ⟨hsub1, hwS1, hcov1, hkeyLook1, hnonKeyLook1⟩
  rcases hdata2 with ⟨hsub2, hwS2, hcov2, hkeyLook2, hnonKeyLook2⟩
  let inst1 : List (InferT × InferT) :=
    keys.map (fun k => (.uvar k, InferT.app [] TboolNum))
  let inst2 : List (InferT × InferT) :=
    keys.map (fun k => (.uvar k, InferT.app [] TintNum))
  let extra1 : List (InferT × InferT) := (t, t') :: inst1
  let extra2 : List (InferT × InferT) := (t, t') :: inst2
  have hpure1 : pureAddConstraints s inst1 s1 := by
    have hp := hsub1
    unfold subCompletion at hp
    exact hp.1
  have hpure2 : pureAddConstraints s inst2 s2 := by
    have hp := hsub2
    unfold subCompletion at hp
    exact hp.1
  have hsub1parts := hsub1
  unfold subCompletion at hsub1parts
  rcases hsub1parts with ⟨_, _, hground1⟩
  have hsub2parts := hsub2
  unfold subCompletion at hsub2parts
  rcases hsub2parts with ⟨_, _, hground2⟩
  have hcompatS1 : tCompat s s1 :=
    (pureAddConstraintsSuccess s inst1 s1 ⟨hwS, hpure1⟩).2.2.1
  have hcompatS2 : tCompat s s2 :=
    (pureAddConstraintsSuccess s inst2 s2 ⟨hwS, hpure2⟩).2.2.1
  obtain ⟨patternConstraints, hpurePattern⟩ :=
    inferPatternConstraints.1 loc ienv p st t' new_bindings st' hrunP
  have hsubStP1 : subCompletion 0 st'.nextUvar st'.subst extra1 s1 := by
    simpa only [extra1, inst1] using
      subCompletionUnify2 t t' st'.subst inst1 s 0 s1 st'.nextUvar ⟨hunify, hsub1⟩
  have hsubStP2 : subCompletion 0 st'.nextUvar st'.subst extra2 s2 := by
    simpa only [extra2, inst2] using
      subCompletionUnify2 t t' st'.subst inst2 s 0 s2 st'.nextUvar ⟨hunify, hsub2⟩
  have hcomb1 : subCompletion 0 st'.nextUvar st.subst
      (patternConstraints ++ extra1) s1 := by
    simpa only [extra1] using
      subCompletionAddConstraints st.subst patternConstraints st'.subst 0
        st'.nextUvar s1 extra1 ⟨hpurePattern, hsubStP1⟩
  have hcomb2 : subCompletion 0 st'.nextUvar st.subst
      (patternConstraints ++ extra2) s2 := by
    simpa only [extra2] using
      subCompletionAddConstraints st.subst patternConstraints st'.subst 0
        st'.nextUvar s2 extra2 ⟨hpurePattern, hsubStP2⟩
  have hboundEq : st'.nextUvar = st.nextUvar + (st'.nextUvar - st.nextUvar) := by omega
  have hsubExpr1 : subCompletion 0 st.nextUvar st.subst
      (patternConstraints ++ extra1) s1 := by
    have h := hcomb1
    rw [hboundEq] at h
    exact subCompletionMoreVars 0 st.nextUvar (st'.nextUvar - st.nextUvar)
      st.subst (patternConstraints ++ extra1) s1 h
  have hsubExpr2 : subCompletion 0 st.nextUvar st.subst
      (patternConstraints ++ extra2) s2 := by
    have h := hcomb2
    rw [hboundEq] at h
    exact subCompletionMoreVars 0 st.nextUvar (st'.nextUvar - st.nextUvar)
      st.subst (patternConstraints ++ extra2) s2 h
  have hrelSound1 : envRelSoundModel s1 ienv tenv .empty :=
    envRelSoundWeaken .empty tenv s1 ienv ⟨hrel, hwS1⟩
  have hrelSound2 : envRelSoundModel s2 ienv tenv .empty :=
    envRelSoundWeaken .empty tenv s2 ienv ⟨hrel, hwS2⟩
  have hE1 : TypeE tenv .empty e (convertT (tWalkstar s1 t)) :=
    inferESound.1 loc ienv e (initInferState ss) st tenv .empty t
      (patternConstraints ++ extra1) s1
      ⟨hrunE, hiokInit, hrelSound1, hwInit, by simpa [numTvs] using hsubExpr1⟩
  have hE2 : TypeE tenv .empty e (convertT (tWalkstar s2 t)) :=
    inferESound.1 loc ienv e (initInferState ss) st tenv .empty t
      (patternConstraints ++ extra2) s2
      ⟨hrunE, hiokInit, hrelSound2, hwInit, by simpa [numTvs] using hsubExpr2⟩
  have hP1 : TypeP 0 tenv p (convertT (tWalkstar s1 t')) (convertEnv s1 new_bindings) :=
    inferPSound.1 loc ienv p st t' tenv new_bindings st' 0 extra1 s1
      ⟨hrunP, hwSt, hctor, hinfC, hinfT, habbrev, hsubStP1⟩
  have hP2 : TypeP 0 tenv p (convertT (tWalkstar s2 t')) (convertEnv s2 new_bindings) :=
    inferPSound.1 loc ienv p st t' tenv new_bindings st' 0 extra2 s2
      ⟨hrunP, hwSt, hctor, hinfC, hinfT, habbrev, hsubStP2⟩
  have hwalkType1 : tWalkstar s1 t = tWalkstar s1 t' := by
    calc
      tWalkstar s1 t = tWalkstar s1 (tWalkstar s t) := (hcompatS1.2.2 t).symm
      _ = tWalkstar s1 (tWalkstar s t') := congrArg (tWalkstar s1) hwalkS
      _ = tWalkstar s1 t' := hcompatS1.2.2 t'
  have hwalkType2 : tWalkstar s2 t = tWalkstar s2 t' := by
    calc
      tWalkstar s2 t = tWalkstar s2 (tWalkstar s t) := (hcompatS2.2.2 t).symm
      _ = tWalkstar s2 (tWalkstar s t') := congrArg (tWalkstar s2) hwalkS
      _ = tWalkstar s2 t' := hcompatS2.2.2 t'
  have hconvType1 : convertT (tWalkstar s1 t) = convertT (tWalkstar s1 t') :=
    congrArg convertT hwalkType1
  have hconvType2 : convertT (tWalkstar s2 t) = convertT (tWalkstar s2 t') :=
    congrArg convertT hwalkType2
  have hP1' : TypeP 0 tenv p (convertT (tWalkstar s1 t)) (convertEnv s1 new_bindings) := by
    have hp := hP1
    rw [← hconvType1] at hp
    exact hp
  have hP2' : TypeP 0 tenv p (convertT (tWalkstar s2 t)) (convertEnv s2 new_bindings) := by
    have hp := hP2
    rw [← hconvType2] at hp
    exact hp
  let tids : Nat → Prop := fun id => id < ss.nextId
  have hprim : primTids true tids := startTypeIdPrimTidsCount ss.nextId hstart
  have hsubInitTids : infSetTidsSubst tids (initInferState ss).subst := by
    rw [initInferState_subst]
    exact infSetTidsSubstEmpty _
  have hExpTids := (inferEInfSetTids tids).1 loc ienv e (initInferState ss) t st
    hrunE ⟨hprim, htids, hsubInitTids, hwInit⟩
  rcases hExpTids with ⟨htSub, hsubStTids⟩
  have hPatTids := yieldsInferPatternModelSetTids tids loc ienv p st
    (t', new_bindings) st' hrunP ⟨hprim, htids⟩ ⟨hsubStTids, hwSt⟩
  rcases hPatTids with ⟨⟨ht'Sub, hbindingsSub⟩, hinvPTids⟩
  rcases hinvPTids with ⟨hsubSt'Tids, _hwSt'Tids⟩
  have hsubSTids : infSetTidsSubst tids s :=
    (tUnifySetTids tids).1 st'.subst t t' hwSt' s
      ⟨hsubSt'Tids, htSub, ht'Sub, hunify⟩
  have hinst1First : ∀ t ∈ inst1.map Prod.fst, infSetTidsSubset tids t := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    rcases List.mem_map.mp (by simpa [inst1] using hq) with ⟨k, _hk, rfl⟩
    exact infSetTidsSubsetUvar tids k
  have hinst1Second : ∀ t ∈ inst1.map Prod.snd, infSetTidsSubset tids t := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    rcases List.mem_map.mp (by simpa [inst1] using hq) with ⟨k, _hk, rfl⟩
    rw [infSetTidsSubsetApp]
    exact ⟨primTidsOfMem hprim (by decide), by simp⟩
  have hinst2First : ∀ t ∈ inst2.map Prod.fst, infSetTidsSubset tids t := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    rcases List.mem_map.mp (by simpa [inst2] using hq) with ⟨k, _hk, rfl⟩
    exact infSetTidsSubsetUvar tids k
  have hinst2Second : ∀ t ∈ inst2.map Prod.snd, infSetTidsSubset tids t := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    rcases List.mem_map.mp (by simpa [inst2] using hq) with ⟨k, _hk, rfl⟩
    rw [infSetTidsSubsetApp]
    exact ⟨primTidsOfMem hprim (by decide), by simp⟩
  have hsubS1Tids : infSetTidsSubst tids s1 :=
    pureAddConstraintsSetTids s inst1 s1 tids
      ⟨hwS, hinst1First, hinst1Second, hsubSTids, hpure1⟩
  have hsubS2Tids : infSetTidsSubst tids s2 :=
    pureAddConstraintsSetTids s inst2 s2 tids
      ⟨hwS, hinst2First, hinst2Second, hsubSTids, hpure2⟩
  have hpairs1 : ∀ q ∈ inst1,
      checkT 0 (fun k => k < st'.nextUvar) q.1 ∧
      checkT 0 (fun k => k < st'.nextUvar) q.2 := by
    intro q hq
    rcases List.mem_map.mp (by simpa [inst1] using hq) with ⟨k, hk, rfl⟩
    constructor
    · exact (checkT_uvar 0 k (fun k => k < st'.nextUvar)).mpr ((hkeysMem k).mp hk).1
    · simp [checkT_app]
  have hpairs2 : ∀ q ∈ inst2,
      checkT 0 (fun k => k < st'.nextUvar) q.1 ∧
      checkT 0 (fun k => k < st'.nextUvar) q.2 := by
    intro q hq
    rcases List.mem_map.mp (by simpa [inst2] using hq) with ⟨k, hk, rfl⟩
    constructor
    · exact (checkT_uvar 0 k (fun k => k < st'.nextUvar)).mpr ((hkeysMem k).mp hk).1
    · simp [checkT_app]
  have hcheckS_s1 : checkS 0 (fun k => k < st'.nextUvar) s1 :=
    pureAddConstraintsCheckS s 0 st'.nextUvar inst1 s1
      ⟨hpure1, hwS, hpairs1, hcheckS_s⟩
  have hcheckS_s2 : checkS 0 (fun k => k < st'.nextUvar) s2 :=
    pureAddConstraintsCheckS s 0 st'.nextUvar inst2 s2
      ⟨hpure2, hwS, hpairs2, hcheckS_s⟩
  have hcheckT_bindings : ∀ entry ∈ new_bindings,
      checkT 0 (fun k => k < st'.nextUvar) entry.2 :=
    fun entry hentry =>
      (inferPatternCheckT.1 loc ienv p st t' new_bindings st' hrunP).1 entry hentry
  have hbindEnv1 : ∀ entry ∈ convertEnv s1 new_bindings,
      setTidsSubset tids entry.2 :=
    convertEnvSetTids s1 new_bindings tids st'.nextUvar hwS1 hsubS1Tids
      hbindingsSub hcheckS_s1 hcov1 hcheckT_bindings
  have hbindEnv2 : ∀ entry ∈ convertEnv s2 new_bindings,
      setTidsSubset tids entry.2 :=
    convertEnvSetTids s2 new_bindings tids st'.nextUvar hwS2 hsubS2Tids
      hbindingsSub hcheckS_s2 hcov2 hcheckT_bindings
  have hdet' := hcanon
  unfold TypeDCanon.typePeDetermCanon at hdet'
  have hbindEq : convertEnv s1 new_bindings = convertEnv s2 new_bindings :=
    hdet' (convertT (tWalkstar s1 t)) (convertEnv s1 new_bindings)
      (convertT (tWalkstar s2 t)) (convertEnv s2 new_bindings)
      ⟨hP1', hE1, hbindEnv1, hP2', hE2, hbindEnv2⟩
  intro entry hentry
  by_contra hnotClosed
  have hcheckEntry : checkT 0 (fun k => k < st'.nextUvar) entry.2 :=
    hcheckT_bindings entry hentry
  have hcheckWalkS_entry : checkT 0 (fun k => k < st'.nextUvar)
      (tWalkstar s entry.2) := by
    refine tWalkstarCheck s entry.2 0 (fun k => k < st'.nextUvar) ⟨hwS, ?_, ?_⟩
    · refine checkSMore3 s (fun k => k < st'.nextUvar) 0 hcheckS_s
        (fun v => v < st'.nextUvar ∨ v ∈ s.domain) ?_
      intro v hv
      exact Or.inl hv
    · refine checkTMore5.1 entry.2 (fun k => k < st'.nextUvar) 0 hcheckEntry
        (fun v => v < st'.nextUvar ∨ v ∈ s.domain) ?_
      intro v hv
      exact Or.inl hv
  obtain ⟨n', hn'lt, hn'tvars⟩ :=
    (tVarsCheckT (fun k => k < st'.nextUvar)).1 (tWalkstar s entry.2)
      ⟨hnotClosed, hcheckWalkS_entry⟩
  have hn'notdom : n' ∉ s.domain :=
    tWalkstarVarsNotin s hwS entry.2 n' hn'tvars
  have hlookNone : s.lookup n' = none := by
    cases hlook : s.lookup n' with
    | none => rfl
    | some v =>
      refine False.elim (hn'notdom ?_)
      change s.lookup n' ≠ none
      rw [hlook]
      simp
  have hmemKeys : n' ∈ keys := (hkeysMem n').mpr ⟨hn'lt, hlookNone⟩
  have hwalk1_uvar : tWalkstar s1 (.uvar n') = .app [] TboolNum := by
    simpa only [s1] using
      tWalkstar_updateListEq_uvar_of_mem s keys TboolNum hkeysNodup hwS1 n' hmemKeys
  have hwalk2_uvar : tWalkstar s2 (.uvar n') = .app [] TintNum := by
    simpa only [s2] using
      tWalkstar_updateListEq_uvar_of_mem s keys TintNum hkeysNodup hwS2 n' hmemKeys
  have hneTag : (InferT.app [] TboolNum : InferT) ≠ InferT.app [] TintNum := by
    intro heq
    injection heq with _ htag
    exact (by decide : TboolNum ≠ TintNum) htag
  have hdiffUvar : tWalkstar s1 (.uvar n') ≠ tWalkstar s2 (.uvar n') := by
    rw [hwalk1_uvar, hwalk2_uvar]
    exact hneTag
  have hdiffAll := tWalkstarDiff s1 s2 n' ⟨hwS1, hwS2, hdiffUvar⟩
  have hdiffWalkEntry : tWalkstar s1 (tWalkstar s entry.2) ≠
      tWalkstar s2 (tWalkstar s entry.2) :=
    hdiffAll.1 (tWalkstar s entry.2) hn'tvars
  have hdiffEntry : tWalkstar s1 entry.2 ≠ tWalkstar s2 entry.2 := by
    intro heq
    exact hdiffWalkEntry
      ((hcompatS1.2.2 entry.2).trans
        (heq.trans (hcompatS2.2.2 entry.2).symm))
  have hground1' : ∀ uv, uv ∈ s1.domain →
      checkT 0 (fun _ => False) (tWalkstar s1 (.uvar uv)) := by
    intro uv huv
    exact hground1 uv huv
  have hground2' : ∀ uv, uv ∈ s2.domain →
      checkT 0 (fun _ => False) (tWalkstar s2 (.uvar uv)) := by
    intro uv huv
    exact hground2 uv huv
  have hless1 : checkT 0 (fun v => v < st'.nextUvar ∧ v ∉ s1.domain)
      (tWalkstar s1 entry.2) :=
    (checkTLess s1 0 (fun k => k < st'.nextUvar)).1 entry.2
      ⟨hwS1, hground1', hcheckEntry⟩
  have hless2 : checkT 0 (fun v => v < st'.nextUvar ∧ v ∉ s2.domain)
      (tWalkstar s2 entry.2) :=
    (checkTLess s2 0 (fun k => k < st'.nextUvar)).1 entry.2
      ⟨hwS2, hground2', hcheckEntry⟩
  have hpred1 : (fun v : Nat => v < st'.nextUvar ∧ v ∉ s1.domain) =
      (fun _ => False) := by
    funext v
    apply propext
    constructor
    · intro hv
      exact hv.2 (hcov1 v hv.1)
    · intro hv
      exact hv.elim
  have hpred2 : (fun v : Nat => v < st'.nextUvar ∧ v ∉ s2.domain) =
      (fun _ => False) := by
    funext v
    apply propext
    constructor
    · intro hv
      exact hv.2 (hcov2 v hv.1)
    · intro hv
      exact hv.elim
  have hclosed1 : checkT 0 (fun _ => False) (tWalkstar s1 entry.2) := by
    rwa [hpred1] at hless1
  have hclosed2 : checkT 0 (fun _ => False) (tWalkstar s2 entry.2) := by
    rwa [hpred2] at hless2
  have hconvEntry : convertT (tWalkstar s1 entry.2) =
      convertT (tWalkstar s2 entry.2) :=
    convertEnv_entry_eq_of_eq s1 s2 new_bindings hbindEq hentry
  have hunc := congrArg unconvertT hconvEntry
  rw [checkTEmptyUnconvertConvertId (tWalkstar s1 entry.2) 0 hclosed1,
    checkTEmptyUnconvertConvertId (tWalkstar s2 entry.2) 0 hclosed2] at hunc
  exact hdiffEntry hunc

end Flapjack.Compiler.Inference.InferComplete
