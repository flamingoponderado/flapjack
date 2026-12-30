module

public import Flapjack.Compiler.Inference.TypeEDeterm.PairComplete
public import Flapjack.Compiler.Inference.InferESound.Expression
public import Flapjack.Compiler.Inference.InferESound
public import Flapjack.Compiler.Inference.InferEComplete.PureConstraints
public import Flapjack.Compiler.Inference.InferEComplete.UnifyIgnore
public import Flapjack.Compiler.Inference.InferProps.CheckVars
public import Flapjack.Compiler.Inference.InferProps.CheckMonotone
public import Flapjack.Compiler.Inference.InferProps.UnifyCheck
public import Flapjack.Compiler.Inference.InferProps.VwalkCheck
public import Flapjack.Compiler.Inference.InferProps.CheckS
public import Flapjack.Compiler.Inference.InferProps.CheckT
public import Flapjack.Compiler.Inference.InferProps.Structural
public import Flapjack.Compiler.Inference.InferProps.InitState
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.Unify.Compat
public import Flapjack.Compiler.Inference.Unify.Walkstar.NoVars
public import Flapjack.Compiler.Inference.Unify.Walkstar.Idempotent
public import Flapjack.Compiler.Inference.Unify.Extension
public import Flapjack.Compiler.Inference.Unify.ListUnification
public import Flapjack.Compiler.Inference.Infer.Completion
public import Flapjack.Misc.FiniteMapRange
public import Flapjack.FiniteMap.AlistExact.Union
public import Flapjack.FiniteMap.DomExact

@[expose] public section

/-! Determinism of expression inference against pattern inference:
`type_pe_determ_infer_e` from `type_eDetermScript.sml`. -/
namespace Flapjack.Compiler.Inference.TypeEDeterm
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
  Flapjack.TypeSysProps
  Flapjack.Translator.Monadic.MonadBase

private theorem tUnifyUvarConst (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (k tag : Nat) (hlook : s.lookup k = none) :
    tUnifyModel s (.uvar k) (.app [] tag) = some (s.updateEq (k, .app [] tag)) := by
  have hwalk1 : tWalk s (.uvar k) = .uvar k := by
    rw [tWalkEqn.1, tVwalkEq s hw k, hlook]
  have hwalk2 : tWalk s (.app [] tag) = .app [] tag := by
    rw [tWalkEqn.2.1]
  rw [tUnifyEqn (.uvar k) (.app [] tag) s hw, hwalk1, hwalk2]
  change tExtSCheck s k (.app [] tag) = some (s.updateEq (k, .app [] tag))
  rw [tExtSCheckEqn]
  have hnot : ¬ tOc s (.app [] tag) k := ocUnit s k tag hw
  simp [hnot]

private theorem holALookup_constMap {α β : Type} [DecidableEq α]
    (keys : List α) (v : β) (k : α)
    (hnodup : keys.Nodup) :
    holALookup (keys.map (fun x => (x, v))) k =
      if k ∈ keys then some v else none := by
  classical
  by_cases hmem : k ∈ keys
  · rw [ite_eq_left hmem]
    apply holALookup_of_distinct_member
    constructor
    · have hfst : (keys.map (fun x => (x, v))).map Prod.fst = keys := by
        simp [List.map_map, Function.comp_def]
      rw [hfst]
      exact hnodup
    · exact List.mem_map.mpr ⟨k, hmem, rfl⟩
  · rw [ite_eq_right hmem]
    cases hlook : holALookup (keys.map (fun x => (x, v))) k with
    | none => rfl
    | some w =>
      have member := holALookup_member _ k w hlook
      rcases List.mem_map.mp member with ⟨x, hx, hpair⟩
      have hxeq : x = k := by
        have := congrArg Prod.fst hpair
        simpa using this
      exact False.elim (hmem (hxeq ▸ hx))

private theorem lookup_updateListEq_constMap {α β : Type} [DecidableEq α]
    (m : HolFiniteMapExact α β) (keys : List α) (hnodup : keys.Nodup)
    (v : β) (k : α) :
    (m.updateListEq (keys.map (fun x => (x, v)))).lookup k =
      if k ∈ keys then some v else m.lookup k := by
  classical
  by_cases hmem : k ∈ keys
  · rw [ite_eq_left hmem]
    have hmemRev : holALookup (keys.map (fun x => (x, v))).reverse k = some v := by
      have hrev : (keys.map (fun x => (x, v))).reverse =
          keys.reverse.map (fun x => (x, v)) := by
        rw [List.map_reverse]
      rw [hrev]
      have h := holALookup_constMap keys.reverse v k
        (List.nodup_reverse.mpr hnodup)
      rw [ite_eq_left (by simpa using hmem)] at h
      exact h
    rw [HolFiniteMapExact.lookup_updateListEq_some]
    exact Or.inl hmemRev
  · rw [ite_eq_right hmem]
    have hnoneOrig : holALookup (keys.map (fun x => (x, v))) k = none := by
      have h := holALookup_constMap keys v k hnodup
      rwa [ite_eq_right hmem] at h
    cases hlook : m.lookup k with
    | none =>
      exact (HolFiniteMapExact.lookup_updateListEq_none k m _).2 ⟨hlook, hnoneOrig⟩
    | some w =>
      exact (HolFiniteMapExact.lookup_updateListEq_some k m _ w).2
        (Or.inr ⟨hnoneOrig, hlook⟩)

private theorem tWalkstar_updateListEq_uvar_of_mem
    (s : HolFiniteMapExact Nat InferT) (keys : List Nat) (tag : Nat)
    (hnodup : keys.Nodup)
    (hw' : tWfs (s.updateListEq (keys.map (fun x => (x, InferT.app [] tag)))))
    (k : Nat) (hk : k ∈ keys) :
    tWalkstar (s.updateListEq (keys.map (fun x => (x, InferT.app [] tag)))) (.uvar k) =
      .app [] tag := by
  have hlook := lookup_updateListEq_constMap s keys hnodup (InferT.app [] tag) k
  rw [ite_eq_left hk] at hlook
  rw [walkstarEqn _ hw' (.uvar k), tWalkEqn.1, tVwalkEq _ hw' k, hlook]
  simp

private theorem pureAddConstraintsConstEntries
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (keys : List Nat) (tag : Nat) (hnodup : keys.Nodup)
    (hlook : ∀ k ∈ keys, s.lookup k = none) :
    pureAddConstraints s
      (keys.map (fun k => (.uvar k, InferT.app [] tag)))
      (s.updateListEq (keys.map (fun k => (k, InferT.app [] tag)))) := by
  induction keys generalizing s with
  | nil =>
    simp [pureAddConstraints, HolFiniteMapExact.updateListEq_nil]
  | cons k rest ih =>
    simp only [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hknotmem, hnodupRest⟩
    simp only [List.mem_cons, forall_eq_or_imp] at hlook
    rcases hlook with ⟨hkLook, hrestLook⟩
    have huni := tUnifyUvarConst s hw k tag hkLook
    have hw' := tUnifyWfs s (.uvar k) (.app [] tag)
      (s.updateEq (k, .app [] tag)) ⟨hw, huni⟩
    have hrestLook' : ∀ q ∈ rest,
        (s.updateEq (k, .app [] tag)).lookup q = none := by
      intro q hq
      have hqne : q ≠ k := by
        intro heq
        subst q
        exact hknotmem hq
      rw [HolFiniteMapExact.lookup_updateEq]
      change (if q = k then some (InferT.app [] tag) else s.lookup q) = none
      rw [ite_eq_right hqne, hrestLook q hq]
    have hrec := ih (s.updateEq (k, .app [] tag)) hw' hnodupRest hrestLook'
    simp only [List.map_cons]
    rw [updateListEq_cons]
    simp only [pureAddConstraints]
    exact ⟨s.updateEq (k, .app [] tag), huni, hrec⟩

private theorem subCompletionConstEntries
    (s : HolFiniteMapExact Nat InferT) (nextUvar tag : Nat) (hw : tWfs s)
    (keys : List Nat) (hnodup : keys.Nodup)
    (hkeysMem : ∀ k, k ∈ keys ↔ k < nextUvar ∧ s.lookup k = none)
    (hcheckS_s : checkS 0 (fun k => k < nextUvar) s) :
    subCompletion 0 nextUvar s
      (keys.map (fun k => (.uvar k, InferT.app [] tag)))
      (s.updateListEq (keys.map (fun k => (k, InferT.app [] tag)))) ∧
    tWfs (s.updateListEq (keys.map (fun k => (k, InferT.app [] tag)))) ∧
    (∀ k, k < nextUvar →
      (s.updateListEq (keys.map (fun k => (k, InferT.app [] tag)))).lookup k ≠ none) ∧
    (∀ k ∈ keys, (s.updateListEq (keys.map (fun k => (k, InferT.app [] tag)))).lookup k =
      some (InferT.app [] tag)) ∧
    (∀ k, k ∉ keys →
      (s.updateListEq (keys.map (fun k => (k, InferT.app [] tag)))).lookup k =
        s.lookup k) := by
  classical
  let s' := s.updateListEq (keys.map (fun k => (k, InferT.app [] tag)))
  have hlook := lookup_updateListEq_constMap s keys hnodup (InferT.app [] tag)
  have hpure := pureAddConstraintsConstEntries s hw keys tag hnodup
    (fun k hk => ((hkeysMem k).mp hk).2)
  have hw' : tWfs s' :=
    pureAddConstraintsWfs s (keys.map (fun k => (.uvar k, InferT.app [] tag))) s'
      ⟨hpure, hw⟩
  have hcov : ∀ k, k < nextUvar → s'.lookup k ≠ none := by
    intro k hk
    have hlookK := hlook k
    rw [show s'.lookup k = if k ∈ keys then some (InferT.app [] tag) else s.lookup k
      from hlookK]
    by_cases hmem : k ∈ keys
    · rw [ite_eq_left hmem]
      simp
    · rw [ite_eq_right hmem]
      intro hnone
      exact hmem ((hkeysMem k).mpr ⟨hk, hnone⟩)
  have hkeyLook : ∀ k ∈ keys, s'.lookup k = some (InferT.app [] tag) := by
    intro k hk
    have hlookK := hlook k
    rw [show s'.lookup k = if k ∈ keys then some (InferT.app [] tag) else s.lookup k
      from hlookK, ite_eq_left hk]
  have hnonKeyLook : ∀ k, k ∉ keys → s'.lookup k = s.lookup k := by
    intro k hk
    have hlookK := hlook k
    rw [show s'.lookup k = if k ∈ keys then some (InferT.app [] tag) else s.lookup k
      from hlookK, ite_eq_right hk]
  have hcheckS_final : checkS 0 (fun k => k < nextUvar) s' := by
    refine pureAddConstraintsCheckS s 0 nextUvar
      (keys.map (fun k => (.uvar k, InferT.app [] tag))) s'
      ⟨hpure, hw, ?_, hcheckS_s⟩
    intro p hp
    rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
    have hklt : k < nextUvar := ((hkeysMem k).mp hk).1
    constructor
    · simp [checkT_uvar, hklt]
    · simp [checkT_app]
  have hcheckS_dom : checkS 0 (fun v => (fun _ : Nat => False) v ∨ v ∈ s'.domain) s' := by
    refine checkSMore3 s' (fun k => k < nextUvar) 0 hcheckS_final _ ?_
    intro v hv
    exact Or.inr (hcov v hv)
  have hcheck : ∀ uv, s'.lookup uv ≠ none →
      checkT 0 (fun _ => False) (tWalkstar s' (.uvar uv)) := by
    intro uv hlookuv
    have hcheckTuv : checkT 0 (fun v => (fun _ : Nat => False) v ∨ v ∈ s'.domain)
        (.uvar uv) := by
      simp only [checkT_uvar]
      exact Or.inr hlookuv
    exact tWalkstarCheck s' (.uvar uv) 0 (fun _ => False)
      ⟨hw', hcheckS_dom, hcheckTuv⟩
  exact ⟨⟨hpure, hcov, hcheck⟩, hw', hcov, hkeyLook, hnonKeyLook⟩

private theorem convertEnv_entry_eq_of_eq {α : Type}
    (s1 s2 : HolFiniteMapExact Nat InferT) (env : List (α × InferT))
    (h : convertEnv s1 env = convertEnv s2 env) {entry : α × InferT}
    (hentry : entry ∈ env) :
    convertT (tWalkstar s1 entry.2) = convertT (tWalkstar s2 entry.2) := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hentry
  have hi1 : i < (convertEnv s1 env).length := by simpa [convertEnv] using hi
  have hi2 : i < (convertEnv s2 env).length := by
    have := hi1
    rw [h] at this
    exact this
  have hopt := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hopt
  have hgetEq : (convertEnv s1 env)[i] = (convertEnv s2 env)[i] := by
    simpa using hopt
  have hsecond := congrArg Prod.snd hgetEq
  simp only [convertEnv, List.getElem_map] at hsecond
  rw [hget] at hsecond
  exact hsecond

/-- Same-module relation witness for the `InferState.subst` field. -/
private theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
      (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- Original `type_pe_determ_infer_e`: if pattern/expression inference runs from
the initial state unify to `s`, and the pattern/expression pair is
deterministically typed, then every pattern binding is closed after walking
under `s`. The inference models and walkstar are equal to HOL's definitions for
well-formed substitutions only. This theorem has no `t_wfs` premise, as in HOL;
the runs start from `init_infer_state`, so the substitutions involved are well
formed as a consequence. Length note: HOL is 200 lines from the Theorem
line through QED (241-440). Lean is 513 lines including private helpers and
witnesses (about 2.6x), disclosed over 2x. -/
@[hol "cakeml/compiler/inference/proofs/type_eDetermScript.sml"
  "type_pe_determ_infer_e"
  (fmap_as_finite_support_relation := [InferState.subst, s])]
theorem typePEDetermInferE (loc : LocErrInfo) (ienv : Env) (p : Pat)
    (e : AstHOL.Exp) (st st' : InferState) (t t' : InferT)
    (new_bindings : List (MlString × InferT)) (s : HolFiniteMapExact Nat InferT)
    (tenv : TypeEnv) (ss : InferState)
    (h : (new_bindings.map Prod.fst).Nodup ∧
      envRelSoundModel HolFiniteMapExact.holEmpty ienv tenv .empty ∧
      ienvOk (fun _ => False) ienv ∧
      inferExpModel loc ienv e (initInferState ss) = (.success t, st) ∧
      inferPatternModel loc ienv p st = (.success (t', new_bindings), st') ∧
      tUnifyModel st'.subst t t' = some s ∧
      typePeDeterm tenv .empty p e) :
    ∀ entry ∈ new_bindings,
      checkT 0 (fun _ => False) (tWalkstar s entry.2) := by
  rcases h with ⟨hdistinct, hrel, hiok, hrunE, hrunP, hunify, hdet⟩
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
  have hdet' := hdet
  unfold typePeDeterm at hdet'
  have hbindEq : convertEnv s1 new_bindings = convertEnv s2 new_bindings :=
    hdet' (convertT (tWalkstar s1 t)) (convertEnv s1 new_bindings)
      (convertT (tWalkstar s2 t)) (convertEnv s2 new_bindings)
      ⟨hP1', hE1, hP2', hE2⟩
  intro entry hentry
  by_contra hnotClosed
  have hcheckEntry : checkT 0 (fun k => k < st'.nextUvar) entry.2 :=
    (inferPatternCheckT.1 loc ienv p st t' new_bindings st' hrunP).1 entry hentry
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

end Flapjack.Compiler.Inference.TypeEDeterm
