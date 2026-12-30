module

public import Flapjack.Compiler.Inference.TypeEDeterm
public import Flapjack.Compiler.Inference.InferEComplete.ExpressionComplete
public import Flapjack.Compiler.Inference.InferEComplete.CompletionHelpers
public import Flapjack.Compiler.Inference.InferEComplete.UnifyIgnore
public import Flapjack.Compiler.Inference.InferEComplete.Extend
public import Flapjack.Compiler.Inference.InferEComplete.SimpTenvInvC
public import Flapjack.Compiler.Inference.InferEComplete
public import Flapjack.Compiler.Inference.InferProps.InitState
public import Flapjack.Compiler.Inference.InferProps.CheckMonotone
public import Flapjack.Compiler.Inference.InferProps.VwalkCheck
public import Flapjack.Compiler.Inference.InferProps.CheckT
public import Flapjack.Compiler.Inference.Unify.CompatComplete
public import Flapjack.Compiler.Inference.Unify.Walkstar.Idempotent
public import Flapjack.TypeSysProps.TenvValExp
public import Flapjack.FiniteMap.EmptyExact

@[expose] public section

/-! Completeness of pattern and expression inference together:
`infer_pe_complete` from `type_eDetermScript.sml`. -/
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
  Flapjack.Compiler.Inference.EnvRel
  Flapjack.TypeSysProps
  Flapjack.Translator.Monadic.MonadBase

private theorem holALookup_unique {α β : Type} (entries : List (α × β)) (key : α)
    (hnd : (entries.map Prod.fst).Nodup) {v w : β}
    (hv : holALookup entries key = some v) (hw : holALookup entries key = some w) :
    v = w := by
  classical
  induction entries with
  | nil => simp [holALookup] at hv
  | cons entry rest ih =>
    obtain ⟨entryKey, entryValue⟩ := entry
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases same : key = entryKey
    · have hv' : entryValue = v := by simpa [holALookup, same] using hv
      have hw' : entryValue = w := by simpa [holALookup, same] using hw
      exact hv'.symm.trans hw'
    · have hv' : holALookup rest key = some v := by
        simpa [holALookup, same] using hv
      have hw' : holALookup rest key = some w := by
        simpa [holALookup, same] using hw
      exact ih hnd.2 hv' hw'

private theorem holALookup_getElem_of_nodup {α β : Type} (entries : List (α × β))
    (hnd : (entries.map Prod.fst).Nodup) (i : Nat) (hi : i < entries.length) :
    holALookup entries entries[i].1 = some entries[i].2 := by
  apply holALookup_of_distinct_member
  refine ⟨hnd, ?_⟩
  have hmem := List.getElem_mem hi
  rw [← Prod.eta entries[i]] at hmem
  exact hmem

private theorem every_checkT_of_simp {α : Type} (s : HolFiniteMapExact Nat InferT)
    (tvs : Nat) (new_bindings : List (α × InferT))
    (tenv1 : List (α × SemanticT))
    (hnames : new_bindings.map Prod.fst = tenv1.map Prod.fst)
    (hnd : (new_bindings.map Prod.fst).Nodup)
    (hsimp : simpTenvInvC s tvs new_bindings tenv1) :
    ∀ entry ∈ new_bindings,
      checkT tvs (fun _ => False) (tWalkstar s entry.2) := by
  classical
  have hndTen : (tenv1.map Prod.fst).Nodup := by
    rwa [← hnames]
  unfold simpTenvInvC at hsimp
  rcases hsimp with ⟨hforward, _hback⟩
  intro entry hmem
  rcases entry with ⟨name, ty⟩
  have hnameMem : name ∈ tenv1.map Prod.fst := by
    have hmemKeys : name ∈ new_bindings.map Prod.fst :=
      List.mem_map.mpr ⟨(name, ty), hmem, rfl⟩
    rwa [hnames] at hmemKeys
  rcases List.mem_map.mp hnameMem with ⟨decl, hdeclMem, hdeclName⟩
  rcases decl with ⟨declName, declType⟩
  simp only at hdeclName
  rw [hdeclName] at hdeclMem
  have hlookTen : holALookup tenv1 name = some declType :=
    holALookup_of_distinct_member tenv1 name declType ⟨hndTen, hdeclMem⟩
  have hlookNew : holALookup new_bindings name = some ty :=
    holALookup_of_distinct_member new_bindings name ty ⟨hnd, hmem⟩
  obtain ⟨hfree, t', hlookRet, hconv⟩ := hforward name declType hlookTen
  have htEq : t' = ty :=
    holALookup_unique new_bindings name hnd hlookRet hlookNew
  rw [htEq] at hconv
  have hchecked := checkFreevarsToCheckT tvs declType () hfree
  rw [hconv] at hchecked
  exact hchecked

private theorem convertEnv_eq_of_simp {α : Type} (s : HolFiniteMapExact Nat InferT)
    (tvs : Nat) (new_bindings : List (α × InferT))
    (tenv1 : List (α × SemanticT))
    (hnames : new_bindings.map Prod.fst = tenv1.map Prod.fst)
    (hnd : (new_bindings.map Prod.fst).Nodup)
    (hsimp : simpTenvInvC s tvs new_bindings tenv1) :
    convertEnv s new_bindings = tenv1 := by
  classical
  unfold simpTenvInvC at hsimp
  rcases hsimp with ⟨hforward, _hback⟩
  have hndTen : (tenv1.map Prod.fst).Nodup := by
    rwa [← hnames]
  have hlen : new_bindings.length = tenv1.length := by
    have := congrArg List.length hnames
    simpa using this
  apply List.ext_getElem
  · simpa [convertEnv] using hlen
  · intro i hi hi'
    have hiNew : i < new_bindings.length := by simpa [convertEnv] using hi
    have hiTen : i < tenv1.length := by
      rw [← hlen]
      exact hiNew
    simp only [convertEnv, List.getElem_map]
    have hname : new_bindings[i].1 = tenv1[i].1 := by
      have hmapEq := congrArg (fun l => l[i]?) hnames
      simp only [List.getElem?_map, List.getElem?_eq_getElem hiNew,
        List.getElem?_eq_getElem hiTen] at hmapEq
      simpa only [Option.map_some, Option.some.injEq] using hmapEq
    have hlookNew := holALookup_getElem_of_nodup new_bindings hnd i hiNew
    have hlookNew' : holALookup new_bindings tenv1[i].1 = some new_bindings[i].2 := by
      simpa [hname] using hlookNew
    have hlookTen := holALookup_getElem_of_nodup tenv1 hndTen i hiTen
    obtain ⟨hfree, t', hlookRet, hconv⟩ :=
      hforward tenv1[i].1 tenv1[i].2 hlookTen
    have htEq : t' = new_bindings[i].2 :=
      holALookup_unique new_bindings tenv1[i].1 hnd hlookRet hlookNew'
    rw [htEq] at hconv
    have hconvBack : convertT (tWalkstar s new_bindings[i].2) = tenv1[i].2 := by
      have h := congrArg convertT hconv
      rw [checkFreevarsEmptyConvertUnconvertId tenv1[i].2 tvs hfree] at h
      exact h.symm
    have hdeclEta : tenv1[i] = (tenv1[i].1, tenv1[i].2) :=
      (Prod.eta tenv1[i]).symm
    rw [hdeclEta, Prod.mk.injEq]
    exact ⟨hname, hconvBack⟩

/-- Same-module relation witness for the `InferState.subst` field. -/
private theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
      (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- Same-module existential witness for the unification map `s`. -/
private theorem holFmapAsFiniteSupportExistentialWitness_inferPEComplete_s
    (s : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup = s.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- Same-module existential witness for the final completion map `s0`
(HOL `s'`). -/
private theorem holFmapAsFiniteSupportExistentialWitness_inferPEComplete_s0
    (s0 : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup = s0.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 := by
  cases s0
  exact ⟨rfl, rfl, rfl⟩

/-- Original `infer_pe_complete`: completing expression inference followed by
pattern inference yields a final completion that unifies their types, checks the
pattern bindings and converts to the declarative environment. The underlying
completion and walkstar models are equal to HOL's definitions for well-formed
substitutions only. This theorem has no `t_wfs` premise, as in HOL; the runs
start from `init_infer_state`, so the substitutions involved are well formed as
a consequence, and `tWfs s` is a conclusion. HOL's final completion map `s'` is
named `s0` in Lean to avoid a prime-suffixed existential witness name. Length note: HOL is 118 lines
from the Theorem line through QED (29-146). Lean is 379 lines including private
lookup, environment helpers and witnesses (about 3.2x), disclosed over 2x. -/
@[hol "cakeml/compiler/inference/proofs/type_eDetermScript.sml" "infer_pe_complete"
  (fmap_as_finite_support_relation := [InferState.subst])
  (fmap_as_finite_support_existentials := [s, s0])]
theorem inferPEComplete (ienv : Env) (tenv : TypeEnv) (tvs : Nat) (p : Pat)
    (t1 : SemanticT) (tenv1 : List (MlString × SemanticT)) (e : AstHOL.Exp)
    (loc : LocErrInfo) (ss : InferState)
    (h : ienvOk (fun _ => False) ienv ∧
      envRelCompleteModel HolFiniteMapExact.holEmpty ienv tenv
        (bindTvar tvs .empty) ∧
      (patBindings p).Nodup ∧
      TypeP tvs tenv p t1 tenv1 ∧
      TypeE tenv (bindTvar tvs .empty) e t1) :
    ∃ (t t' : InferT) (new_bindings : List (MlString × InferT))
      (st st' : InferState),
      ∃ (s : HolFiniteMapExact Nat InferT),
      ∃ (constrs : List (InferT × InferT)),
      ∃ (s0 : HolFiniteMapExact Nat InferT),
      inferExpModel loc ienv e (initInferState ss) = (.success t, st) ∧
      inferPatternModel loc ienv p st = (.success (t', new_bindings), st') ∧
      tUnifyModel st'.subst t t' = some s ∧
      subCompletion tvs st'.nextUvar s constrs s0 ∧
      s0.domain = {k : Nat | k < st'.nextUvar} ∧
      t1 = convertT (tWalkstar s0 t') ∧
      t1 = convertT (tWalkstar s0 t) ∧
      tWfs s ∧
      (∀ entry ∈ new_bindings,
        checkT tvs (fun _ => False) (tWalkstar s0 entry.2)) ∧
      convertEnv s0 new_bindings = tenv1 := by
  rcases h with ⟨hiok, hrel, hdistinct, htypep, htypee⟩
  have hiok' := hiok
  unfold ienvOk at hiok'
  rcases hiok' with ⟨hvalOk, hctorOk, habbrevOk⟩
  have hrel' := hrel
  unfold envRelCompleteModel at hrel'
  rcases hrel' with ⟨hinfT, hinfC, _hrelAll⟩
  have hnum : numTvs (bindTvar tvs (TenvValExp.empty)) = tvs := by
    simpa [numTvs] using (bindTvar_rewrites.2.1 tvs TenvValExp.empty)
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
  have hpreE : ienvOk (fun k => k < (initInferState ss).nextUvar) ienv ∧
      tWfs (initInferState ss).subst ∧
      (initInferState ss).subst.domain ⊆
        {k : Nat | k < (initInferState ss).nextUvar} ∧
      subCompletion (numTvs (bindTvar tvs (TenvValExp.empty)))
        (initInferState ss).nextUvar (initInferState ss).subst []
        (HolFiniteMapExact.holEmpty : HolFiniteMapExact Nat InferT) ∧
      (HolFiniteMapExact.holEmpty : HolFiniteMapExact Nat InferT).domain =
        {k : Nat | k < (initInferState ss).nextUvar} ∧
      envRelCompleteModel (HolFiniteMapExact.holEmpty : HolFiniteMapExact Nat InferT)
        ienv tenv (bindTvar tvs (TenvValExp.empty)) := by
    refine ⟨hiokInit, ?_, ?_, ?_, ?_, hrel⟩
    · exact tWfs_initInferState ss
    · intro k hk
      simp [initInferState, HolFiniteMapExact.holEmpty, HolFiniteMapExact.empty,
        HolFiniteMapExact.domain] at hk
    · rw [hnum]
      unfold subCompletion
      refine ⟨?_, ?_, ?_⟩
      · simp [initInferState, pureAddConstraints]
      · intro k hk
        simp only [initInferState] at hk
        omega
      · intro uv hlook
        simp [HolFiniteMapExact.holEmpty, HolFiniteMapExact.empty] at hlook
    · ext k
      simp [initInferState, HolFiniteMapExact.holEmpty, HolFiniteMapExact.empty,
        HolFiniteMapExact.domain]
  obtain ⟨tE, stE, sE, csE, hrunE, hsubE, hdomSubE, hdomSE, hcompatE,
      htypeE⟩ :=
    inferEComplete.1 tenv (bindTvar tvs (TenvValExp.empty)) e t1 htypee loc
      HolFiniteMapExact.holEmpty ienv (initInferState ss) [] hpreE
  have hwStE : tWfs stE.subst :=
    inferExpWfs.1 loc ienv e (initInferState ss) stE tE
      ⟨hrunE, tWfs_initInferState ss⟩
  have hcheckTE : checkT 0 (fun k => k < stE.nextUvar) tE :=
    inferExpCheckT.1 loc ienv e (initInferState ss) stE tE
      ⟨hrunE, hvalInit⟩
  have hctor : tenvCtorOk tenv.c := by
    rw [← hinfC]
    exact hctorOk
  have habbrev : tenvAbbrevOk tenv.t := by
    rw [← hinfT]
    exact habbrevOk
  have hsubEtvs : subCompletion tvs stE.nextUvar stE.subst csE sE := by
    simpa [hnum] using hsubE
  have hpreP : tenvCtorOk tenv.c ∧ ienv.infC = tenv.c ∧ ienv.infT = tenv.t ∧
      tenvAbbrevOk tenv.t ∧ tWfs stE.subst ∧
      subCompletion tvs stE.nextUvar stE.subst csE sE ∧
      stE.subst.domain ⊆ {k : Nat | k < stE.nextUvar} ∧
      sE.domain = {k : Nat | k < stE.nextUvar} :=
    ⟨hctor, hinfC, hinfT, habbrev, hwStE, hsubEtvs, hdomSubE, hdomSE⟩
  obtain ⟨tP, new_bindings, stP, sP, csP, hrunP, hsubP, hdomSubP, hdomSP,
      hcompatEP, hsimpP, htypeP⟩ :=
    inferPComplete.1 tvs tenv p t1 tenv1 htypep loc sE ienv stE csE hpreP
  have hwStP : tWfs stP.subst :=
    inferPatternWfs.1 loc ienv p stE tP new_bindings stP ⟨hwStE, hrunP⟩
  have hwSE : tWfs sE :=
    subCompletionWfs tvs stE.nextUvar stE.subst csE sE ⟨hwStE, hsubEtvs⟩
  have hwSP : tWfs sP :=
    subCompletionWfs tvs stP.nextUvar stP.subst csP sP ⟨hwStP, hsubP⟩
  have hsubEparts := hsubEtvs
  unfold subCompletion at hsubEparts
  rcases hsubEparts with ⟨hpureE, _hcovE, hgroundE⟩
  have hsubPparts := hsubP
  unfold subCompletion at hsubPparts
  rcases hsubPparts with ⟨hpureP, _hcovP, hgroundP⟩
  have hgroundDomE : ∀ uv, uv ∈ sE.domain →
      checkT tvs (fun _ => False) (tWalkstar sE (.uvar uv)) := by
    intro uv huv
    exact hgroundE uv huv
  have hgroundDomP : ∀ uv, uv ∈ sP.domain →
      checkT tvs (fun _ => False) (tWalkstar sP (.uvar uv)) := by
    intro uv huv
    exact hgroundP uv huv
  have hcheckWalkE : checkT tvs (fun _ => False) (tWalkstar sE tE) := by
    refine subCompletionCompletes sE stE.nextUvar tE tvs
      ⟨hwSE, hcheckTE, hdomSE, ?_⟩
    intro uv huv
    have hmem : uv ∈ sE.domain := by
      rw [hdomSE]
      exact huv
    exact hgroundDomE uv hmem
  have hcheckTP : checkT 0 (fun k => k < stP.nextUvar) tP :=
    (inferPatternCheckT.1 loc ienv p stE tP new_bindings stP hrunP).2
  have hcheckWalkP : checkT tvs (fun _ => False) (tWalkstar sP tP) := by
    refine subCompletionCompletes sP stP.nextUvar tP tvs
      ⟨hwSP, hcheckTP, hdomSP, ?_⟩
    intro uv huv
    have hmem : uv ∈ sP.domain := by
      rw [hdomSP]
      exact huv
    exact hgroundDomP uv hmem
  have hconvTypes : convertT (tWalkstar sE tE) = convertT (tWalkstar sP tP) :=
    htypeE.symm.trans htypeP
  have hwalkInner : tWalkstar sE tE = tWalkstar sP tP :=
    convertBiRemove (tWalkstar sE tE) (tWalkstar sP tP) tvs tvs
      ⟨hconvTypes, hcheckWalkE, hcheckWalkP⟩
  have hinnerWalk := congrArg (tWalkstar sP) hwalkInner
  have hidemP := tWalkstarIdempotent sP hwSP tP
  have hwalkSP : tWalkstar sP tE = tWalkstar sP tP := by
    calc
      tWalkstar sP tE = tWalkstar sP (tWalkstar sE tE) :=
        (hcompatEP.2.2 tE).symm
      _ = tWalkstar sP (tWalkstar sP tP) := hinnerWalk
      _ = tWalkstar sP tP := hidemP
  have hcompatStPSP : tCompat stP.subst sP :=
    (pureAddConstraintsSuccess stP.subst csP sP ⟨hwStP, hpureP⟩).2.2.1
  obtain ⟨si, hunify, hcompatSiSP⟩ :=
    tCompatUnifyModelComplete stP.subst tE tP sP ⟨hcompatStPSP, hwalkSP⟩
  have hignore : pureAddConstraints sP [(tE, tP)] sP := by
    refine pureAddConstraintsIgnore sP [(tE, tP)] ⟨hwSP, ?_⟩
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact hwalkSP
  have hcombined : pureAddConstraints stP.subst (csP ++ [(tE, tP)]) sP :=
    (pureAddConstraintsAppend stP.subst csP sP [(tE, tP)]).2
      ⟨sP, hpureP, hignore⟩
  obtain ⟨si2, hswapPure, hcompatSi2SP, hcompatSPSi2⟩ :=
    pureAddConstraintsSwap stP.subst csP [(tE, tP)] sP ⟨hwStP, hcombined⟩
  obtain ⟨mid, hsingleMid, hrestMid⟩ :=
    (pureAddConstraintsAppend stP.subst [(tE, tP)] si2 csP).1 hswapPure
  have hsingleFun : ∀ mid, pureAddConstraints stP.subst [(tE, tP)] mid →
      mid = si := by
    intro mid hmid
    simp only [pureAddConstraints] at hmid
    rcases hmid with ⟨mid0, huni0, hnil⟩
    rw [hunify] at huni0
    have hmid0 : mid0 = si := (Option.some.inj huni0).symm
    exact hnil.symm.trans hmid0
  have hmidEq : mid = si := hsingleFun mid hsingleMid
  have hpureSi : pureAddConstraints si csP si2 := by
    rw [hmidEq] at hrestMid
    exact hrestMid
  have hbi := tCompatBiGround sP tvs si2
    ⟨hgroundDomP, hcompatSPSi2, hcompatSi2SP⟩
  have hgroundSi2 : ∀ uv, uv ∈ si2.domain →
      checkT tvs (fun _ => False) (tWalkstar si2 (.uvar uv)) := hbi.1
  have hdomEq : sP.domain = si2.domain := hbi.2.1
  have hwalkEq : ∀ t : InferT, tWalkstar sP t = tWalkstar si2 t := hbi.2.2.1
  have hcovSi2 : ∀ k, k < stP.nextUvar → si2.lookup k ≠ none := by
    intro k hk
    have hmemSP : k ∈ sP.domain := by
      rw [hdomSP]
      exact hk
    have hmemSi2 : k ∈ si2.domain := by
      rw [← hdomEq]
      exact hmemSP
    exact hmemSi2
  have hcheckSi2 : ∀ uv, si2.lookup uv ≠ none →
      checkT tvs (fun _ => False) (tWalkstar si2 (.uvar uv)) := by
    intro uv hlook
    exact hgroundSi2 uv hlook
  have hsubFinal : subCompletion tvs stP.nextUvar si csP si2 := by
    unfold subCompletion
    exact ⟨hpureSi, hcovSi2, hcheckSi2⟩
  have hdomFinal : si2.domain = {k : Nat | k < stP.nextUvar} := by
    rw [← hdomEq]
    exact hdomSP
  have htypeFinalP : t1 = convertT (tWalkstar si2 tP) := by
    rw [← hwalkEq tP]
    exact htypeP
  have hwalkSi2Eq : tWalkstar si2 tE = tWalkstar si2 tP := by
    rw [← hwalkEq tE, hwalkSP, hwalkEq tP]
  have htypeFinalE : t1 = convertT (tWalkstar si2 tE) := by
    rw [hwalkSi2Eq]
    exact htypeFinalP
  have hwSi : tWfs si :=
    tUnifyWfs stP.subst tE tP si ⟨hwStP, hunify⟩
  have hpatNames : new_bindings.map Prod.fst = patBindings p :=
    (inferPatternBindings.1 loc ienv p stE tP new_bindings stP hrunP).symm
  have htypeNames : tenv1.map Prod.fst = patBindings p :=
    typePPatBindings.1 tvs tenv p t1 tenv1 htypep
  have hnames : new_bindings.map Prod.fst = tenv1.map Prod.fst :=
    hpatNames.trans htypeNames.symm
  have hndNew : (new_bindings.map Prod.fst).Nodup := by
    rw [hpatNames]
    exact hdistinct
  have hsimpSi2 : simpTenvInvC si2 tvs new_bindings tenv1 :=
    simpTenvInvCMore sP tvs new_bindings tenv1 si2 ⟨hsimpP, hcompatSPSi2⟩
  have hEvery := every_checkT_of_simp si2 tvs new_bindings tenv1 hnames hndNew
    hsimpSi2
  have hConvert := convertEnv_eq_of_simp si2 tvs new_bindings tenv1 hnames hndNew
    hsimpSi2
  refine ⟨tE, tP, new_bindings, stE, stP, si, csP, si2, ?_⟩
  exact ⟨hrunE, hrunP, hunify, hsubFinal, hdomFinal, htypeFinalP,
    htypeFinalE, hwSi, hEvery, hConvert⟩

/-- Original `unconvert_11`: on closed declarative types the inverse conversion
`unconvert_t` is injective, and equality of conversions is exactly equality of
the source types. Length note: HOL is 19 lines from the Theorem line through
QED (148-166). Lean is 12 lines (about 0.6x). -/
@[hol "cakeml/compiler/inference/proofs/type_eDetermScript.sml" "unconvert_11"]
theorem unconvert11 (t1 t2 : SemanticT)
    (h : checkFreevars 0 [] t1 = true ∧ checkFreevars 0 [] t2 = true) :
    unconvertT t1 = unconvertT t2 ↔ t1 = t2 := by
  rcases h with ⟨h1, h2⟩
  constructor
  · intro heq
    have hconv := congrArg convertT heq
    rw [checkFreevarsEmptyConvertUnconvertId t1 0 h1,
      checkFreevarsEmptyConvertUnconvertId t2 0 h2] at hconv
    exact hconv
  · intro heq
    rw [heq]

/-- Same-module parameter witness for `env_rel_sound_weaken`'s completion map. -/
private theorem holFmapAsFiniteSupportParamWitness_envRelSoundWeaken_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- Original `env_rel_sound_weaken`: soundness at the empty substitution and
well-formedness of a supersubstitution imply soundness at the supersubstitution.
The relation uses `tschemeApproxModel`, whose normalizer equals HOL's only on
well-formed substitutions. This theorem carries `tWfs s`. Length note: HOL is 7
lines from the Theorem line through QED (233-239). Lean is 25 lines including
the parameter witness (about 3.6x), disclosed over 2x. -/
@[hol "cakeml/compiler/inference/proofs/type_eDetermScript.sml" "env_rel_sound_weaken"
  (fmap_as_finite_support_parameters := [s])]
theorem envRelSoundWeaken (tenvE : TenvValExp) (tenv : TypeEnv)
    (s : HolFiniteMapExact Nat InferT) (ienv : Env)
    (h : envRelSoundModel HolFiniteMapExact.holEmpty ienv tenv tenvE ∧ tWfs s) :
    envRelSoundModel s ienv tenv tenvE := by
  rcases h with ⟨hrel, hw⟩
  unfold envRelSoundModel at hrel ⊢
  rcases hrel with ⟨h1, h2, hall⟩
  refine ⟨h1, h2, ?_⟩
  intro x ts hlook
  obtain ⟨tvs', t', hcheck, hvarlook, happrox⟩ := hall x ts hlook
  have hemptySub : HolFiniteMapExact.holEmpty.submap s := by
    intro key value found
    simp [HolFiniteMapExact.holEmpty, HolFiniteMapExact.empty] at found
  refine ⟨tvs', t', hcheck, hvarlook, ?_⟩
  exact tschemeApproxWeakening (numTvs tenvE) (numTvs tenvE)
    HolFiniteMapExact.holEmpty s ts (tvs', unconvertT t')
    ⟨happrox, hw, hemptySub, Nat.le_refl _⟩

/-- Original `infer_e_type_pe_determ`: when expression and pattern inference run
from the initial state and their results unify to a substitution checking every
bound pattern type, the pattern/expression typing pair is deterministic. The
inference models and walkstar are equal to HOL's definitions for well-formed
substitutions only. This theorem has no `t_wfs` premise, as in HOL; the runs
start from `init_infer_state`, so the substitutions involved are well formed as
a consequence. Length note: HOL is 26 lines from the Theorem line through
QED (168-193). Lean is 109 lines (about 4.2x), disclosed over 2x. -/
@[hol "cakeml/compiler/inference/proofs/type_eDetermScript.sml"
  "infer_e_type_pe_determ"
  (fmap_as_finite_support_relation := [InferState.subst, s])]
theorem inferETypePEDeterm (loc : LocErrInfo) (ienv : Env) (p : Pat)
    (e : AstHOL.Exp) (st st' : InferState) (t t' : InferT)
    (tenv' : List (MlString × InferT)) (s : HolFiniteMapExact Nat InferT)
    (tenv : TypeEnv) (ss : InferState)
    (h : (tenv'.map Prod.fst).Nodup ∧
      ienvOk (fun _ => False) ienv ∧
      envRelCompleteModel HolFiniteMapExact.holEmpty ienv tenv .empty ∧
      inferExpModel loc ienv e (initInferState ss) = (.success t, st) ∧
      inferPatternModel loc ienv p st = (.success (t', tenv'), st') ∧
      tUnifyModel st'.subst t t' = some s ∧
      (∀ entry ∈ tenv', checkT 0 (fun _ => False) (tWalkstar s entry.2))) :
    typePeDeterm tenv .empty p e := by
  rcases h with ⟨hdistinct, hiok, hrel, hrunE, hrunP, hunify, hcheckEvery⟩
  have hpatNames : patBindings p = tenv'.map Prod.fst :=
    inferPatternBindings.1 loc ienv p st t' tenv' st' hrunP
  have hdistinctPat : (patBindings p).Nodup := by
    rw [hpatNames]
    exact hdistinct
  have hrel0 : envRelCompleteModel HolFiniteMapExact.holEmpty ienv tenv
      (bindTvar 0 .empty) := by
    simpa [bindTvar] using hrel
  have hwSt : tWfs st.subst :=
    inferExpWfs.1 loc ienv e (initInferState ss) st t
      ⟨hrunE, tWfs_initInferState ss⟩
  have hwSt' : tWfs st'.subst :=
    inferPatternWfs.1 loc ienv p st t' tenv' st' ⟨hwSt, hrunP⟩
  have hwS : tWfs s := tUnifyWfs st'.subst t t' s ⟨hwSt', hunify⟩
  unfold typePeDeterm
  intro t1 bindings1 t2 bindings2 hty
  rcases hty with ⟨hp1, he1, hp2, he2⟩
  have he1' : TypeE tenv (bindTvar 0 .empty) e t1 := by
    simpa [bindTvar] using he1
  have he2' : TypeE tenv (bindTvar 0 .empty) e t2 := by
    simpa [bindTvar] using he2
  obtain ⟨ta, tpA, nb1, sta, stpA, sa, csa, sa', hrunEA, hrunPA, huniA,
      hsubA, _, _, _, _, _, _, hconvA⟩ :=
    inferPEComplete ienv tenv 0 p t1 bindings1 e loc ss
      ⟨hiok, hrel0, hdistinctPat, hp1, he1'⟩
  obtain ⟨tb, tpB, nb2, stb, stpB, sb, csb, sb', hrunEB, hrunPB, huniB,
      hsubB, _, _, _, _, _, _, hconvB⟩ :=
    inferPEComplete ienv tenv 0 p t2 bindings2 e loc ss
      ⟨hiok, hrel0, hdistinctPat, hp2, he2'⟩
  have hrunEA' := hrunEA
  rw [hrunE] at hrunEA'
  simp only [Prod.mk.injEq, Exc.success.injEq] at hrunEA'
  rcases hrunEA' with ⟨hta, hsta⟩
  subst ta
  subst sta
  have hrunPA' := hrunPA
  rw [hrunP] at hrunPA'
  simp only [Prod.mk.injEq, Prod.mk.injEq, Exc.success.injEq] at hrunPA'
  rcases hrunPA' with ⟨⟨htp, hnb⟩, hstp⟩
  subst tpA
  subst nb1
  subst stpA
  have hsa : sa = s := by
    have h := huniA
    rw [hunify] at h
    exact (Option.some.inj h).symm
  subst sa
  have hrunEB' := hrunEB
  rw [hrunE] at hrunEB'
  simp only [Prod.mk.injEq, Exc.success.injEq] at hrunEB'
  rcases hrunEB' with ⟨htb, hstb⟩
  subst tb
  subst stb
  have hrunPB' := hrunPB
  rw [hrunP] at hrunPB'
  simp only [Prod.mk.injEq, Prod.mk.injEq, Exc.success.injEq] at hrunPB'
  rcases hrunPB' with ⟨⟨htp2, hnb2⟩, hstp2⟩
  subst tpB
  subst nb2
  subst stpB
  have hsb : sb = s := by
    have h := huniB
    rw [hunify] at h
    exact (Option.some.inj h).symm
  subst sb
  have hpureA : pureAddConstraints s csa sa' := by
    have hp := hsubA
    unfold subCompletion at hp
    exact hp.1
  have hpureB : pureAddConstraints s csb sb' := by
    have hp := hsubB
    unfold subCompletion at hp
    exact hp.1
  have hcompatA : tCompat s sa' :=
    (pureAddConstraintsSuccess s csa sa' ⟨hwS, hpureA⟩).2.2.1
  have hcompatB : tCompat s sb' :=
    (pureAddConstraintsSuccess s csb sb' ⟨hwS, hpureB⟩).2.2.1
  have hwalkA : ∀ entry ∈ tenv',
      tWalkstar sa' entry.2 = tWalkstar s entry.2 := by
    intro entry hentry
    have hfix := tWalkstarNoVars 0 (tWalkstar s entry.2) sa'
      ⟨hcompatA.2.1, hcheckEvery entry hentry⟩
    exact (hcompatA.2.2 entry.2).symm.trans hfix
  have hwalkB : ∀ entry ∈ tenv',
      tWalkstar sb' entry.2 = tWalkstar s entry.2 := by
    intro entry hentry
    have hfix := tWalkstarNoVars 0 (tWalkstar s entry.2) sb'
      ⟨hcompatB.2.1, hcheckEvery entry hentry⟩
    exact (hcompatB.2.2 entry.2).symm.trans hfix
  have hconvList : convertEnv sa' tenv' = convertEnv sb' tenv' := by
    unfold convertEnv
    apply List.map_congr_left
    intro entry hentry
    rcases entry with ⟨name, ty⟩
    rw [hwalkA (name, ty) hentry, hwalkB (name, ty) hentry]
  exact hconvList

end Flapjack.Compiler.Inference.TypeEDeterm
