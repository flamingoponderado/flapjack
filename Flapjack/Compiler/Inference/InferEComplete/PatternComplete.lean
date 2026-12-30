module

public import Flapjack.Compiler.Inference.InferEComplete.SimpTenvInvC
public import Flapjack.Compiler.Inference.InferEComplete.Extend
public import Flapjack.Compiler.Inference.InferEComplete.PureConstraints
public import Flapjack.Compiler.Inference.InferEComplete.SubstCheck
public import Flapjack.Compiler.Inference.InferEComplete.UnifyIgnore
public import Flapjack.Compiler.Inference.EnvRel.NamedSubst
public import Flapjack.Compiler.Inference.InferProps.TypeSubstWalkstar
public import Flapjack.Compiler.Inference.InferProps.Success
public import Flapjack.Compiler.Inference.InferProps.TypeNameCheckState
public import Flapjack.Compiler.Inference.InferProps.CheckT
public import Flapjack.Compiler.Inference.InferProps.Structural
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.Infer.HOLState
public import Flapjack.Compiler.Inference.Infer.Operations
public import Flapjack.Compiler.Inference.Infer.Constraint
public import Flapjack.Compiler.Inference.Infer.TypeNameCheck
public import Flapjack.Compiler.Inference.Unify.Compat
public import Flapjack.Compiler.Inference.Unify.Walkstar.Idempotent
public import Flapjack.TypeSoundInvariants
public import Flapjack.TypeSysProps.Environment
public import Flapjack.TypeSysProps.Abbrev
public import Flapjack.TypeSysProps.Freevars
public import Flapjack.Misc.ListEl
public import Flapjack.FiniteMap.DomExact

@[expose] public section

/-! Completeness of pattern inference: `infer_p_complete` from
`infer_eCompleteScript.sml`. -/
namespace Flapjack.Compiler.Inference.InferEComplete
open Flapjack Flapjack.AstHOL Flapjack.Misc.Location
  Flapjack.Basis.Pure.MlString Flapjack.TypeSystemHOL Flapjack.NamespaceHOL
  Flapjack.TypeSoundInvariants
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.InferTDisplay
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Unify
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Structural
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.InferProps.TypeSubstWalkstar
  Flapjack.Compiler.Inference.EnvRel
  Flapjack.Translator.Monadic.MonadBase

local instance : Nonempty InferT := ⟨.uvar 0⟩

namespace PatternCompleteWitness

/-- Same-module relation witness for the `InferState.subst` field. -/
private theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
      (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- Same-module existential witness for the result map `s0` (HOL `s'`). -/
private theorem holFmapAsFiniteSupportExistentialWitness_inferPComplete_s0
    (s0 : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup = s0.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 := by
  cases s0
  exact ⟨rfl, rfl, rfl⟩

end PatternCompleteWitness

private theorem convertT_walkstar_app_local (s : HolFiniteMapExact Nat InferT)
    (hw : tWfs s) (ts : List InferT) (tc : Nat) :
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

/-- Singleton environment inverse used by `pvar` and `pas`. -/
private theorem simpTenvInvCOne {α : Type} (s : HolFiniteMapExact Nat InferT)
    (tvs : Nat) (name : α) (t : SemanticT) (t' : InferT)
    (hfree : checkFreevars tvs [] t = true)
    (hwalk : unconvertT t = tWalkstar s t') :
    simpTenvInvC s tvs [(name, t')] [(name, t)] := by
  unfold simpTenvInvC
  constructor
  · intro n t0 hlook
    by_cases hsame : n = name
    · rw [hsame]
      simp [holALookup] at hlook
      rcases hlook with ⟨_, ht⟩
      subst t0
      refine ⟨hfree, t', ?_, hwalk⟩
      simp [holALookup]
    · simp [holALookup, hsame] at hlook
  · intro n t0 hlook
    by_cases hsame : n = name
    · rw [hsame]
      refine ⟨t, ?_⟩
      simp [holALookup]
    · simp [holALookup, hsame] at hlook

/-- Successful pattern inference returns a type checked by `tvs` under a
completion map whose domain covers the returned fresh-variable counter. -/
private theorem checkT_tWalkstar_pattern
    (l : LocErrInfo) (ienv : Env) (p : Pat) (st : InferState)
    (t : InferT) (nb : PatternBindings) (st' : InferState) (tvs : Nat)
    (cs : List (InferT × InferT)) (s : HolFiniteMapExact Nat InferT)
    (hrun : inferPatternModel l ienv p st = (.success (t, nb), st'))
    (hwSt : tWfs st.subst)
    (hsub : subCompletion tvs st'.nextUvar st'.subst cs s)
    (hdomS : s.domain = {k : Nat | k < st'.nextUvar}) :
    checkT tvs (fun _ => False) (tWalkstar s t) := by
  have hwSt' := inferPatternWfs.1 l ienv p st t nb st' ⟨hwSt, hrun⟩
  have hwS := subCompletionWfs tvs st'.nextUvar st'.subst cs s ⟨hwSt', hsub⟩
  have hcheck0 := (inferPatternCheckT.1 l ienv p st t nb st' hrun).2
  have hground : ∀ uv : Nat, uv ∈ s.domain →
      checkT tvs (fun _ => False) (tWalkstar s (.uvar uv)) := by
    intro uv huv
    exact hsub.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
  have hless := (checkTLess s tvs (fun k => k < st'.nextUvar)).1 t
    ⟨hwS, hground, hcheck0⟩
  have hpred : (fun v => v < st'.nextUvar ∧ v ∉ s.domain) =
      (fun _ : Nat => False) := by
    funext v
    have hv : v ∈ s.domain ↔ v < st'.nextUvar := by
      rw [hdomS]
      simp
    simp [hv]
  rwa [hpred] at hless

/-- The list companion of `checkT_tWalkstar_pattern`. -/
private theorem checkTList_tWalkstar_patterns
    (l : LocErrInfo) (ienv : Env) (ps : List Pat) (st : InferState)
    (ts : List InferT) (nb : PatternBindings) (st' : InferState) (tvs : Nat)
    (cs : List (InferT × InferT)) (s : HolFiniteMapExact Nat InferT)
    (hrun : inferPatternsModel l ienv ps st = (.success (ts, nb), st'))
    (hwSt : tWfs st.subst)
    (hsub : subCompletion tvs st'.nextUvar st'.subst cs s)
    (hdomS : s.domain = {k : Nat | k < st'.nextUvar}) :
    ∀ t ∈ ts, checkT tvs (fun _ => False) (tWalkstar s t) := by
  have hwSt' := inferPatternWfs.2 l ienv ps st ts nb st' ⟨hwSt, hrun⟩
  have hwS := subCompletionWfs tvs st'.nextUvar st'.subst cs s ⟨hwSt', hsub⟩
  have hcheck0 := (inferPatternCheckT.2 l ienv ps st ts nb st' hrun).2
  have hground : ∀ uv : Nat, uv ∈ s.domain →
      checkT tvs (fun _ => False) (tWalkstar s (.uvar uv)) := by
    intro uv huv
    exact hsub.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
  have hless := (checkTLess s tvs (fun k => k < st'.nextUvar)).2 ts
    ⟨hwS, hground, hcheck0⟩
  have hpred : (fun v => v < st'.nextUvar ∧ v ∉ s.domain) =
      (fun _ : Nat => False) := by
    funext v
    have hv : v ∈ s.domain ↔ v < st'.nextUvar := by
      rw [hdomS]
      simp
    simp [hv]
  intro t ht
  have hres := hless (tWalkstar s t)
    (List.mem_map.mpr ⟨t, ht, rfl⟩)
  rwa [hpred] at hres

/-- Pointwise consequence for every pair in a zip. -/
private theorem forall_mem_zip_local {α β : Type} {r : α × β → Prop}
    {xs : List α} {ys : List β}
    (h : ∀ (i : Nat) (hi : i < xs.length) (hj : i < ys.length),
      r (xs.get ⟨i, hi⟩, ys.get ⟨i, hj⟩)) :
    ∀ p ∈ xs.zip ys, r p := by
  intro p hp
  obtain ⟨i, hiZip, hpEq⟩ := List.mem_iff_getElem.mp hp
  rw [List.getElem_zip] at hpEq
  have hiA : i < xs.length := List.lt_length_left_of_zip hiZip
  have hiB : i < ys.length := List.lt_length_right_of_zip hiZip
  rw [← hpEq]
  exact h i hiA hiB

private theorem inferPCompleteTypeP :
    ∀ (tvs : Nat) (tenv : TypeEnv) (p : Pat) (t : SemanticT)
      (tenvE : List (MlString × SemanticT)),
      TypeP tvs tenv p t tenvE →
      ∀ (l : LocErrInfo) (s : HolFiniteMapExact Nat InferT) (ienv : Env)
        (st : InferState) (constraints : List (InferT × InferT)),
        tenvCtorOk tenv.c ∧ ienv.infC = tenv.c ∧ ienv.infT = tenv.t ∧
          tenvAbbrevOk tenv.t ∧ tWfs st.subst ∧
          subCompletion tvs st.nextUvar st.subst constraints s ∧
          st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
          s.domain = {k : Nat | k < st.nextUvar} →
        ∃ (t' : InferT) (new_bindings : List (MlString × InferT))
          (st' : InferState) (s0 : HolFiniteMapExact Nat InferT)
          (constraints' : List (InferT × InferT)),
          inferPatternModel l ienv p st = (.success (t', new_bindings), st') ∧
          subCompletion tvs st'.nextUvar st'.subst constraints' s0 ∧
          st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
          s0.domain = {k : Nat | k < st'.nextUvar} ∧
          tCompat s s0 ∧
          simpTenvInvC s0 tvs new_bindings tenvE ∧
          t = convertT (tWalkstar s0 t') := by
  intro tvs tenv p t tenvE htyped
  ·
    let P := fun (p : Pat) (t : SemanticT) (tenvE : List (MlString × SemanticT))
        (_ : TypeP tvs tenv p t tenvE) =>
      ∀ (l : LocErrInfo) (s : HolFiniteMapExact Nat InferT) (ienv : Env)
        (st : InferState) (constraints : List (InferT × InferT)),
        tenvCtorOk tenv.c ∧ ienv.infC = tenv.c ∧ ienv.infT = tenv.t ∧
          tenvAbbrevOk tenv.t ∧ tWfs st.subst ∧
          subCompletion tvs st.nextUvar st.subst constraints s ∧
          st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
          s.domain = {k : Nat | k < st.nextUvar} →
        ∃ (t' : InferT) (new_bindings : List (MlString × InferT))
          (st' : InferState) (s0 : HolFiniteMapExact Nat InferT)
          (constraints' : List (InferT × InferT)),
          inferPatternModel l ienv p st = (.success (t', new_bindings), st') ∧
          subCompletion tvs st'.nextUvar st'.subst constraints' s0 ∧
          st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
          s0.domain = {k : Nat | k < st'.nextUvar} ∧
          tCompat s s0 ∧
          simpTenvInvC s0 tvs new_bindings tenvE ∧
          t = convertT (tWalkstar s0 t')
    let Ps := fun (ps : List Pat) (ts : List SemanticT)
        (tenvE : List (MlString × SemanticT))
        (_ : TypePs tvs tenv ps ts tenvE) =>
      ∀ (l : LocErrInfo) (s : HolFiniteMapExact Nat InferT) (ienv : Env)
        (st : InferState) (constraints : List (InferT × InferT)),
        tenvCtorOk tenv.c ∧ ienv.infC = tenv.c ∧ ienv.infT = tenv.t ∧
          tenvAbbrevOk tenv.t ∧ tWfs st.subst ∧
          subCompletion tvs st.nextUvar st.subst constraints s ∧
          st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
          s.domain = {k : Nat | k < st.nextUvar} →
        ∃ (ts' : List InferT) (new_bindings : List (MlString × InferT))
          (st' : InferState) (s0 : HolFiniteMapExact Nat InferT)
          (constraints' : List (InferT × InferT)),
          inferPatternsModel l ienv ps st = (.success (ts', new_bindings), st') ∧
          subCompletion tvs st'.nextUvar st'.subst constraints' s0 ∧
          st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
          s0.domain = {k : Nat | k < st'.nextUvar} ∧
          tCompat s s0 ∧
          simpTenvInvC s0 tvs new_bindings tenvE ∧
          ts = ts'.map (fun x => convertT (tWalkstar s0 x))
    refine TypeP.rec (motive_1 := P) (motive_2 := Ps)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ htyped
    case refine_1 =>
      intro t free l s ienv st constraints hp
      rcases hp with ⟨hctor, hc, htinf, habbrev, hwSt, hsub, hdomSt, hdomS⟩
      let u : InferT := .uvar st.nextUvar
      let st1 : InferState := { st with nextUvar := st.nextUvar + 1 }
      let sNew : HolFiniteMapExact Nat InferT :=
        s.updateListEq [(st.nextUvar, unconvertT t)]
      let csNew : List (InferT × InferT) :=
        constraints ++ [(.uvar st.nextUvar, unconvertT t)]
      have hwsS : tWfs s := subCompletionWfs tvs st.nextUvar st.subst constraints s ⟨hwSt, hsub⟩
      have hgroundS : ∀ uv : Nat, uv ∈ s.domain →
          checkT tvs (fun _ => False) (tWalkstar s (.uvar uv)) := by
        intro uv huv
        exact hsub.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
      have hExt := extendOneProps st s constraints tvs t
        ⟨hwSt, hwsS, hsub.1, hgroundS, free, hdomS⟩
      dsimp only at hExt
      rcases hExt with
        ⟨hwsNew, hnewPure, hsubSSNew, hsubStNew, hcombined, hdomNew,
          hwalkNew, hgroundNew⟩
      refine ⟨u, [], st1, sNew, csNew, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [inferPatternModel]
        rw [bindSuccess]
        refine ⟨u, st1, ?_, ?_⟩
        · exact (freshUvarSuccess st u st1).mpr ⟨rfl, rfl⟩
        · exact (retSuccess (u, []) st1 (u, []) st1).mpr ⟨rfl, rfl⟩
      · refine ⟨hcombined, ?_, ?_⟩
        · intro k hk
          have hkNew : k < st1.nextUvar := by
            simpa [st1] using hk
          have hmem : k ∈ sNew.domain := by
            rw [hdomNew]
            exact hkNew
          simpa [HolFiniteMapExact.domain] using hmem
        · intro uv huv
          exact hgroundNew uv (by simpa [HolFiniteMapExact.domain, sNew] using huv)
      · intro k hk
        change k < st1.nextUvar
        have hkSt : k ∈ st.subst.domain := by simpa [st1] using hk
        have hlt : k < st.nextUvar := by simpa using hdomSt hkSt
        have hstep : st.nextUvar < st1.nextUvar := by
          change st.nextUvar < st.nextUvar + 1
          exact Nat.lt_succ_self _
        exact lt_trans hlt hstep
      · simpa [st1] using hdomNew
      · exact submapTCompat sNew s ⟨hwsNew, hsubSSNew⟩
      · exact simpTenvInvCEmpty sNew tvs
      · have hwalk : tWalkstar sNew u = unconvertT t := hwalkNew
        rw [hwalk]
        exact (checkFreevarsEmptyConvertUnconvertId t tvs free).symm
    case refine_2 =>
      intro name t free l s ienv st constraints hp
      rcases hp with ⟨hctor, hc, htinf, habbrev, hwSt, hsub, hdomSt, hdomS⟩
      let u : InferT := .uvar st.nextUvar
      let st1 : InferState := { st with nextUvar := st.nextUvar + 1 }
      let sNew : HolFiniteMapExact Nat InferT :=
        s.updateListEq [(st.nextUvar, unconvertT t)]
      let csNew : List (InferT × InferT) :=
        constraints ++ [(.uvar st.nextUvar, unconvertT t)]
      have hwsS : tWfs s := subCompletionWfs tvs st.nextUvar st.subst constraints s ⟨hwSt, hsub⟩
      have hgroundS : ∀ uv : Nat, uv ∈ s.domain →
          checkT tvs (fun _ => False) (tWalkstar s (.uvar uv)) := by
        intro uv huv
        exact hsub.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
      have hExt := extendOneProps st s constraints tvs t
        ⟨hwSt, hwsS, hsub.1, hgroundS, free, hdomS⟩
      dsimp only at hExt
      rcases hExt with
        ⟨hwsNew, hnewPure, hsubSSNew, hsubStNew, hcombined, hdomNew,
          hwalkNew, hgroundNew⟩
      refine ⟨u, [(name, u)], st1, sNew, csNew, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [inferPatternModel]
        rw [bindSuccess]
        refine ⟨u, st1, ?_, ?_⟩
        · exact (freshUvarSuccess st u st1).mpr ⟨rfl, rfl⟩
        · exact (retSuccess (u, [(name, u)]) st1 (u, [(name, u)]) st1).mpr ⟨rfl, rfl⟩
      · refine ⟨hcombined, ?_, ?_⟩
        · intro k hk
          have hkNew : k < st1.nextUvar := by
            simpa [st1] using hk
          have hmem : k ∈ sNew.domain := by
            rw [hdomNew]
            exact hkNew
          simpa [HolFiniteMapExact.domain] using hmem
        · intro uv huv
          exact hgroundNew uv (by simpa [HolFiniteMapExact.domain, sNew] using huv)
      · intro k hk
        change k < st1.nextUvar
        have hkSt : k ∈ st.subst.domain := by simpa [st1] using hk
        have hlt : k < st.nextUvar := by simpa using hdomSt hkSt
        have hstep : st.nextUvar < st1.nextUvar := by
          change st.nextUvar < st.nextUvar + 1
          exact Nat.lt_succ_self _
        exact lt_trans hlt hstep
      · simpa [st1] using hdomNew
      · exact submapTCompat sNew s ⟨hwsNew, hsubSSNew⟩
      · have hwalk : unconvertT t = tWalkstar sNew u := hwalkNew.symm
        exact simpTenvInvCOne sNew tvs name t u free hwalk
      · have hwalk : tWalkstar sNew u = unconvertT t := hwalkNew
        rw [hwalk]
        exact (checkFreevarsEmptyConvertUnconvertId t tvs free).symm
    case refine_3 =>
      intro n l s ienv st constraints hp
      rcases hp with ⟨hctor, hc, htinf, habbrev, hwSt, hsub, hdomSt, hdomS⟩
      have hwsS : tWfs s := subCompletionWfs tvs st.nextUvar st.subst constraints s ⟨hwSt, hsub⟩
      refine ⟨InferT.app [] 5, [], st, s, constraints, ?_, hsub, hdomSt, hdomS,
        tCompatRefl s hwsS, simpTenvInvCEmpty s tvs, ?_⟩
      · simp only [inferPatternModel]
        exact (retSuccess (InferT.app [] 5, []) st (InferT.app [] 5, []) st).mpr ⟨rfl, rfl⟩
      · simpa [Tint] using (convertT_walkstar_appNil_local s hwsS 5).symm
    case refine_4 =>
      intro c l s ienv st constraints hp
      rcases hp with ⟨hctor, hc, htinf, habbrev, hwSt, hsub, hdomSt, hdomS⟩
      have hwsS : tWfs s := subCompletionWfs tvs st.nextUvar st.subst constraints s ⟨hwSt, hsub⟩
      refine ⟨InferT.app [] 2, [], st, s, constraints, ?_, hsub, hdomSt, hdomS,
        tCompatRefl s hwsS, simpTenvInvCEmpty s tvs, ?_⟩
      · simp only [inferPatternModel]
        exact (retSuccess (InferT.app [] 2, []) st (InferT.app [] 2, []) st).mpr ⟨rfl, rfl⟩
      · simpa [Tchar] using (convertT_walkstar_appNil_local s hwsS 2).symm
    case refine_5 =>
      intro str l s ienv st constraints hp
      rcases hp with ⟨hctor, hc, htinf, habbrev, hwSt, hsub, hdomSt, hdomS⟩
      have hwsS : tWfs s := subCompletionWfs tvs st.nextUvar st.subst constraints s ⟨hwSt, hsub⟩
      refine ⟨InferT.app [] 8, [], st, s, constraints, ?_, hsub, hdomSt, hdomS,
        tCompatRefl s hwsS, simpTenvInvCEmpty s tvs, ?_⟩
      · simp only [inferPatternModel]
        exact (retSuccess (InferT.app [] 8, []) st (InferT.app [] 8, []) st).mpr ⟨rfl, rfl⟩
      · simpa [Tstring] using (convertT_walkstar_appNil_local s hwsS 8).symm
    case refine_6 =>
      intro w l s ienv st constraints hp
      rcases hp with ⟨hctor, hc, htinf, habbrev, hwSt, hsub, hdomSt, hdomS⟩
      have hwsS : tWfs s := subCompletionWfs tvs st.nextUvar st.subst constraints s ⟨hwSt, hsub⟩
      refine ⟨InferT.app [] 12, [], st, s, constraints, ?_, hsub, hdomSt, hdomS,
        tCompatRefl s hwsS, simpTenvInvCEmpty s tvs, ?_⟩
      · simp only [inferPatternModel]
        exact (retSuccess (InferT.app [] 12, []) st (InferT.app [] 12, []) st).mpr ⟨rfl, rfl⟩
      · simpa [Tword8] using (convertT_walkstar_appNil_local s hwsS 12).symm
    case refine_7 =>
      intro w l s ienv st constraints hp
      rcases hp with ⟨hctor, hc, htinf, habbrev, hwSt, hsub, hdomSt, hdomS⟩
      have hwsS : tWfs s := subCompletionWfs tvs st.nextUvar st.subst constraints s ⟨hwSt, hsub⟩
      refine ⟨InferT.app [] 11, [], st, s, constraints, ?_, hsub, hdomSt, hdomS,
        tCompatRefl s hwsS, simpTenvInvCEmpty s tvs, ?_⟩
      · simp only [inferPatternModel]
        exact (retSuccess (InferT.app [] 11, []) st (InferT.app [] 11, []) st).mpr ⟨rfl, rfl⟩
      · simpa [Tword64] using (convertT_walkstar_appNil_local s hwsS 11).symm
    case refine_9 =>
      intro ps types bindings typed ih l s ienv st constraints hp
      have hpre := hp
      rcases hp with ⟨hctor, hc, htinf, habbrev, hwSt, hsub, hdomSt, hdomS⟩
      obtain ⟨tsRes, nbRes, stRes, sIH, csIH, hrunPs, hsubIH, hdomStRes,
        hdomSIH, hcompatIH, hsimpIH, htsEq⟩ := ih l s ienv st constraints hpre
      refine ⟨InferT.app tsRes 9, nbRes, stRes, sIH, csIH, ?_, hsubIH,
        hdomStRes, hdomSIH, hcompatIH, hsimpIH, ?_⟩
      · simp only [inferPatternModel]
        rw [bindSuccess]
        refine ⟨(tsRes, nbRes), stRes, hrunPs, ?_⟩
        exact (retSuccess (InferT.app tsRes 9, nbRes) stRes
          (InferT.app tsRes 9, nbRes) stRes).mpr ⟨rfl, rfl⟩
      · have hwStRes : tWfs stRes.subst :=
          inferPatternWfs.2 l ienv ps st tsRes nbRes stRes ⟨hwSt, hrunPs⟩
        have hwSIH : tWfs sIH :=
          subCompletionWfs tvs stRes.nextUvar stRes.subst csIH sIH ⟨hwStRes, hsubIH⟩
        rw [convertT_walkstar_app_local sIH hwSIH tsRes 9]
        simp [Ttup, htsEq]
    case refine_10 =>
      intro p t bindings typed ih l s ienv st constraints hp
      have hpre := hp
      rcases hp with ⟨hctor, hc, htinf, habbrev, hwSt, hsub, hdomSt, hdomS⟩
      obtain ⟨tInfer, nb, stRes, sIH, csIH, hrunP, hsubIH, hdomStRes,
        hdomSIH, hcompatIH, hsimpIH, htEq⟩ := ih l s ienv st constraints hpre
      refine ⟨InferT.app [tInfer] 7, nb, stRes, sIH, csIH, ?_, hsubIH,
        hdomStRes, hdomSIH, hcompatIH, hsimpIH, ?_⟩
      · simp only [inferPatternModel]
        rw [bindSuccess]
        refine ⟨(tInfer, nb), stRes, hrunP, ?_⟩
        exact (retSuccess (InferT.app [tInfer] 7, nb) stRes
          (InferT.app [tInfer] 7, nb) stRes).mpr ⟨rfl, rfl⟩
      · have hwStRes : tWfs stRes.subst :=
          inferPatternWfs.1 l ienv p st tInfer nb stRes ⟨hwSt, hrunP⟩
        have hwSIH : tWfs sIH :=
          subCompletionWfs tvs stRes.nextUvar stRes.subst csIH sIH ⟨hwStRes, hsubIH⟩
        rw [convertT_walkstar_app_local sIH hwSIH [tInfer] 7]
        simp [Tref, htEq]
    case refine_11 =>
      intro p name t bindings typed ih l s ienv st constraints hp
      have hpre := hp
      rcases hp with ⟨hctor, hc, htinf, habbrev, hwSt, hsub, hdomSt, hdomS⟩
      obtain ⟨tInfer, nb, stRes, sIH, csIH, hrunP, hsubIH, hdomStRes,
        hdomSIH, hcompatIH, hsimpIH, htEq⟩ := ih l s ienv st constraints hpre
      have hcheckWalkT := checkT_tWalkstar_pattern l ienv p st tInfer nb stRes
        tvs csIH sIH hrunP hwSt hsubIH hdomSIH
      have hfreeT : checkFreevars tvs [] t = true := by
        rw [htEq]
        exact checkTToCheckFreevars tvs (fun _ => False) _ hcheckWalkT
      have hwalkT : unconvertT t = tWalkstar sIH tInfer := by
        rw [htEq]
        exact checkTEmptyUnconvertConvertId (tWalkstar sIH tInfer) tvs hcheckWalkT
      have hsingle := simpTenvInvCOne sIH tvs name t tInfer hfreeT hwalkT
      have hsimpFinal : simpTenvInvC sIH tvs (nb ++ [(name, tInfer)])
          (bindings ++ [(name, t)]) :=
        simpTenvInvCAppend sIH tvs [(name, tInfer)] [(name, t)] nb bindings
          ⟨hsingle, hsimpIH⟩
      refine ⟨tInfer, nb ++ [(name, tInfer)], stRes, sIH, csIH, ?_, hsubIH,
        hdomStRes, hdomSIH, hcompatIH, hsimpFinal, htEq⟩
      simp only [inferPatternModel]
      rw [bindSuccess]
      refine ⟨(tInfer, nb), stRes, hrunP, ?_⟩
      exact (retSuccess (tInfer, nb ++ [(name, tInfer)]) stRes
        (tInfer, nb ++ [(name, tInfer)]) stRes).mpr ⟨rfl, rfl⟩
    case refine_13 =>
      intro l s ienv st constraints hp
      rcases hp with ⟨hctor, hc, htinf, habbrev, hwSt, hsub, hdomSt, hdomS⟩
      have hwsS : tWfs s := subCompletionWfs tvs st.nextUvar st.subst constraints s ⟨hwSt, hsub⟩
      refine ⟨( [] : List InferT), [], st, s, constraints, ?_, hsub, hdomSt, hdomS,
        tCompatRefl s hwsS, simpTenvInvCEmpty s tvs, ?_⟩
      · simp only [inferPatternsModel]
        exact (retSuccess (([] : List InferT), []) st
          (([] : List InferT), []) st).mpr ⟨rfl, rfl⟩
      · rfl
    case refine_14 =>
      intro p ps t ts bindings rest head tail ihHead ihTail
        l s ienv st constraints hp
      have hpre := hp
      rcases hp with ⟨hctor, hc, htinf, habbrev, hwSt, hsub, hdomSt, hdomS⟩
      obtain ⟨tHead, bHead, st1, s1, cs1, hrunHead, hsub1, hdomSt1,
        hdomS1, hcompat1, hsimp1, htEqHead⟩ :=
          ihHead l s ienv st constraints hpre
      have hwSt1 : tWfs st1.subst :=
        inferPatternWfs.1 l ienv p st tHead bHead st1 ⟨hwSt, hrunHead⟩
      have hpTail : tenvCtorOk tenv.c ∧ ienv.infC = tenv.c ∧ ienv.infT = tenv.t ∧
          tenvAbbrevOk tenv.t ∧ tWfs st1.subst ∧
          subCompletion tvs st1.nextUvar st1.subst cs1 s1 ∧
          st1.subst.domain ⊆ {k : Nat | k < st1.nextUvar} ∧
          s1.domain = {k : Nat | k < st1.nextUvar} :=
        ⟨hctor, hc, htinf, habbrev, hwSt1, hsub1, hdomSt1, hdomS1⟩
      obtain ⟨tTail, bRest, st2, s2, cs2, hrunTail, hsub2, hdomSt2,
        hdomS2, hcompat2, hsimp2, htEqTail⟩ :=
          ihTail l s1 ienv st1 cs1 hpTail
      have hwSt2 : tWfs st2.subst :=
        inferPatternWfs.2 l ienv ps st1 tTail bRest st2 ⟨hwSt1, hrunTail⟩
      have hwS2 : tWfs s2 :=
        subCompletionWfs tvs st2.nextUvar st2.subst cs2 s2 ⟨hwSt2, hsub2⟩
      have hcheckHead := checkT_tWalkstar_pattern l ienv p st tHead bHead st1
        tvs cs1 s1 hrunHead hwSt hsub1 hdomS1
      have hwalkEq : tWalkstar s1 tHead = tWalkstar s2 tHead := by
        have h1 := tWalkstarNoVars tvs (tWalkstar s1 tHead) s2 ⟨hwS2, hcheckHead⟩
        have h2 := hcompat2.2.2 tHead
        exact h1.symm.trans h2
      have hsimpHead2 := simpTenvInvCMore s1 tvs bHead bindings s2 ⟨hsimp1, hcompat2⟩
      have hsimpFinal := simpTenvInvCAppend s2 tvs bHead bindings bRest rest
        ⟨hsimpHead2, hsimp2⟩
      have hcompatFinal := tCompatTrans s s1 s2 ⟨hcompat1, hcompat2⟩
      refine ⟨tHead :: tTail, bRest ++ bHead, st2, s2, cs2, ?_, hsub2,
        hdomSt2, hdomS2, hcompatFinal, hsimpFinal, ?_⟩
      · simp only [inferPatternsModel]
        rw [bindSuccess]
        refine ⟨(tHead, bHead), st1, hrunHead, ?_⟩
        rw [bindSuccess]
        refine ⟨(tTail, bRest), st2, hrunTail, ?_⟩
        exact (retSuccess (tHead :: tTail, bRest ++ bHead) st2
          (tHead :: tTail, bRest ++ bHead) st2).mpr ⟨rfl, rfl⟩
      · simp only [List.map_cons, List.cons.injEq]
        constructor
        · rw [htEqHead, hwalkEq]
        · exact htEqTail
    case refine_12 =>
      intro p typ bindings free names typed ih l s ienv st constraints hp
      have hpre := hp
      rcases hp with ⟨hctor, hc, htinf, habbrev, hwSt, hsub, hdomSt, hdomS⟩
      obtain ⟨tInfer, nb, stH, sIH, csIH, hrunP, hsubIH, hdomStH,
        hdomSIH, hcompatIH, hsimpIH, htEq⟩ :=
          ih l s ienv st constraints hpre
      let typ' : SemanticT := typeNameSubst ienv.infT typ
      have htypEq : typ' = typeNameSubst tenv.t typ := by
        simp [typ', htinf]
      have hfreePaint : checkFreevars 0 [] typ' = true := by
        rw [htypEq]
        exact Flapjack.TypeSysProps.checkFreevarsTypeNameSubst [] typ 0 tenv.t
          ⟨habbrev, names, free⟩
      have hwStH : tWfs stH.subst :=
        inferPatternWfs.1 l ienv p st tInfer nb stH ⟨hwSt, hrunP⟩
      have hwSIH : tWfs sIH :=
        subCompletionWfs tvs stH.nextUvar stH.subst csIH sIH ⟨hwStH, hsubIH⟩
      have hcheckWalkT := checkT_tWalkstar_pattern l ienv p st tInfer nb stH
        tvs csIH sIH hrunP hwSt hsubIH hdomSIH
      have hwalkUnconv : tWalkstar sIH tInfer = unconvertT typ' := by
        have hconv := checkTEmptyUnconvertConvertId (tWalkstar sIH tInfer) tvs hcheckWalkT
        rw [← htEq] at hconv
        rw [htypEq]
        exact hconv.symm
      have hAeq : inferTypeSubst [] typ' = unconvertT typ' :=
        (inferTypeSubstNil 0).1 typ' hfreePaint
      have hwalkA : tWalkstar sIH tInfer =
          tWalkstar sIH (inferTypeSubst [] typ') := by
        rw [hAeq, ← hwalkUnconv]
        exact (tWalkstarIdempotent sIH hwSIH tInfer).symm
      have hignore : pureAddConstraints sIH [(tInfer, inferTypeSubst [] typ')] sIH := by
        refine pureAddConstraintsIgnore sIH _ ⟨hwSIH, ?_⟩
        intro pr hmem
        simp only [List.mem_singleton] at hmem
        subst pr
        exact hwalkA
      have hcombined : pureAddConstraints stH.subst
          (csIH ++ [(tInfer, inferTypeSubst [] typ')]) sIH :=
        (pureAddConstraintsAppend stH.subst csIH sIH
          [(tInfer, inferTypeSubst [] typ')]).mpr ⟨sIH, hsubIH.1, hignore⟩
      obtain ⟨si, hswapped, hCompatSiSIH, hCompatSIHSi⟩ :=
        pureAddConstraintsSwap stH.subst csIH [(tInfer, inferTypeSubst [] typ')]
          sIH ⟨hwStH, hcombined⟩
      rcases (pureAddConstraintsAppend stH.subst
          [(tInfer, inferTypeSubst [] typ')] si csIH).mp hswapped with
        ⟨mid, hfirst, hrest⟩
      have huni : tUnifyModel stH.subst tInfer (inferTypeSubst [] typ') = some mid := by
        rcases hfirst with ⟨mid0, huni0, hnil⟩
        simp only [pureAddConstraints] at hnil
        simpa [hnil] using huni0
      let stFinal : InferState := { stH with subst := mid }
      have haddRun : addConstraintModel l tInfer (inferTypeSubst [] typ') stH =
          (.success (), stFinal) :=
        (addConstraintSuccess l tInfer (inferTypeSubst [] typ') stH stFinal ()).mpr
          ⟨rfl, mid, huni, rfl⟩
      have hnamesI : checkTypeNames ienv.infT typ = true := by
        simpa [htinf] using names
      have htypeRun : typeNameCheckSubst l
          (fun tv => MlString.concat [ofString "Type variable ", tv,
            ofString " found in type annotation. ",
            ofString "Type variables are not supported in type annotations."])
          ienv.infT [] typ stH = (.success typ', stH) :=
        (typeNameCheckSubstSuccess.1 typ l _ ienv.infT [] typ' stH stH).mpr
          ⟨rfl, rfl, free, hnamesI⟩
      have hwMid : tWfs mid :=
        pureAddConstraintsWfs stH.subst [(tInfer, inferTypeSubst [] typ')] mid
          ⟨hfirst, hwStH⟩
      have hMidSub : mid.submap si :=
        (pureAddConstraintsSuccess mid csIH si ⟨hwMid, hrest⟩).1
      have hgroundSIH : ∀ uv : Nat, uv ∈ sIH.domain →
          checkT tvs (fun _ => False) (tWalkstar sIH (.uvar uv)) := by
        intro uv huv
        exact hsubIH.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
      have hBi := tCompatBiGround sIH tvs si
        ⟨hgroundSIH, hCompatSIHSi, hCompatSiSIH⟩
      have hcompatFinal := tCompatTrans s sIH si ⟨hcompatIH, hCompatSIHSi⟩
      have hsimpFinal := simpTenvInvCMore sIH tvs nb bindings si
        ⟨hsimpIH, hCompatSIHSi⟩
      refine ⟨tInfer, nb, stFinal, si, csIH, ?_, ?_, ?_, ?_,
        hcompatFinal, hsimpFinal, ?_⟩
      · simp only [inferPatternModel]
        rw [bindSuccess]
        refine ⟨(tInfer, nb), stH, hrunP, ?_⟩
        rw [bindSuccess]
        refine ⟨typ', stH, htypeRun, ?_⟩
        rw [ignoreBindSuccess]
        refine ⟨(), stFinal, haddRun, ?_⟩
        exact (retSuccess (tInfer, nb) stFinal (tInfer, nb) stFinal).mpr ⟨rfl, rfl⟩
      · refine ⟨hrest, ?_, ?_⟩
        · intro k hk
          have hkSi : k ∈ si.domain := by
            rw [← hBi.2.1, hdomSIH]
            exact hk
          simpa [HolFiniteMapExact.domain] using hkSi
        · intro uv huv
          exact hBi.1 uv (by simpa [HolFiniteMapExact.domain] using huv)
      · intro k hk
        change k < stFinal.nextUvar
        have hkSi : k ∈ si.domain :=
          HolFiniteMapExact.submapFdomSubset mid si hMidSub hk
        have hkSIH : k ∈ sIH.domain := by
          rw [hBi.2.1]
          exact hkSi
        rw [hdomSIH] at hkSIH
        exact hkSIH
      · have hdomEq : si.domain = {k : Nat | k < stH.nextUvar} := by
          rw [← hBi.2.1]
          exact hdomSIH
        simpa [stFinal] using hdomEq
      · rw [htEq]
        exact congrArg convertT (hBi.2.2.1 tInfer)
    case refine_8 =>
      intro name ps types params tid args bindings free arity typed lookup ih
        l s ienv st constraints hp
      have hpre := hp
      rcases hp with ⟨hctor, hc, htinf, habbrev, hwSt, hsub, hdomSt, hdomS⟩
      obtain ⟨tsIH, nb, st1, sIH, csIH, hrunPs, hsubIH, hdomSt1,
        hdomSIH, hcompatIH, hsimpIH, htsEq⟩ :=
          ih l s ienv st constraints hpre
      have hwSt1 : tWfs st1.subst :=
        inferPatternWfs.2 l ienv ps st tsIH nb st1 ⟨hwSt, hrunPs⟩
      have hwSIH : tWfs sIH :=
        subCompletionWfs tvs st1.nextUvar st1.subst csIH sIH ⟨hwSt1, hsubIH⟩
      have hgroundSIH : ∀ uv : Nat, uv ∈ sIH.domain →
          checkT tvs (fun _ => False) (tWalkstar sIH (.uvar uv)) := by
        intro uv huv
        exact hsubIH.2.2 uv (by simpa [HolFiniteMapExact.domain] using huv)
      have hcheckArgs : ∀ x ∈ args, checkFreevars tvs [] x = true :=
        List.all_eq_true.mp free
      have hExt := extendMultiProps st1 csIH sIH args tvs
        ⟨hwSt1, hwSIH, hsubIH.1, hgroundSIH, hcheckArgs, hdomSIH⟩
      dsimp only at hExt
      rcases hExt with
        ⟨hExtPureSIH_, hExtPureSt1_, hExtWfs_, hExtSubmapSIH_,
          hExtSubmapSt1_, hExtDom_, hExtWalk_, hExtGround_⟩
      let tys : List Nat := (List.range args.length).map (fun i => st1.nextUvar + i)
      let targs : List InferT := args.map unconvertT
      let fresh : List InferT := tys.map InferT.uvar
      let constraintsExt : List (InferT × InferT) := fresh.zip targs
      let sExt : HolFiniteMapExact Nat InferT := sIH.updateListEq (tys.zip targs)
      have hExtPureSIH : pureAddConstraints sIH constraintsExt sExt := by
        simpa only [constraintsExt, fresh, targs, tys, sExt] using hExtPureSIH_
      have hExtPureSt1 : pureAddConstraints st1.subst
          (csIH ++ constraintsExt) sExt := by
        simpa only [constraintsExt, fresh, targs, tys, sExt] using hExtPureSt1_
      have hExtWfs : tWfs sExt := by
        simpa only [sExt, tys, targs] using hExtWfs_
      have hExtSubmapSIH : sIH.submap sExt := by
        simpa only [sExt, tys, targs] using hExtSubmapSIH_
      have hExtSubmapSt1 : st1.subst.submap sExt := by
        simpa only [sExt, tys, targs] using hExtSubmapSt1_
      have hExtDom : sExt.domain = {k : Nat | k < st1.nextUvar + args.length} := by
        simpa only [sExt, tys, targs] using hExtDom_
      have hExtWalk : ∀ n : Nat, n < args.length →
          tWalkstar sExt (.uvar (st1.nextUvar + n)) = holEl n targs := by
        intro n hn
        simpa only [sExt, tys, targs] using hExtWalk_ n hn
      have hExtGround : ∀ uv : Nat, uv ∈ sExt.domain →
          checkT tvs (fun _ => False) (tWalkstar sExt (.uvar uv)) := by
        intro uv huv
        simpa only [sExt, tys, targs] using hExtGround_ uv huv
      let expected : List InferT := types.map (inferTypeSubst (params.zip fresh))
      let constraintsAct : List (InferT × InferT) := tsIH.zip expected
      have hLenTypes : types.length = tsIH.length := by
        simpa using congrArg List.length htsEq
      have hLen : tsIH.length = expected.length := by
        have hExp : expected.length = types.length := by simp [expected]
        omega
      have hlookI : nsLookup ienv.infC name = some (params, types, tid) := by
        rw [hc]
        exact lookup
      have hlookForCtor : @nsLookup MlString MlString
          (List MlString × List SemanticT × TypeIdent)
          (Flapjack.TypeSysProps.instDecidableEq_flapjack MlString)
          (Flapjack.TypeSysProps.instDecidableEq_flapjack MlString)
          tenv.c name = some (params, types, tid) := by
        have irrel := nsLookup_decEq_irrel (M := MlString) (N := MlString)
          (V := List MlString × List SemanticT × TypeIdent)
          Flapjack.Basis.Pure.MlString.instDecidableEqMlString
          (Flapjack.TypeSysProps.instDecidableEq_flapjack MlString)
          Flapjack.Basis.Pure.MlString.instDecidableEqMlString
          (Flapjack.TypeSysProps.instDecidableEq_flapjack MlString) tenv.c name
        rw [lookup] at irrel
        exact irrel.symm
      have hfreeTypesAll : types.all (checkFreevars 0 params) = true :=
        Flapjack.TypeSysProps.tenvCtorOk_lookup tenv.c name params types tid
          ⟨hctor, hlookForCtor⟩
      have hcheckListIH := checkTList_tWalkstar_patterns l ienv ps st tsIH nb st1
        tvs csIH sIH hrunPs hwSt hsubIH hdomSIH
      have hCompatSIHSExt : tCompat sIH sExt :=
        (pureAddConstraintsSuccess sIH constraintsExt sExt
          ⟨hwSIH, hExtPureSIH⟩).2.2.1
      have hfreshParams : fresh = (List.range params.length).map
          (fun k => InferT.uvar (st1.nextUvar + k)) := by
        simp [fresh, tys, List.map_map, Function.comp_def, arity]
      have hwalkFresh : (List.range params.length).map
          (fun n => tWalkstar sExt (.uvar (st1.nextUvar + n))) = targs := by
        apply List.ext_getElem
        · simp [targs, arity]
        · intro n hn1 hn2
          have hnParams : n < params.length := by simpa using hn1
          have hnArgs : n < args.length := by omega
          have hnTargs : n < targs.length := by simpa [targs] using hnArgs
          have hleft : ((List.range params.length).map
              (fun n => tWalkstar sExt (.uvar (st1.nextUvar + n))))[n] =
              holEl n targs := by
            simp only [List.getElem_map, List.getElem_range]
            exact hExtWalk n hnArgs
          rw [hleft]
          exact holEl_eq_getElem n targs hnTargs
      have hpoint : ∀ (i : Nat) (hi : i < tsIH.length) (hiExp : i < expected.length),
          tWalkstar sExt (tsIH.get ⟨i, hi⟩) =
            tWalkstar sExt (expected.get ⟨i, hiExp⟩) := by
        intro i hi hiExp
        have hiTypes : i < types.length := by omega
        let u : SemanticT := types.get ⟨i, hiTypes⟩
        have huMem : u ∈ types := List.getElem_mem hiTypes
        have hfreeU0 : checkFreevars 0 params u = true :=
          (List.all_eq_true.mp hfreeTypesAll) u huMem
        have hfreeU : checkFreevars tvs params u = true :=
          Flapjack.TypeSysProps.checkFreevarsAdd 0 params u hfreeU0 tvs (Nat.zero_le tvs)
        have hExpectedGet : expected.get ⟨i, hiExp⟩ =
            inferTypeSubst (params.zip fresh) u := by
          simp [expected, u, List.get_eq_getElem, List.getElem_map]
        have hArgsCheck : ∀ x ∈ targs, checkT tvs (fun _ => False) x := by
          intro x hx
          change x ∈ args.map unconvertT at hx
          rcases List.mem_map.mp hx with ⟨arg, harg, rfl⟩
          have hfreeArg : checkFreevars tvs [] arg = true := hcheckArgs arg harg
          exact checkFreevarsToCheckT tvs arg () hfreeArg
        have hTargsLen : targs.length = params.length := by simp [targs, arity]
        have hcheckNorm : checkT tvs (fun _ => False)
            (inferTypeSubst (params.zip targs) u) :=
          (inferTypeSubstCheckTLess targs params tvs
            ⟨hTargsLen, hArgsCheck⟩).1 u hfreeU
        have hwalkExpected : tWalkstar sExt
            (inferTypeSubst (params.zip fresh) u) =
            inferTypeSubst (params.zip targs) u := by
          rw [hfreshParams]
          rw [substInferSubstSwap.1 u params sExt st1.nextUvar hExtWfs]
          rw [hwalkFresh]
        have hTargsMap : targs.map convertT = args := by
          calc
            targs.map convertT = args.map (fun a => convertT (unconvertT a)) := by
              simp only [targs, List.map_map]
              rfl
            _ = args.map id := by
              apply List.map_congr_left
              intro a ha
              exact checkFreevarsEmptyConvertUnconvertId a tvs (hcheckArgs a ha)
            _ = args := List.map_id args
        have hconvExpected : convertT
            (tWalkstar sExt (expected.get ⟨i, hiExp⟩)) =
            typeSubst (typeSubstMap (params.zip args)) u := by
          rw [hExpectedGet, hwalkExpected]
          rw [convertTSubst.1 u params targs
            ⟨by simp [targs, arity], hfreeU0⟩]
          rw [hTargsMap, Flapjack.TypeSysProps.alistToFmapEqTypeSubstMap]
        have hconvActualIH : convertT (tWalkstar sIH (tsIH.get ⟨i, hi⟩)) =
            typeSubst (typeSubstMap (params.zip args)) u := by
          have hget? := congrArg (fun l : List SemanticT => l[i]?) htsEq
          rw [List.getElem?_map, List.getElem?_map] at hget?
          simp only [List.getElem?_eq_getElem hiTypes,
            List.getElem?_eq_getElem hi, Option.map_some,
            Option.some.injEq] at hget?
          have htsGet : tsIH.get ⟨i, hi⟩ = tsIH[i] := rfl
          rw [htsGet]
          exact hget?.symm
        have hcheckActualIH := hcheckListIH (tsIH.get ⟨i, hi⟩)
          (by simp)
        have hwalkActualEq : tWalkstar sExt (tsIH.get ⟨i, hi⟩) =
            tWalkstar sIH (tsIH.get ⟨i, hi⟩) := by
          have h1 := tWalkstarNoVars tvs (tWalkstar sIH (tsIH.get ⟨i, hi⟩)) sExt
            ⟨hExtWfs, hcheckActualIH⟩
          have h2 := hCompatSIHSExt.2.2 (tsIH.get ⟨i, hi⟩)
          exact h2.symm.trans h1
        have hcheckActualExt : checkT tvs (fun _ => False)
            (tWalkstar sExt (tsIH.get ⟨i, hi⟩)) := by
          rw [hwalkActualEq]
          exact hcheckActualIH
        have hwalkExpectedVal : tWalkstar sExt (expected.get ⟨i, hiExp⟩) =
            inferTypeSubst (params.zip targs) u := by
          rw [hExpectedGet, hwalkExpected]
        have hcheckExpectedExt : checkT tvs (fun _ => False)
            (tWalkstar sExt (expected.get ⟨i, hiExp⟩)) := by
          rw [hwalkExpectedVal]
          exact hcheckNorm
        have hconvWalkActual : convertT (tWalkstar sExt (tsIH.get ⟨i, hi⟩)) =
            typeSubst (typeSubstMap (params.zip args)) u := by
          rw [hwalkActualEq, hconvActualIH]
        have hconvWalkEq : convertT (tWalkstar sExt (tsIH.get ⟨i, hi⟩)) =
            convertT (tWalkstar sExt (expected.get ⟨i, hiExp⟩)) :=
          hconvWalkActual.trans hconvExpected.symm
        exact convertBiRemove _ _ tvs tvs
          ⟨hconvWalkEq, hcheckActualExt, hcheckExpectedExt⟩
      have hIgnoreAct : pureAddConstraints sExt constraintsAct sExt := by
        refine pureAddConstraintsIgnore sExt constraintsAct ⟨hExtWfs, ?_⟩
        intro pr hmem
        exact forall_mem_zip_local (r := fun p : InferT × InferT =>
          tWalkstar sExt p.1 = tWalkstar sExt p.2) hpoint pr hmem
      have hCombined : pureAddConstraints st1.subst
          ((csIH ++ constraintsExt) ++ constraintsAct) sExt :=
        (pureAddConstraintsAppend st1.subst (csIH ++ constraintsExt) sExt
          constraintsAct).mpr ⟨sExt, hExtPureSt1, hIgnoreAct⟩
      obtain ⟨si, hSwapped, hCompatSiSExt, hCompatSExtSi⟩ :=
        pureAddConstraintsSwap st1.subst (csIH ++ constraintsExt) constraintsAct
          sExt ⟨hwSt1, hCombined⟩
      rcases (pureAddConstraintsAppend st1.subst constraintsAct si
          (csIH ++ constraintsExt)).mp hSwapped with ⟨mid, hActMid, hRest⟩
      let st2 : InferState := { st1 with nextUvar := st1.nextUvar + params.length }
      let stFinal : InferState := { st2 with subst := mid }
      have hwMid : tWfs mid :=
        pureAddConstraintsWfs st1.subst constraintsAct mid ⟨hActMid, hwSt1⟩
      have hwSi : tWfs si :=
        pureAddConstraintsWfs mid (csIH ++ constraintsExt) si ⟨hRest, hwMid⟩
      have hMidSub : mid.submap si :=
        (pureAddConstraintsSuccess mid (csIH ++ constraintsExt) si
          ⟨hwMid, hRest⟩).1
      have hBi := tCompatBiGround sExt tvs si
        ⟨hExtGround, hCompatSExtSi, hCompatSiSExt⟩
      have hdomSi : si.domain = {k : Nat | k < stFinal.nextUvar} := by
        rw [← hBi.2.1, hExtDom]
        have hnu : stFinal.nextUvar = st1.nextUvar + args.length := by
          simp [stFinal, st2, arity]
        rw [hnu]
      have hCompatSIHSi : tCompat sIH si :=
        tCompatTrans sIH sExt si ⟨hCompatSIHSExt, hCompatSExtSi⟩
      have hcompatFinal := tCompatTrans s sIH si ⟨hcompatIH, hCompatSIHSi⟩
      have hsimpFinal := simpTenvInvCMore sIH tvs nb bindings si
        ⟨hsimpIH, hCompatSIHSi⟩
      have hfreeArgsEq : args = fresh.map (fun x => convertT (tWalkstar si x)) := by
        apply List.ext_getElem
        · simp [fresh, tys]
        · intro i hiArgs hiFresh
          rw [List.getElem_map]
          have hiFresh' : i < fresh.length := by simpa using hiFresh
          have hfreshGet : fresh[i] =
              InferT.uvar (st1.nextUvar + i) := by
            simp [fresh, tys, List.getElem_map]
          rw [hfreshGet]
          have hwalkSi : tWalkstar si (.uvar (st1.nextUvar + i)) =
              tWalkstar sExt (.uvar (st1.nextUvar + i)) :=
            (hBi.2.2.1 (.uvar (st1.nextUvar + i))).symm
          rw [hwalkSi, hExtWalk i hiArgs]
          have hiTargs : i < targs.length := by simpa [targs] using hiArgs
          rw [holEl_eq_getElem i targs hiTargs]
          simp only [targs, List.getElem_map]
          have hfreeArg : checkFreevars tvs []
              (args.get ⟨i, hiArgs⟩) = true :=
            hcheckArgs _ (List.getElem_mem hiArgs)
          exact (checkFreevarsEmptyConvertUnconvertId _ tvs hfreeArg).symm
      have hlookRun : lookupStEx l (ofString "constructor") name ienv.infC st =
          (.success (params, types, tid), st) :=
        (lookupStExSuccess l (ofString "constructor") name ienv.infC st
          (params, types, tid) st).mpr ⟨hlookI, rfl⟩
      have hfreshRun : freshUvars (ε := Option Locs × MlString) params.length st1 =
          (.success fresh, st2) :=
        (nFreshUvarSuccess (ε := Option Locs × MlString) params.length st1
          fresh st2).mpr ⟨hfreshParams, rfl⟩
      have hguardRun : guard (decide (tsIH.length = types.length)) l
          (MlString.concat [ofString "Constructor ", idToString name,
            ofString " given ", .implode (Flapjack.holNumToDecString tsIH.length),
            ofString " arguments, but expected ",
            .implode (Flapjack.holNumToDecString types.length)]) st2 =
          (.success (), st2) :=
        (guardSuccess (decide (tsIH.length = types.length)) l _ st2 () st2).mpr
          ⟨decide_eq_true_eq.mpr hLenTypes.symm, rfl, rfl⟩
      have haddRun : addConstraintsModel l tsIH expected st2 =
          (.success (), stFinal) :=
        (addConstraintsSuccess l tsIH expected st2 stFinal ()).mpr
          ⟨hLen, rfl, rfl, rfl, hActMid⟩
      refine ⟨InferT.app fresh tid, nb, stFinal, si, csIH ++ constraintsExt,
        ?_, ?_, ?_, ?_, hcompatFinal, hsimpFinal, ?_⟩
      · simp only [inferPatternModel]
        rw [bindSuccess]
        refine ⟨(params, types, tid), st, hlookRun, ?_⟩
        rw [bindSuccess]
        refine ⟨(tsIH, nb), st1, hrunPs, ?_⟩
        rw [bindSuccess]
        refine ⟨fresh, st2, hfreshRun, ?_⟩
        rw [ignoreBindSuccess]
        refine ⟨(), st2, hguardRun, ?_⟩
        rw [ignoreBindSuccess]
        refine ⟨(), stFinal, haddRun, ?_⟩
        exact (retSuccess (InferT.app fresh tid, nb) stFinal
          (InferT.app fresh tid, nb) stFinal).mpr ⟨rfl, rfl⟩
      · refine ⟨hRest, ?_, ?_⟩
        · intro k hk
          have hkMem : k ∈ si.domain := by
            rw [hdomSi]
            exact hk
          simpa [HolFiniteMapExact.domain] using hkMem
        · intro uv huv
          exact hBi.1 uv (by simpa [HolFiniteMapExact.domain] using huv)
      · intro k hk
        change k < stFinal.nextUvar
        have hkSi : k ∈ si.domain :=
          HolFiniteMapExact.submapFdomSubset mid si hMidSub hk
        rw [hdomSi] at hkSi
        exact hkSi
      · exact hdomSi
      · rw [convertT_walkstar_app_local si hwSi fresh tid, ← hfreeArgsEq]

/-- Original `infer_p_complete`: pattern inference and pattern-list inference
complete the declarative pattern typing under a completed substitution.
The relation qualifier names the `InferState.subst` field and the standalone
map `s`, with the same-module carrier witness
`holFmapAsFiniteSupportRelationWitness_InferState`.  The existential qualifier
names `s0` with the same-module witness
`holFmapAsFiniteSupportExistentialWitness_inferPComplete_s0`.  The
substitution, unification and walkstar models are equal to HOL's definitions
for well-formed substitutions only.  Outside `t_wfs` HOL leaves
`t_unify`/`t_walkstar` unspecified and Lean makes a choice.  Length note: HOL
is 289 lines from the Theorem line through QED (1177-1465). The Lean file is
1,048 lines including the private `inferPCompleteTypeP` helper and shared
helpers (about 3.6x), disclosed over 2x. -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "infer_p_complete"
  (fmap_as_finite_support_relation := [InferState.subst, s])
  (fmap_as_finite_support_existentials := [s0])]
theorem inferPComplete :
    (∀ (tvs : Nat) (tenv : TypeEnv) (p : Pat) (t : SemanticT)
      (tenvE : List (MlString × SemanticT)),
      TypeP tvs tenv p t tenvE →
      ∀ (l : LocErrInfo) (s : HolFiniteMapExact Nat InferT) (ienv : Env)
        (st : InferState) (constraints : List (InferT × InferT)),
        tenvCtorOk tenv.c ∧ ienv.infC = tenv.c ∧ ienv.infT = tenv.t ∧
          tenvAbbrevOk tenv.t ∧ tWfs st.subst ∧
          subCompletion tvs st.nextUvar st.subst constraints s ∧
          st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
          s.domain = {k : Nat | k < st.nextUvar} →
        ∃ (t' : InferT) (new_bindings : List (MlString × InferT))
          (st' : InferState),
          ∃ (s0 : HolFiniteMapExact Nat InferT)
          (constraints' : List (InferT × InferT)),
          inferPatternModel l ienv p st = (.success (t', new_bindings), st') ∧
          subCompletion tvs st'.nextUvar st'.subst constraints' s0 ∧
          st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
          s0.domain = {k : Nat | k < st'.nextUvar} ∧
          tCompat s s0 ∧
          simpTenvInvC s0 tvs new_bindings tenvE ∧
          t = convertT (tWalkstar s0 t')) ∧
    (∀ (tvs : Nat) (tenv : TypeEnv) (ps : List Pat) (ts : List SemanticT)
      (tenvE : List (MlString × SemanticT)),
      TypePs tvs tenv ps ts tenvE →
      ∀ (l : LocErrInfo) (s : HolFiniteMapExact Nat InferT) (ienv : Env)
        (st : InferState) (constraints : List (InferT × InferT)),
        tenvCtorOk tenv.c ∧ ienv.infC = tenv.c ∧ ienv.infT = tenv.t ∧
          tenvAbbrevOk tenv.t ∧ tWfs st.subst ∧
          subCompletion tvs st.nextUvar st.subst constraints s ∧
          st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
          s.domain = {k : Nat | k < st.nextUvar} →
        ∃ (ts' : List InferT) (new_bindings : List (MlString × InferT))
          (st' : InferState),
          ∃ (s0 : HolFiniteMapExact Nat InferT)
          (constraints' : List (InferT × InferT)),
          inferPatternsModel l ienv ps st = (.success (ts', new_bindings), st') ∧
          subCompletion tvs st'.nextUvar st'.subst constraints' s0 ∧
          st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
          s0.domain = {k : Nat | k < st'.nextUvar} ∧
          tCompat s s0 ∧
          simpTenvInvC s0 tvs new_bindings tenvE ∧
          ts = ts'.map (fun x => convertT (tWalkstar s0 x))) := by
  refine ⟨inferPCompleteTypeP, ?_⟩
  intro tvs tenv ps ts tenvE htyped
  revert tvs tenv ts tenvE htyped
  induction ps with
  | nil =>
    intro tvs tenv ts tenvE htyped
    cases htyped with
    | nil =>
      intro l s ienv st constraints hp
      rcases hp with ⟨hctor, hc, htinf, habbrev, hwSt, hsub, hdomSt, hdomS⟩
      have hwsS : tWfs s :=
        subCompletionWfs tvs st.nextUvar st.subst constraints s ⟨hwSt, hsub⟩
      refine ⟨([] : List InferT), [], st, s, constraints, ?_, hsub, hdomSt,
        hdomS, tCompatRefl s hwsS, simpTenvInvCEmpty s tvs, ?_⟩
      · simp only [inferPatternsModel]
        exact (retSuccess (([] : List InferT), []) st
          (([] : List InferT), []) st).mpr ⟨rfl, rfl⟩
      · rfl
  | cons p ps ih =>
    intro tvs tenv ts tenvE htyped
    cases htyped with
    | cons _ _ t ts' bindings rest head tail =>
      intro l s ienv st constraints hp
      have hpre := hp
      rcases hp with ⟨hctor, hc, htinf, habbrev, hwSt, hsub, hdomSt, hdomS⟩
      obtain ⟨tHead, bHead, st1, s1, cs1, hrunHead, hsub1, hdomSt1,
        hdomS1, hcompat1, hsimp1, htEqHead⟩ :=
          inferPCompleteTypeP tvs tenv p t bindings head l s ienv st constraints hpre
      have hwSt1 : tWfs st1.subst :=
        inferPatternWfs.1 l ienv p st tHead bHead st1 ⟨hwSt, hrunHead⟩
      have hpTail : tenvCtorOk tenv.c ∧ ienv.infC = tenv.c ∧ ienv.infT = tenv.t ∧
          tenvAbbrevOk tenv.t ∧ tWfs st1.subst ∧
          subCompletion tvs st1.nextUvar st1.subst cs1 s1 ∧
          st1.subst.domain ⊆ {k : Nat | k < st1.nextUvar} ∧
          s1.domain = {k : Nat | k < st1.nextUvar} :=
        ⟨hctor, hc, htinf, habbrev, hwSt1, hsub1, hdomSt1, hdomS1⟩
      obtain ⟨tTail, bRest, st2, s2, cs2, hrunTail, hsub2, hdomSt2,
        hdomS2, hcompat2, hsimp2, htEqTail⟩ :=
          ih tvs tenv ts' rest tail l s1 ienv st1 cs1 hpTail
      have hwSt2 : tWfs st2.subst :=
        inferPatternWfs.2 l ienv ps st1 tTail bRest st2 ⟨hwSt1, hrunTail⟩
      have hwS2 : tWfs s2 :=
        subCompletionWfs tvs st2.nextUvar st2.subst cs2 s2 ⟨hwSt2, hsub2⟩
      have hcheckHead := checkT_tWalkstar_pattern l ienv p st tHead bHead st1
        tvs cs1 s1 hrunHead hwSt hsub1 hdomS1
      have hwalkEq : tWalkstar s1 tHead = tWalkstar s2 tHead := by
        have h1 := tWalkstarNoVars tvs (tWalkstar s1 tHead) s2 ⟨hwS2, hcheckHead⟩
        have h2 := hcompat2.2.2 tHead
        exact h1.symm.trans h2
      have hsimpHead2 := simpTenvInvCMore s1 tvs bHead bindings s2 ⟨hsimp1, hcompat2⟩
      have hsimpFinal := simpTenvInvCAppend s2 tvs bHead bindings bRest rest
        ⟨hsimpHead2, hsimp2⟩
      have hcompatFinal := tCompatTrans s s1 s2 ⟨hcompat1, hcompat2⟩
      refine ⟨tHead :: tTail, bRest ++ bHead, st2, s2, cs2, ?_, hsub2,
        hdomSt2, hdomS2, hcompatFinal, hsimpFinal, ?_⟩
      · simp only [inferPatternsModel]
        rw [bindSuccess]
        refine ⟨(tHead, bHead), st1, hrunHead, ?_⟩
        rw [bindSuccess]
        refine ⟨(tTail, bRest), st2, hrunTail, ?_⟩
        exact (retSuccess (tHead :: tTail, bRest ++ bHead) st2
          (tHead :: tTail, bRest ++ bHead) st2).mpr ⟨rfl, rfl⟩
      · simp only [List.map_cons, List.cons.injEq]
        constructor
        · rw [htEqHead, hwalkEq]
        · exact htEqTail

end Flapjack.Compiler.Inference.InferEComplete
