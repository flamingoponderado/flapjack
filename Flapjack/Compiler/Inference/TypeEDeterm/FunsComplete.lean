module

public import Flapjack.Compiler.Inference.TypeEDeterm.PairComplete
public import Flapjack.Compiler.Inference.TypeEDeterm.Determinism
public import Flapjack.Compiler.Inference.InferEComplete.ExpressionComplete
public import Flapjack.Compiler.Inference.InferEComplete.Extend
public import Flapjack.Compiler.Inference.InferEComplete.PesComplete
public import Flapjack.Compiler.Inference.InferEComplete.WalkstarFacts
public import Flapjack.Compiler.Inference.InferEComplete.CompletionHelpers
public import Flapjack.Compiler.Inference.InferSound
public import Flapjack.Compiler.Inference.InferProps.CheckMonotone
public import Flapjack.Compiler.Inference.InferProps.VwalkCheck
public import Flapjack.Compiler.Inference.InferProps.CheckS
public import Flapjack.Compiler.Inference.InferProps.CheckT
public import Flapjack.Compiler.Inference.InferProps.Structural
public import Flapjack.Compiler.Inference.InferProps.InitState
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.InferProps.Keeps
public import Flapjack.Compiler.Inference.InferESound
public import Flapjack.TypeSysProps.TypingLists
public import Flapjack.TypeSysProps.Environment
public import Flapjack.Misc.ListLookup
public import Flapjack.Misc.ListEl
public import Flapjack.FiniteMap.AlistExact.LookupAgreement
public import Flapjack.NamespaceProps.AppendLookup
public import Flapjack.NamespaceProps.AlistLookup
public import Flapjack.Misc.FiniteMapRange

@[expose] public section

/-! Completeness of inference for mutually recursive function lists:
`infer_funs_complete` from `type_eDetermScript.sml`. -/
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
  Flapjack.Compiler.Inference.InferSound
  Flapjack.Compiler.Inference.EnvRel
  Flapjack.TypeSysProps
  Flapjack.Misc
  Flapjack.Translator.Monadic.MonadBase

local instance : Nonempty InferT := ⟨.uvar 0⟩

private theorem forall_mem_zip_local {α β : Type} {r : α × β → Prop}
    {xs : List α} {ys : List β}
    (h : ∀ (i : Nat) (hi : i < xs.length) (hj : i < ys.length),
      r (xs[i]'hi, ys[i]'hj)) :
    ∀ p ∈ xs.zip ys, r p := by
  intro p hp
  obtain ⟨i, hiZip, hpEq⟩ := List.mem_iff_getElem.mp hp
  rw [List.getElem_zip] at hpEq
  have hiA : i < xs.length := List.lt_length_left_of_zip hiZip
  have hiB : i < ys.length := List.lt_length_right_of_zip hiZip
  rw [← hpEq]
  exact h i hiA hiB

private theorem zipWith_fst_congr_map_zip {α β γ δ ε : Type}
    {xs : List (α × β)} {ys : List (α × γ)} {zs : List δ}
    (g : α → δ → ε)
    (h : xs.map Prod.fst = ys.map Prod.fst) :
    List.zipWith (fun x z => g x.1 z) xs zs =
      (ys.zip zs).map (fun p => g p.1.1 p.2) := by
  have hl : xs.length = ys.length := by
    simpa using congrArg List.length h
  apply List.ext_getElem
  · simp [List.length_zipWith, List.length_zip, List.length_map, hl]
  · intro i hiL hiR
    have hiX : i < xs.length := by
      have hm : i < min xs.length zs.length := by
        simpa [List.length_zipWith] using hiL
      exact lt_of_lt_of_le hm (min_le_left _ _)
    have hiZ : i < zs.length := by
      have hm : i < min xs.length zs.length := by
        simpa [List.length_zipWith] using hiL
      exact lt_of_lt_of_le hm (min_le_right _ _)
    have hiY : i < ys.length := by
      rw [← hl]
      exact hiX
    have hLget : (List.zipWith (fun x z => g x.1 z) xs zs)[i]'hiL =
        g (xs[i]'hiX).1 (zs[i]'hiZ) := List.getElem_zipWith
    have hRget : ((ys.zip zs).map (fun p => g p.1.1 p.2))[i]'hiR =
        g (ys[i]'hiY).1 (zs[i]'hiZ) := by
      rw [List.getElem_map, List.getElem_zip]
    rw [hLget, hRget]
    have hxi : (xs[i]'hiX).1 = (ys[i]'hiY).1 := by
      have hmap := congrArg (fun l : List α => l[i]?) h
      rw [List.getElem?_map, List.getElem?_map,
        List.getElem?_eq_getElem hiX, List.getElem?_eq_getElem hiY] at hmap
      simpa only [Option.map_some, Option.some.injEq] using hmap
    rw [hxi]

private theorem tschemeApproxZeroOfWalk (tvs : Nat)
    (s : HolFiniteMapExact Nat InferT) (t : SemanticT) (u : InferT)
    (hw : tWfs s) (hfree : checkFreevars tvs [] t = true)
    (hwalk : tWalkstar s u = unconvertT t) :
    tschemeApproxModel tvs s (0, unconvertT t) (0, u) := by
  have hcheck : checkT tvs (fun _ => False) (unconvertT t) :=
    checkFreevarsToCheckT tvs t () hfree
  have hfix : tWalkstar s (unconvertT t) = unconvertT t :=
    tWalkstarNoVars tvs (unconvertT t) s ⟨hw, hcheck⟩
  refine ⟨[], rfl, ?_, ?_⟩
  · intro x hx
    simp at hx
  · intro inst hi
    have hnil : inst = [] := List.length_eq_zero_iff.mp hi
    subst hnil
    simp [inferDeBruijnSubstId.1, hfix, hwalk]

private theorem simpTenvInvC_single {α : Type} (s : HolFiniteMapExact Nat InferT)
    (tvs : Nat) (name : α) (ty : SemanticT) (u : InferT)
    (hfree : checkFreevars tvs [] ty = true)
    (hwalk : unconvertT ty = tWalkstar s u) :
    simpTenvInvC s tvs [(name, u)] [(name, ty)] := by
  classical
  unfold simpTenvInvC
  constructor
  · intro n t hlook
    have hmem := holALookup_member [(name, ty)] n t hlook
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hn : n = name := congrArg Prod.fst hmem
    have ht : t = ty := congrArg Prod.snd hmem
    subst n
    subst t
    refine ⟨hfree, u, ?_, hwalk⟩
    simp [holALookup]
  · intro n t' hlook
    have hmem := holALookup_member [(name, u)] n t' hlook
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hn : n = name := congrArg Prod.fst hmem
    subst n
    refine ⟨ty, ?_⟩
    simp [holALookup]

private theorem simpTenvInvC_of_zip {α : Type} (s : HolFiniteMapExact Nat InferT)
    (tvs : Nat) (bindings : List (α × SemanticT)) :
    ∀ (uvars : List InferT), bindings.length = uvars.length →
      (∀ entry ∈ bindings, checkFreevars tvs [] entry.2 = true) →
      (∀ p ∈ bindings.zip uvars, unconvertT p.1.2 = tWalkstar s p.2) →
      simpTenvInvC s tvs
        ((bindings.zip uvars).map (fun p => (p.1.1, p.2))) bindings := by
  intro uvars
  induction bindings generalizing uvars with
  | nil =>
    intro hlen _ _
    cases uvars with
    | nil => simp [simpTenvInvC, holALookup]
    | cons u us => simp at hlen
  | cons b bs ih =>
    intro hlen hfree hwalk
    rcases b with ⟨name, ty⟩
    cases uvars with
    | nil => simp at hlen
    | cons u us =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hfreeHead : checkFreevars tvs [] ty = true := hfree (name, ty) (by simp)
      have hwalkHead : unconvertT ty = tWalkstar s u := by
        have h := hwalk ((name, ty), u) (by simp)
        simpa using h
      have hsimHead := simpTenvInvC_single s tvs name ty u hfreeHead hwalkHead
      have hfreeTail : ∀ entry ∈ bs, checkFreevars tvs [] entry.2 = true := by
        intro entry he
        exact hfree entry (by simp [he])
      have hwalkTail : ∀ p ∈ bs.zip us, unconvertT p.1.2 = tWalkstar s p.2 := by
        intro p hp
        apply hwalk p
        simp only [List.zip_cons_cons, List.mem_cons]
        exact Or.inr hp
      have hsimTail := ih us hlen hfreeTail hwalkTail
      have hsimFinal := simpTenvInvCAppend s tvs
        ((bs.zip us).map (fun p => (p.1.1, p.2))) bs [(name, u)] [(name, ty)]
        ⟨hsimTail, hsimHead⟩
      simpa only [List.zip_cons_cons, List.map_cons, List.cons_append, List.nil_append]
        using hsimFinal

private theorem ienvOkFalseLt (ienv : Env) (n : Nat)
    (h : ienvOk (fun _ => False) ienv) :
    ienvOk (fun k => k < n) ienv := by
  rcases h with ⟨hval, hctor, habbrev⟩
  refine ⟨?_, hctor, habbrev⟩
  unfold ienvValOk nsAll at hval ⊢
  intro id entry found
  exact checkTMore5.1 entry.2 (fun _ => False) entry.1 (hval id entry found)
    (fun k => k < n) (fun _ hv => hv.elim)

/-- Same-module relation witness for the `InferState.subst` field. -/
private theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
      (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- Same-module existential witness for the final completion map `s`. -/
private theorem holFmapAsFiniteSupportExistentialWitness_inferFunsComplete_s
    (s : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup = s.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- Original `infer_funs_complete`: completion of mutually recursive function
inference with fresh unification variables, checked substitution and binding
environment conversion. The completion and walkstar models are equal to HOL's
definitions for well-formed substitutions only. This theorem has no `t_wfs`
premise, as in HOL; the runs start from `init_infer_state`, so the substitutions
involved are well formed as a consequence. Length note: HOL is 185 lines
from the Theorem line through QED (452-636). Lean is 556 lines including
private helpers and witnesses (about 3.0x), disclosed over 2x. -/
@[hol "cakeml/compiler/inference/proofs/type_eDetermScript.sml" "infer_funs_complete"
  (fmap_as_finite_support_relation := [InferState.subst])
  (fmap_as_finite_support_existentials := [s])]
theorem inferFunsComplete (ienv : Env) (tenv : TypeEnv)
    (bindings : List (MlString × SemanticT)) (tvs : Nat)
    (funs : List (VarN × VarN × AstHOL.Exp))
    (loc : LocErrInfo) (ss : InferState)
    (h : ienvOk (fun _ => False) ienv ∧ tenvOk tenv ∧
      envRelCompleteModel HolFiniteMapExact.holEmpty ienv tenv .empty ∧
      TypeFuns tenv (bindVarList 0 bindings (bindTvar tvs .empty)) funs bindings) :
    ∃ (funs_ts : List InferT) (st st' : InferState)
      (constr : List (InferT × InferT)),
      ∃ (s : HolFiniteMapExact Nat InferT),
      inferFunsModel loc
        (⟨nsAppend (alistToNs (List.zipWith
            (fun entry uvar => (entry.1, ((0 : Nat), uvar)))
            funs ((List.range funs.length).map InferT.uvar))) ienv.infV,
          ienv.infC, ienv.infT⟩ : Env)
        funs
        (⟨(initInferState ss).nextUvar + funs.length,
          (initInferState ss).subst, (initInferState ss).nextId⟩ : InferState) =
        (.success funs_ts, st) ∧
      st.nextUvar = st'.nextUvar ∧
      st.nextId = st'.nextId ∧
      pureAddConstraints st.subst
        (((List.range funs.length).map
            (fun n => InferT.uvar ((initInferState ss).nextUvar + n))).zip funs_ts)
        st'.subst ∧
      checkS 0 (fun k => k < st'.nextUvar) st'.subst ∧
      subCompletion tvs st'.nextUvar st'.subst constr s ∧
      s.domain = {k : Nat | k < st'.nextUvar} ∧
      bindings.map Prod.snd =
        funs_ts.map (fun x => convertT (tWalkstar s x)) := by
  rcases h with ⟨hiok, _htenvOk, hrel, htype⟩
  classical
  let tenvE : TenvValExp := bindVarList 0 bindings (bindTvar tvs .empty)
  have hnumTenvE : numTvs tenvE = tvs := by
    have hnumBindTvar : numTvs (bindTvar tvs (TenvValExp.empty)) = tvs := by
      simpa [numTvs] using (bindTvar_rewrites.2.1 tvs TenvValExp.empty)
    exact (Flapjack.TypeSysProps.numTvsBindVarList 0 bindings
      (bindTvar tvs .empty)).trans hnumBindTvar
  have hmapFst : funs.map Prod.fst = bindings.map Prod.fst :=
    Flapjack.TypeSysProps.typeFunsMapFst funs tenv tenvE bindings htype
  have hnodupFuns : (funs.map (fun p => p.1)).Nodup :=
    Flapjack.TypeSysProps.typeFunsDistinct tenv tenvE funs bindings htype
  have hlenFB : funs.length = bindings.length := by
    simpa using congrArg List.length hmapFst
  have hnodupBind : (bindings.map Prod.fst).Nodup := by
    rw [← hmapFst]
    exact hnodupFuns
  let st0 : InferState := initInferState ss
  let funTys : List SemanticT := bindings.map Prod.snd
  have hcheckFunTys : ∀ ty ∈ funTys, checkFreevars tvs [] ty = true := by
    intro ty hty
    rcases List.mem_map.mp hty with ⟨entry, hentry, rfl⟩
    rcases entry with ⟨name, sem⟩
    have hlookList : bindings.lookup name = some sem :=
      Flapjack.Misc.listLookupOfMemNodup bindings name sem hentry hnodupBind
    obtain ⟨_, _, htyEq, hfree⟩ :=
      Flapjack.TypeSysProps.typeFunsTfn tenv tenvE funs bindings sem name
        ⟨htype, hlookList⟩
    rw [hnumTenvE] at hfree
    rw [← htyEq] at hfree
    exact hfree
  have hExtGroundEmpty : ∀ uv, uv ∈
      (HolFiniteMapExact.holEmpty : HolFiniteMapExact Nat InferT).domain →
      checkT tvs (fun _ => False) (tWalkstar HolFiniteMapExact.holEmpty (.uvar uv)) := by
    intro uv huv
    simp [HolFiniteMapExact.holEmpty, HolFiniteMapExact.empty,
      HolFiniteMapExact.domain] at huv
  have hExtDomEmpty :
      (HolFiniteMapExact.holEmpty : HolFiniteMapExact Nat InferT).domain =
        {k : Nat | k < st0.nextUvar} := by
    ext k
    simp [st0, initInferState, HolFiniteMapExact.holEmpty, HolFiniteMapExact.empty,
      HolFiniteMapExact.domain]
  have hExt := extendMultiProps st0 [] HolFiniteMapExact.holEmpty funTys tvs
    ⟨tWfs_initInferState ss, tWfsEmpty, by simp [st0, initInferState, pureAddConstraints],
      hExtGroundEmpty, hcheckFunTys, hExtDomEmpty⟩
  · dsimp only at hExt
    rcases hExt with ⟨hExtPureHol_, hExtPureSt0_, hExtWfs_, hExtSubmapHol_,
      hExtSubmapSt0_, hExtDom_, hExtWalk_, hExtGround_⟩
    let tys : List Nat := (List.range funTys.length).map (fun i => st0.nextUvar + i)
    let targs : List InferT := funTys.map unconvertT
    let initConstraints : List (InferT × InferT) :=
      (tys.map InferT.uvar).zip targs
    let initSubst : HolFiniteMapExact Nat InferT :=
      HolFiniteMapExact.holEmpty.updateListEq (tys.zip targs)
    have hExtPureHol : pureAddConstraints HolFiniteMapExact.holEmpty
        initConstraints initSubst := by
      simpa only [initConstraints, initSubst, tys, targs] using hExtPureHol_
    have hExtWfs : tWfs initSubst := by
      simpa only [initSubst, tys, targs] using hExtWfs_
    have hExtSubmapHol : HolFiniteMapExact.holEmpty.submap initSubst := by
      simpa only [initSubst, tys, targs] using hExtSubmapHol_
    have hExtDom : initSubst.domain =
        {k : Nat | k < st0.nextUvar + funTys.length} := by
      simpa only [initSubst, tys, targs] using hExtDom_
    have hExtWalk : ∀ n : Nat, n < funTys.length →
        tWalkstar initSubst (.uvar (st0.nextUvar + n)) = holEl n targs := by
      intro n hn
      simpa only [initSubst, tys, targs] using hExtWalk_ n hn
    have hExtGround : ∀ uv : Nat, uv ∈ initSubst.domain →
        checkT tvs (fun _ => False) (tWalkstar initSubst (.uvar uv)) := by
      intro uv huv
      simpa only [initSubst, tys, targs] using hExtGround_ uv huv
    let st1 : InferState :=
      { st0 with nextUvar := st0.nextUvar + funs.length }
    have hfunTysLen : funTys.length = funs.length := by
      simp only [funTys, List.length_map]
      exact hlenFB.symm
    have hdomInit : initSubst.domain = {k : Nat | k < st1.nextUvar} := by
      rw [hExtDom]
      change {k : Nat | k < st0.nextUvar + funTys.length} =
        {k : Nat | k < st0.nextUvar + funs.length}
      rw [hfunTysLen]
    have hwSt1 : tWfs st1.subst := by
      simpa [st1, st0] using tWfs_initInferState ss
    have hdomSt1 : st1.subst.domain ⊆ {k : Nat | k < st1.nextUvar} := by
      intro k hk
      have hk' : k ∈ st1.subst.domain := hk
      simp [st1, st0, initInferState, HolFiniteMapExact.holEmpty,
        HolFiniteMapExact.empty, HolFiniteMapExact.domain] at hk'
    have hsubStInit0 : subCompletion tvs st1.nextUvar st1.subst
        initConstraints initSubst := by
      refine ⟨?_, ?_, ?_⟩
      · simpa [st1, st0, initInferState] using hExtPureHol
      · intro k hk
        have hmem : k ∈ initSubst.domain := by
          rw [hdomInit]
          exact hk
        simpa [HolFiniteMapExact.domain] using hmem
      · intro uv huv
        exact hExtGround uv (by simpa [HolFiniteMapExact.domain] using huv)
    have hsubStInit : subCompletion (numTvs tenvE) st1.nextUvar st1.subst
        initConstraints initSubst := by
      rwa [hnumTenvE]
    let uvars : List InferT :=
      (List.range funs.length).map (fun n => InferT.uvar (st0.nextUvar + n))
    let mappedNew : List (MlString × (Nat × InferT)) :=
      List.zipWith (fun entry uvar => (entry.1, ((0 : Nat), uvar))) funs uvars
    let newBindings : List (MlString × InferT) :=
      (bindings.zip uvars).map (fun p => (p.1.1, p.2))
    let envFull : Env :=
      { ienv with infV := nsAppend (alistToNs mappedNew) ienv.infV }
    have hlenUV : uvars.length = bindings.length := by
      simp only [uvars, List.length_map, List.length_range]
      exact hlenFB
    have hmappedNewEq : mappedNew =
        newBindings.map (fun entry => (entry.1, ((0 : Nat), entry.2))) := by
      simp only [mappedNew, newBindings, List.map_map, Function.comp_def]
      rw [zipWith_fst_congr_map_zip
        (g := fun name uvar => (name, ((0 : Nat), uvar))) hmapFst]
    have hfreeBind : ∀ entry ∈ bindings, checkFreevars tvs [] entry.2 = true := by
      intro entry hentry
      rcases entry with ⟨name, sem⟩
      have hlookList : bindings.lookup name = some sem :=
        Flapjack.Misc.listLookupOfMemNodup bindings name sem hentry hnodupBind
      obtain ⟨_, _, htyEq, hfree⟩ :=
        Flapjack.TypeSysProps.typeFunsTfn tenv tenvE funs bindings sem name
          ⟨htype, hlookList⟩
      rw [hnumTenvE] at hfree
      rw [← htyEq] at hfree
      exact hfree
    have hwalkZip : ∀ p ∈ bindings.zip uvars,
        unconvertT p.1.2 = tWalkstar initSubst p.2 := by
      apply forall_mem_zip_local
      intro i hiB hiU
      have hiFun : i < funs.length := by
        have hlen : bindings.length = funs.length := hlenFB.symm
        omega
      have hiArgs : i < funTys.length := by simp [funTys, hiB]
      have hgetUV : uvars[i]'hiU = InferT.uvar (st0.nextUvar + i) := by
        simp [uvars, List.getElem_map, List.getElem_range]
      have hhol : holEl i targs = unconvertT (bindings[i]'hiB).2 := by
        rw [holEl_eq_getElem i targs (by simp [targs, hiArgs])]
        simp [targs, funTys, List.getElem_map]
      have hwalk : tWalkstar initSubst (uvars[i]'hiU) =
          unconvertT (bindings[i]'hiB).2 := by
        rw [hgetUV]
        have hExtWi := hExtWalk i hiArgs
        rw [hExtWi, hhol]
      exact hwalk.symm
    have hlenBindUV : bindings.length = uvars.length := hlenUV.symm
    have hsimpTenv : simpTenvInvC initSubst tvs newBindings bindings := by
      simpa only [newBindings] using simpTenvInvC_of_zip initSubst tvs bindings
        uvars hlenBindUV hfreeBind hwalkZip
    have hcompatHolInit :
        tCompat (HolFiniteMapExact.holEmpty : HolFiniteMapExact Nat InferT) initSubst :=
      submapTCompat initSubst (HolFiniteMapExact.holEmpty : HolFiniteMapExact Nat InferT)
        ⟨hExtWfs, hExtSubmapHol⟩
    have hdomEmpty :
        (HolFiniteMapExact.holEmpty : HolFiniteMapExact Nat InferT).domain ⊆
          initSubst.domain := by
      intro k hk
      simp [HolFiniteMapExact.holEmpty, HolFiniteMapExact.empty,
        HolFiniteMapExact.domain] at hk
    have hrelTvar : envRelCompleteModel
        (HolFiniteMapExact.holEmpty : HolFiniteMapExact Nat InferT) ienv tenv
        (bindTvar tvs .empty) :=
      Flapjack.Compiler.Inference.InferSound.envRelCompleteBind ienv tenv tvs hrel
    have hrelAmbient := envRelCompleteBindList initSubst
      (HolFiniteMapExact.holEmpty : HolFiniteMapExact Nat InferT)
      tvs ienv tenv (bindTvar tvs .empty) bindings newBindings hrelTvar
      hcompatHolInit hdomEmpty hsimpTenv
    have hrelEnv : envRelCompleteModel initSubst envFull tenv tenvE := by
      simpa only [envFull, hmappedNewEq, tenvE] using hrelAmbient
    have hienvStInit : ienvOk (fun k => k < st1.nextUvar) ienv :=
      ienvOkFalseLt ienv st1.nextUvar hiok
    have huvarsChecked : ∀ y ∈ uvars,
        checkT 0 (fun k => k < st1.nextUvar) y := by
      intro y hy
      simp only [uvars, List.mem_map, List.mem_range] at hy
      rcases hy with ⟨i, hi, rfl⟩
      rw [checkT_uvar]
      change st0.nextUvar + i < st0.nextUvar + funs.length
      omega
    have hValFull := ienvValOk_appendZipWith
      (fun k => k < st1.nextUvar) funs uvars ienv.infV
      ⟨hienvStInit.1, huvarsChecked⟩
    have hienvEnvFull : ienvOk (fun k => k < st1.nextUvar) envFull := by
      refine ⟨?_, hienvStInit.2.1, hienvStInit.2.2⟩
      simpa only [envFull, mappedNew] using hValFull
    have hmappedStmt : mappedNew =
        List.zipWith (fun entry uvar => (entry.1, ((0 : Nat), uvar)))
          funs ((List.range funs.length).map InferT.uvar) := by
      simp [mappedNew, uvars, st0, initInferState]
    obtain ⟨funsTs, stR, s0, cs2, hrunFuns, hsubR, hdomStR, hdomS0,
        hcompatInitS0, hEqBind⟩ :=
      inferEComplete.2.2 tenv tenvE funs bindings htype loc initSubst envFull
        st1 initConstraints
        ⟨hienvEnvFull, hwSt1, hdomSt1, hsubStInit, hdomInit, hrelEnv⟩
    have hsubR' : subCompletion tvs stR.nextUvar stR.subst cs2 s0 := by
      simpa only [hnumTenvE] using hsubR
    have hwStR : tWfs stR.subst :=
      inferExpWfs.2.2.2 loc envFull funs st1 stR funsTs ⟨hrunFuns, hwSt1⟩
    have hlenFunsTs : funs.length = funsTs.length :=
      inferFunsLength loc envFull funs funsTs st1 stR hrunFuns
    have hcheckFuns0 : ∀ ty ∈ funsTs,
        checkT 0 (fun k => k < stR.nextUvar) ty :=
      inferExpCheckT.2.2.2 loc envFull funs st1 stR funsTs
        ⟨hrunFuns, hienvEnvFull.1⟩
    have hwS0 : tWfs s0 := hcompatInitS0.2.1
    have hgroundS0 : ∀ uv, uv ∈ s0.domain →
        checkT tvs (fun _ => False) (tWalkstar s0 (.uvar uv)) := by
      intro uv huv
      have hp := hsubR'
      unfold subCompletion at hp
      rcases hp with ⟨_, _, hcheck⟩
      exact hcheck uv (by simpa [HolFiniteMapExact.domain] using huv)
    let ls : List (InferT × InferT) :=
      ((List.range funs.length).map
        (fun n => InferT.uvar ((initInferState ss).nextUvar + n))).zip funsTs
    have hwalkAdd : ∀ p ∈ ls, tWalkstar s0 p.1 = tWalkstar s0 p.2 := by
      apply forall_mem_zip_local
      intro i hiU hiT
      have hiFun : i < funs.length := by
        have h := hiU
        simp only [List.length_map, List.length_range] at h
        exact h
      have hiBind : i < bindings.length := by
        rw [← hlenFB]
        exact hiFun
      have hiFunTys : i < funTys.length := by simp [funTys, hiBind]
      have hiArgs : i < targs.length := by simp [targs, hiFunTys]
      have hgetP1 : ((List.range funs.length).map
          (fun n => InferT.uvar ((initInferState ss).nextUvar + n)))[i]'hiU =
          InferT.uvar (st0.nextUvar + i) := by
        simp [st0, initInferState, List.getElem_map, List.getElem_range]
      have hiTs : i < funsTs.length := by
        rw [← hlenFunsTs]
        exact hiFun
      have hbindGet := congrArg (fun l => l[i]?) hEqBind
      rw [List.getElem?_map, List.getElem?_map,
        List.getElem?_eq_getElem hiBind, List.getElem?_eq_getElem hiTs] at hbindGet
      have hbindAt : (bindings[i]'hiBind).2 =
          convertT (tWalkstar s0 (funsTs[i]'hiTs)) := by
        simpa only [Option.map_some, Option.some.injEq] using hbindGet
      have hcheckTi := hcheckFuns0 (funsTs[i]'hiTs) (List.getElem_mem hiTs)
      have hcheckTvs := by
        simpa using checkTMore2.1 (funsTs[i]'hiTs) 0
          (fun k => k < stR.nextUvar) hcheckTi tvs
      have hcheckDom : checkT tvs (fun k => k ∈ s0.domain) (funsTs[i]'hiTs) := by
        refine checkTMore5.1 (funsTs[i]'hiTs) (fun k => k < stR.nextUvar) tvs
          hcheckTvs (fun k => k ∈ s0.domain) ?_
        intro k hk
        rw [hdomS0]
        exact hk
      have hclosedW : checkT tvs (fun _ => False)
          (tWalkstar s0 (funsTs[i]'hiTs)) :=
        checkTWalkstar.1 (funsTs[i]'hiTs) tvs s0
          ⟨hwS0, hcheckDom, hgroundS0⟩
      have hconvUnconv : unconvertT (convertT (tWalkstar s0 (funsTs[i]'hiTs))) =
          tWalkstar s0 (funsTs[i]'hiTs) :=
        checkTEmptyUnconvertConvertId (tWalkstar s0 (funsTs[i]'hiTs)) tvs hclosedW
      have hholGet : holEl i targs = unconvertT (bindings[i]'hiBind).2 := by
        rw [holEl_eq_getElem i targs hiArgs]
        simp [targs, funTys, List.getElem_map]
      have hwalkInit : tWalkstar initSubst (InferT.uvar (st0.nextUvar + i)) =
          tWalkstar s0 (funsTs[i]'hiTs) := by
        calc
          tWalkstar initSubst (InferT.uvar (st0.nextUvar + i)) =
              holEl i targs := hExtWalk i hiFunTys
          _ = unconvertT (bindings[i]'hiBind).2 := hholGet
          _ = unconvertT (convertT (tWalkstar s0 (funsTs[i]'hiTs))) := by rw [hbindAt]
          _ = tWalkstar s0 (funsTs[i]'hiTs) := hconvUnconv
      have hcompatUvar := hcompatInitS0.2.2 (InferT.uvar (st0.nextUvar + i))
      rw [hwalkInit] at hcompatUvar
      rw [tWalkstarIdempotent s0 hwS0 (funsTs[i]'hiTs)] at hcompatUvar
      rw [hgetP1]
      exact hcompatUvar.symm
    have hsubRParts := hsubR'
    unfold subCompletion at hsubRParts
    rcases hsubRParts with ⟨hpureR, _, _hcheckR⟩
    have hignore : pureAddConstraints s0 ls s0 :=
      pureAddConstraintsIgnore s0 ls ⟨hwS0, hwalkAdd⟩
    have hcombined : pureAddConstraints stR.subst (cs2 ++ ls) s0 :=
      (pureAddConstraintsAppend stR.subst cs2 s0 ls).2
        ⟨s0, hpureR, hignore⟩
    obtain ⟨si, hswapPure, hcompatSiS0, hcompatS0Si⟩ :=
      pureAddConstraintsSwap stR.subst cs2 ls s0 ⟨hwStR, hcombined⟩
    obtain ⟨mid, hmidPure, hmidCs2SiPure⟩ :=
      (pureAddConstraintsAppend stR.subst ls si cs2).1 hswapPure
    have hcheckS_st1 : checkS 0 (fun k => k < st1.nextUvar) st1.subst := by
      intro uv hlook
      simp [st1, st0, initInferState, HolFiniteMapExact.holEmpty,
        HolFiniteMapExact.empty] at hlook
    have hcheckS_stR : checkS 0 (fun k => k < stR.nextUvar) stR.subst :=
      inferExpCheckS.2.2.2 loc envFull funs st1 stR funsTs 0
        ⟨hrunFuns, hwSt1, hienvEnvFull, hcheckS_st1⟩
    have hleInitRun : st1.nextUvar ≤ stR.nextUvar :=
      inferExpNextUvarMono.2.2.2 loc envFull funs st1 stR funsTs hrunFuns
    have hlenLeNext : funs.length ≤ stR.nextUvar := by
      have := hleInitRun
      change st1.nextUvar ≤ stR.nextUvar at this
      have hst1 : st1.nextUvar = funs.length := by
        simp [st1, st0, initInferState]
      simpa [hst1] using this
    have everyLs : ∀ p ∈ ls,
        checkT 0 (fun k => k < stR.nextUvar) p.1 ∧
          checkT 0 (fun k => k < stR.nextUvar) p.2 := by
      apply forall_mem_zip_local
      intro i hiU hiT
      constructor
      · have hget : ((List.range funs.length).map
            (fun n => InferT.uvar ((initInferState ss).nextUvar + n)))[i]'hiU =
            InferT.uvar (st0.nextUvar + i) := by
          simp [st0, initInferState, List.getElem_map, List.getElem_range]
        rw [hget, checkT_uvar]
        have hiLen : i < funs.length := by
          simpa using hiU
        have hiLt : i < stR.nextUvar := lt_of_lt_of_le hiLen hlenLeNext
        have hst0 : st0.nextUvar = 0 := rfl
        omega
      · exact hcheckFuns0 (funsTs[i]'hiT) (List.getElem_mem hiT)
    have hcheckS_mid : checkS 0 (fun k => k < stR.nextUvar) mid :=
      pureAddConstraintsCheckS stR.subst 0 stR.nextUvar ls mid
        ⟨hmidPure, hwStR, everyLs, hcheckS_stR⟩
    have hbi := tCompatBiGround s0 tvs si
      ⟨hgroundS0, hcompatS0Si, hcompatSiS0⟩
    have hcovSi : ∀ k, k < stR.nextUvar → si.lookup k ≠ none := by
      intro k hk
      have hmemS0 : k ∈ s0.domain := by
        rw [hdomS0]
        exact hk
      have hmemSi : k ∈ si.domain := by
        rw [← hbi.2.1]
        exact hmemS0
      exact hmemSi
    have hcheckSi : ∀ uv, si.lookup uv ≠ none →
        checkT tvs (fun _ => False) (tWalkstar si (.uvar uv)) := by
      intro uv huv
      exact hbi.1 uv huv
    have hsubFinal : subCompletion tvs stR.nextUvar mid cs2 si :=
      ⟨hmidCs2SiPure, hcovSi, hcheckSi⟩
    have hdomSi : si.domain = {k : Nat | k < stR.nextUvar} := by
      rw [← hbi.2.1]
      exact hdomS0
    have hEqSi : bindings.map Prod.snd =
        funsTs.map (fun x => convertT (tWalkstar si x)) := by
      rw [hEqBind]
      apply List.map_congr_left
      intro x _
      rw [hbi.2.2.1 x]
    let stFinal : InferState := { stR with subst := mid }
    refine ⟨funsTs, stR, stFinal, cs2, si, ?_⟩
    refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [stFinal, envFull, mappedNew, hmappedStmt, st1, st0] using hrunFuns
    · simpa only [stFinal] using hmidPure
    · simpa only [stFinal] using hcheckS_mid
    · simpa only [stFinal] using hsubFinal
    · simpa only [stFinal] using hdomSi
    · simpa only [stFinal] using hEqSi

end Flapjack.Compiler.Inference.TypeEDeterm
