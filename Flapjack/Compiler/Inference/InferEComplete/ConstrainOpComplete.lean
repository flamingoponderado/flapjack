module

public import Flapjack.Compiler.Inference.InferEComplete
public import Flapjack.Compiler.Inference.InferEComplete.PureConstraints
public import Flapjack.Compiler.Inference.InferEComplete.UnifyIgnore
public import Flapjack.Compiler.Inference.InferEComplete.Extend
public import Flapjack.Compiler.Inference.Infer.Constraint
public import Flapjack.Compiler.Inference.Infer.Operations
public import Flapjack.Compiler.Inference.Infer.Primitive
public import Flapjack.Compiler.Inference.InferProps.CheckVars
public import Flapjack.Compiler.Inference.InferProps.Success
public import Flapjack.Compiler.Inference.InferProps.VwalkCheck
public import Flapjack.Compiler.Inference.Unify
public import Flapjack.HOL.Unification.UnifDef
public import Flapjack.FiniteMap.Exact.Submap
public import Flapjack.Compiler.Inference.InferEComplete.ConstrainOpCompleteAux

@[expose] public section

/-! Completeness of primitive-operator constraints: the simple-constraint helper
and `constrain_op_complete`. -/
namespace Flapjack.Compiler.Inference.InferEComplete
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Primitive
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.Unify
  Flapjack.Compiler.Inference.EnvRel
  Flapjack.HOL.Unification
  Flapjack.Misc.Location
  Flapjack.Basis.Pure.MlString
  Flapjack.Translator.Monadic.MonadBase

namespace ConstrainOpCompleteWitness

/-- Same-module relation witness for the `InferState.subst` field. -/
private theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- Same-module existential witness for the result map `s0` (HOL `s'`). -/
private theorem holFmapAsFiniteSupportExistentialWitness_constrainOpComplete_s0
    (s0 : HolFiniteMapExact Nat InferT) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup = s0.lookup ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 := by
  cases s0
  exact ⟨rfl, rfl, rfl⟩

end ConstrainOpCompleteWitness

private theorem simpleHelperFacts {op : Op} {args : List InferT} {res : InferT}
    (hsimple : Core.opSimpleConstraints op = (true, args, res))
    (n : Nat) (st : InferState) (constraints : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT) (ts : List SemanticT)
    (t : SemanticT) (ts' : List InferT)
    (hp : subCompletion n st.nextUvar st.subst constraints s ∧
      typeOp op ts t ∧
      ts'.map (fun x => convertT (tWalkstar s x)) = ts ∧
      st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
      s.domain = {k : Nat | k < st.nextUvar} ∧
      tWfs st.subst ∧
      (∀ x ∈ ts'.map (tWalkstar s), checkT n (fun _ => False) x) ∧
      checkFreevars n [] t = true) :
    t = convertT (tWalkstar s res) ∧
      pureAddConstraints s (ts'.zip args) s ∧
      ∀ (l : LocErrInfo) (st' : InferState),
        st'.nextUvar = st.nextUvar ∧
        st'.nextId = st.nextId ∧
        pureAddConstraints st.subst (ts'.zip args) st'.subst →
        constrainOpModel l op ts' st =
          ((.success res : Exc InferT (Option Locs × MlString)), st') := by
  rcases hp with ⟨hsub, hop, hmap, _hdomSt, _hdomS, hwSt, hcheckTs, _hfreeT⟩
  have hspec := simpleTypeOpSpec hsimple hop
  have hargsCheck := fun x hx => simpleArgsCheck hsimple n x hx
  have hwS : tWfs s := subCompletionWfs n st.nextUvar st.subst constraints s
    ⟨hwSt, hsub⟩
  have hlen : ts'.length = args.length := by
    have h1 := congrArg List.length hmap
    have h2 := congrArg List.length hspec.1
    simp only [List.length_map] at h1 h2
    omega
  have hcheck' : ∀ x ∈ ts', checkT n (fun _ => False) (tWalkstar s x) := by
    intro x hx
    exact hcheckTs (tWalkstar s x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hwalk := zipWalkstarEq (s := s) (n := n) (hw := hwS)
    (xs := ts') (ys := args) (by rw [hmap, hspec.1]) hcheck' hargsCheck
  have hpure : pureAddConstraints s (ts'.zip args) s :=
    pureAddConstraintsIgnore s (ts'.zip args) ⟨hwS, hwalk⟩
  have hresCheck := simpleResCheck hsimple n
  have hresFixed : tWalkstar s res = res :=
    tWalkstarNoVars n res s ⟨hwS, hresCheck⟩
  refine ⟨?_, hpure, ?_⟩
  · rw [hresFixed]
    exact hspec.2
  · intro l st' hst'
    rcases hst' with ⟨hnu, hni, hpureSt'⟩
    simp [constrainOpModel, hsimple, hlen] at ⊢
    rw [ignoreBindSuccess]
    refine ⟨(), st', ?_, ?_⟩
    · rw [addConstraintsSuccess]
      refine ⟨hlen, rfl, hnu.symm, hni.symm, ?_⟩
      simpa using hpureSt'
    · rw [retSuccess]
      exact ⟨rfl, rfl⟩

/-- Original `constrain_op_complete_simple_helper`: when the primitive
operator has simple constraints and the given types satisfy the declarative
operator typing, some normalized result type `t'` and ignored constraint list
make every same-counter completion of `st.subst` witness a successful
`constrain_op`.  HOL's outer existential `st'` is shadowed by the inner
universal `st'` and unused, so it is omitted.  The substitution and walkstar
models are equal to HOL's definitions for well-formed substitutions only;
outside t_wfs HOL leaves t_unify/t_walkstar unspecified and Lean makes a
choice.  Length note: HOL is 43 lines from the Theorem line through QED
(846-888); the Lean theorem is 36 lines plus the private helper
`simpleHelperFacts` (54 lines) and the check lemmas it uses in
ConstrainOpCompleteAux.lean (137 lines), 227 lines including helpers, about
5.3x HOL's 43 lines (disclosed over 2x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "constrain_op_complete_simple_helper"
  (fmap_as_finite_support_relation := [InferState.subst, s])]
theorem constrainOpCompleteSimpleHelper (n : Nat)
    (st : InferState) (constraints : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT) (op : Op) (ts : List SemanticT)
    (t : SemanticT) (ts' : List InferT)
    (hp : subCompletion n st.nextUvar st.subst constraints s ∧
      typeOp op ts t ∧
      ts'.map (fun x => convertT (tWalkstar s x)) = ts ∧
      (Core.opSimpleConstraints op).1 = true ∧
      st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
      s.domain = {k : Nat | k < st.nextUvar} ∧
      tWfs st.subst ∧
      (∀ x ∈ ts'.map (tWalkstar s), checkT n (fun _ => False) x) ∧
      checkFreevars n [] t = true) :
    ∃ (xs : List (InferT × InferT)) (t' : InferT),
      t = convertT (tWalkstar s t') ∧
      pureAddConstraints s xs s ∧
      ∀ (l : LocErrInfo) (st' : InferState),
        st'.nextUvar = st.nextUvar ∧
        st'.nextId = st.nextId ∧
        pureAddConstraints st.subst xs st'.subst →
        constrainOpModel l op ts' st =
          ((.success t' : Exc InferT (Option Locs × MlString)), st') := by
  rcases hp with ⟨hsub, hop, hmap, hsimpleT, hdomSt, hdomS, hwSt,
    hcheckTs, hfreeT⟩
  have hpair : ∃ args res, Core.opSimpleConstraints op = (true, args, res) := by
    cases hq : Core.opSimpleConstraints op with
    | mk simple rest =>
      cases rest with
      | mk a r =>
        cases simple with
        | false => simp [hq] at hsimpleT
        | true => exact ⟨a, r, rfl⟩
  obtain ⟨args, res, hsimple⟩ := hpair
  obtain ⟨ht, hpure, hrun⟩ := simpleHelperFacts hsimple n st constraints s ts t ts'
    ⟨hsub, hop, hmap, hdomSt, hdomS, hwSt, hcheckTs, hfreeT⟩
  exact ⟨ts'.zip args, res, ht, hpure, hrun⟩

private theorem finishConstrainOpComplete
    (n : Nat) (op : Op) (ts : List SemanticT) (t : SemanticT)
    (st : InferState) (constraints : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT) (ts' : List InferT) (l : LocErrInfo)
    (hpre : typeOp op ts t ∧
      subCompletion n st.nextUvar st.subst constraints s ∧
      st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
      s.domain = {k : Nat | k < st.nextUvar} ∧
      tWfs st.subst ∧
      ts'.map (fun x => convertT (tWalkstar s x)) = ts ∧
      (∀ x ∈ ts'.map (tWalkstar s), checkT n (fun _ => False) x) ∧
      checkFreevars n [] t = true)
    (t' : InferT) (st' : InferState) (xs : List (InferT × InferT))
    (sBase : HolFiniteMapExact Nat InferT)
    (constraintsBase : List (InferT × InferT))
    (hrun : constrainOpModel l op ts' st =
      ((.success t' : Exc InferT (Option Locs × MlString)), st'))
    (hpureBase : pureAddConstraints st.subst constraintsBase sBase)
    (hpureOp : pureAddConstraints st.subst xs st'.subst)
    (hBaseIgnored : pureAddConstraints sBase xs sBase)
    (hdomBase : sBase.domain = {k : Nat | k < st'.nextUvar})
    (hgroundBase : ∀ uv : Nat, uv ∈ sBase.domain →
      checkT n (fun _ => False) (tWalkstar sBase (.uvar uv)))
    (hcompatBase : tCompat s sBase)
    (htBase : t = convertT (tWalkstar sBase t')) :
    ∃ (t' : InferT) (st' : InferState)
      (s' : HolFiniteMapExact Nat InferT)
      (constraints' : List (InferT × InferT)),
      constrainOpModel l op ts' st =
          ((.success t' : Exc InferT (Option Locs × MlString)), st') ∧
        subCompletion n st'.nextUvar st'.subst constraints' s' ∧
        tCompat s s' ∧
        st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
        s'.domain = {k : Nat | k < st'.nextUvar} ∧
        t = convertT (tWalkstar s' t') := by
  rcases hpre with ⟨_hop, hsub, hdomSt, hdomS, hwSt, _hmap, _hcheckTs, _hfreeT⟩
  have hcombined : pureAddConstraints st.subst (constraintsBase ++ xs) sBase :=
    (pureAddConstraintsAppend st.subst constraintsBase sBase xs).mpr
      ⟨sBase, hpureBase, hBaseIgnored⟩
  obtain ⟨si, hpureSwapped, hcompatSiBase, hcompatBaseSi⟩ :=
    pureAddConstraintsSwap st.subst constraintsBase xs sBase ⟨hwSt, hcombined⟩
  rcases (pureAddConstraintsAppend st.subst xs si constraintsBase).mp hpureSwapped with
    ⟨mid, hmidXs, hmidConstraints⟩
  have hmidEq : mid = st'.subst :=
    pureAddConstraintsFunctional xs st.subst mid st'.subst
      ⟨hwSt, hmidXs, hpureOp⟩
  rw [hmidEq] at hmidConstraints
  have hbi := tCompatBiGround sBase n si
    ⟨hgroundBase, hcompatBaseSi, hcompatSiBase⟩
  have hsubSi : subCompletion n st'.nextUvar st'.subst constraintsBase si := by
    refine ⟨hmidConstraints, ?_, ?_⟩
    · intro k hk
      have hkBase : k ∈ sBase.domain := by
        rw [hdomBase]
        exact hk
      have hkSi : k ∈ si.domain := by
        rw [← hbi.2.1]
        exact hkBase
      exact hkSi
    · intro uv huv
      exact hbi.1 uv huv
  have hcompatSsi : tCompat s si :=
    tCompatTrans s sBase si ⟨hcompatBase, hcompatBaseSi⟩
  have hdomSi : si.domain = {k : Nat | k < st'.nextUvar} := by
    rw [← hbi.2.1]
    exact hdomBase
  have hwSt' : tWfs st'.subst :=
    pureAddConstraintsWfs st.subst xs st'.subst ⟨hpureOp, hwSt⟩
  have hsubmap : st'.subst.submap si :=
    (pureAddConstraintsSuccess st'.subst constraintsBase si
      ⟨hwSt', hmidConstraints⟩).1
  refine ⟨t', st', si, constraintsBase, hrun, hsubSi, hcompatSsi,
    ?_, ?_, ?_⟩
  · intro x hx
    have hxSi := HolFiniteMapExact.submapFdomSubset st'.subst si hsubmap hx
    rw [hdomSi] at hxSi
    exact hxSi
  · rw [← hbi.2.1]
    exact hdomBase
  · rw [htBase]
    exact congrArg convertT (hbi.2.2.1 t')

private theorem tWalkstarUvarLookupSome
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (v : Nat) (t : InferT) (hlook : s.lookup v = some t) :
    tWalkstar s (.uvar v) = tWalkstar s t := by
  cases t with
  | varDb k =>
    rw [walkstarEqn s hw (.uvar v), tWalkEqn.1, tVwalkEq s hw v, hlook]
    rw [walkstarEqn s hw (.varDb k), tWalkEqn.2.2]
  | app ts tc =>
    rw [walkstarEqn s hw (.uvar v), tWalkEqn.1, tVwalkEq s hw v, hlook]
    rw [walkstarEqn s hw (.app ts tc), tWalkEqn.2.1]
  | uvar u =>
    rw [walkstarEqn s hw (.uvar v), tWalkEqn.1, tVwalkEq s hw v, hlook]
    rw [walkstarEqn s hw (.uvar u), tWalkEqn.1]

private theorem updateListEq_single (s : HolFiniteMapExact Nat InferT)
    (k : Nat) (v : InferT) :
    s.updateListEq [(k, v)] = s.updateEq (k, v) := by
  apply HolFiniteMapExact.ext_lookup
  intro x
  simp [HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.lookup_updateEq,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL]

private theorem tWfs_freshExtend (s : HolFiniteMapExact Nat InferT)
    (n : Nat) (hw : tWfs s) (fresh : Nat) (u : SemanticT)
    (hu : checkFreevars n [] u = true) :
    tWfs (s.updateListEq [(fresh, unconvertT u)]) := by
  rw [updateListEq_single]
  have hcheck := checkFreevarsToCheckT n u () hu
  exact extendTVRWF n (unconvertT u) s fresh ⟨hcheck, hw⟩

private theorem freshExtend_submap (s : HolFiniteMapExact Nat InferT)
    (fresh : Nat) (v : InferT) (hnone : s.lookup fresh = none) :
    s.submap (s.updateListEq [(fresh, v)]) := by
  rw [updateListEq_single]
  intro key value found
  by_cases hk : key = fresh
  · subst hk
    rw [hnone] at found
    cases found
  · simpa [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL, hk] using found

private theorem freshExtend_domain (s : HolFiniteMapExact Nat InferT)
    (next : Nat) (v : InferT) (hdom : s.domain = {k : Nat | k < next}) :
    (s.updateListEq [(next, v)]).domain = {k : Nat | k < next + 1} := by
  rw [updateListEq_single]
  have h := fdomExtend s next v hdom
  simpa using h

private theorem freshExtend_lookup (s : HolFiniteMapExact Nat InferT)
    (fresh : Nat) (v : InferT) :
    (s.updateListEq [(fresh, v)]).lookup fresh = some v := by
  rw [updateListEq_single]
  simp [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL]

private theorem tWalkstar_freshExtend
    (s : HolFiniteMapExact Nat InferT) (n fresh : Nat) (u : SemanticT)
    (hw : tWfs s) (hu : checkFreevars n [] u = true) :
    tWalkstar (s.updateListEq [(fresh, unconvertT u)]) (.uvar fresh) =
      unconvertT u := by
  let sBase := s.updateListEq [(fresh, unconvertT u)]
  have hws : tWfs sBase := by
    dsimp [sBase]
    exact tWfs_freshExtend s n hw fresh u hu
  have hlook : sBase.lookup fresh = some (unconvertT u) := by
    dsimp [sBase]
    exact freshExtend_lookup s fresh (unconvertT u)
  rw [tWalkstarUvarLookupSome sBase hws fresh (unconvertT u) hlook]
  exact tWalkstarNoVars n (unconvertT u) sBase
    ⟨hws, checkFreevarsToCheckT n u () hu⟩

private theorem tWalkstar_fresh_component
    (s sBase : HolFiniteMapExact Nat InferT) (n : Nat)
    (hw : tWfs sBase) (hsub : s.submap sBase) (x : InferT)
    (hcheck : checkT n (fun _ => False) (tWalkstar s x)) :
    tWalkstar sBase x = tWalkstar s x := by
  have hstep := tWalkstarSubmap s sBase x ⟨hsub, hw⟩
  have hfixed := tWalkstarNoVars n (tWalkstar s x) sBase ⟨hw, hcheck⟩
  rw [hstep, hfixed]

private theorem freshFacts (s : HolFiniteMapExact Nat InferT)
    (n next : Nat) (u : SemanticT)
    (hw : tWfs s) (hdomS : s.domain = {k : Nat | k < next})
    (hu : checkFreevars n [] u = true) :
    s.lookup next = none ∧
      tWfs (s.updateListEq [(next, unconvertT u)]) ∧
      s.submap (s.updateListEq [(next, unconvertT u)]) ∧
      tWalkstar (s.updateListEq [(next, unconvertT u)]) (.uvar next) =
        unconvertT u ∧
      (s.updateListEq [(next, unconvertT u)]).domain =
        {k : Nat | k < next + 1} := by
  have hfreshNotDom : next ∉ s.domain := by
    rw [hdomS]
    simp
  have hnone : s.lookup next = none := by
    cases hs : s.lookup next with
    | none => rfl
    | some v =>
      have hmem : next ∈ s.domain := by
        change s.lookup next ≠ none
        rw [hs]
        simp
      exact absurd hmem hfreshNotDom
  refine ⟨hnone, ?_, ?_, ?_, ?_⟩
  · exact tWfs_freshExtend s n hw next u hu
  · exact freshExtend_submap s next (unconvertT u) hnone
  · exact tWalkstar_freshExtend s n next u hw hu
  · exact freshExtend_domain s next (unconvertT u) hdomS

private theorem finishNoFreshList
    (n : Nat) (op : Op) (ts : List SemanticT) (t : SemanticT)
    (st : InferState) (constraints : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT) (ts' : List InferT) (l : LocErrInfo)
    (hpre : typeOp op ts t ∧
      subCompletion n st.nextUvar st.subst constraints s ∧
      st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
      s.domain = {k : Nat | k < st.nextUvar} ∧
      tWfs st.subst ∧
      ts'.map (fun x => convertT (tWalkstar s x)) = ts ∧
      (∀ x ∈ ts'.map (tWalkstar s), checkT n (fun _ => False) x) ∧
      checkFreevars n [] t = true)
    (xs : List (InferT × InferT)) (res : InferT)
    (hconv : ∀ p ∈ xs,
      convertT (tWalkstar s p.1) = convertT (tWalkstar s p.2))
    (hchk : ∀ p ∈ xs,
      checkT n (fun _ => False) (tWalkstar s p.1) ∧
      checkT n (fun _ => False) (tWalkstar s p.2))
    (hrun : ∀ s1 : HolFiniteMapExact Nat InferT,
      pureAddConstraints st.subst xs s1 →
      constrainOpModel l op ts' st =
        ((.success res : Exc InferT (Option Locs × MlString)),
          { st with subst := s1 }))
    (hres : t = convertT (tWalkstar s res)) :
    ∃ (t' : InferT) (st' : InferState)
      (s' : HolFiniteMapExact Nat InferT)
      (constraints' : List (InferT × InferT)),
      constrainOpModel l op ts' st =
          ((.success t' : Exc InferT (Option Locs × MlString)), st') ∧
        subCompletion n st'.nextUvar st'.subst constraints' s' ∧
        tCompat s s' ∧
        st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
        s'.domain = {k : Nat | k < st'.nextUvar} ∧
        t = convertT (tWalkstar s' t') := by
  rcases hpre with ⟨hop, hsub, hdomSt, hdomS, hwSt, hmap, hcheckTs, hfreeT⟩
  have hwS : tWfs s := subCompletionWfs n st.nextUvar st.subst constraints s
    ⟨hwSt, hsub⟩
  have hboundS : ∀ uv : Nat, uv ∈ s.domain →
      checkT n (fun _ => False) (tWalkstar s (.uvar uv)) := by
    intro uv huv
    have hne : s.lookup uv ≠ none := huv
    exact hsub.2.2 uv hne
  have hwalk : ∀ p ∈ xs, tWalkstar s p.1 = tWalkstar s p.2 := by
    intro p hp
    exact convertBiRemove (tWalkstar s p.1) (tWalkstar s p.2) n n
      ⟨hconv p hp, (hchk p hp).1, (hchk p hp).2⟩
  have hbaseIgnored : pureAddConstraints s xs s :=
    pureAddConstraintsIgnore s xs ⟨hwS, hwalk⟩
  have hcompatStS : tCompat st.subst s :=
    (pureAddConstraintsSuccess st.subst constraints s ⟨hwSt, hsub.1⟩).2.2.1
  obtain ⟨s1, hpureXs, _⟩ :=
    tCompatPureAddConstraints1 xs st.subst s ⟨hcompatStS, hwalk⟩
  let st1 : InferState := { st with subst := s1 }
  exact finishConstrainOpComplete n op ts t st constraints s ts' l
    ⟨hop, hsub, hdomSt, hdomS, hwSt, hmap, hcheckTs, hfreeT⟩
    res st1 xs s constraints (by simpa [st1] using hrun s1 hpureXs)
    hsub.1 hpureXs hbaseIgnored hdomS hboundS
    (tCompatRefl s hwS) hres

private theorem finishFreshList
    (n : Nat) (op : Op) (ts : List SemanticT) (t : SemanticT)
    (st : InferState) (constraints : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT) (ts' : List InferT) (l : LocErrInfo)
    (hpre : typeOp op ts t ∧
      subCompletion n st.nextUvar st.subst constraints s ∧
      st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
      s.domain = {k : Nat | k < st.nextUvar} ∧
      tWfs st.subst ∧
      ts'.map (fun x => convertT (tWalkstar s x)) = ts ∧
      (∀ x ∈ ts'.map (tWalkstar s), checkT n (fun _ => False) x) ∧
      checkFreevars n [] t = true)
    (u : SemanticT) (huFree : checkFreevars n [] u = true)
    (xs : List (InferT × InferT)) (res : InferT)
    (hconv : ∀ p ∈ xs,
      convertT (tWalkstar (s.updateListEq [(st.nextUvar, unconvertT u)]) p.1) =
        convertT (tWalkstar (s.updateListEq [(st.nextUvar, unconvertT u)]) p.2))
    (hchk : ∀ p ∈ xs,
      checkT n (fun _ => False)
          (tWalkstar (s.updateListEq [(st.nextUvar, unconvertT u)]) p.1) ∧
        checkT n (fun _ => False)
          (tWalkstar (s.updateListEq [(st.nextUvar, unconvertT u)]) p.2))
    (hrun : ∀ s1 : HolFiniteMapExact Nat InferT,
      pureAddConstraints st.subst xs s1 →
      constrainOpModel l op ts' st =
        ((.success res : Exc InferT (Option Locs × MlString)),
          { st with nextUvar := st.nextUvar + 1, subst := s1 }))
    (hres : t = convertT (tWalkstar
      (s.updateListEq [(st.nextUvar, unconvertT u)]) res)) :
    ∃ (t' : InferT) (st' : InferState)
      (s' : HolFiniteMapExact Nat InferT)
      (constraints' : List (InferT × InferT)),
      constrainOpModel l op ts' st =
          ((.success t' : Exc InferT (Option Locs × MlString)), st') ∧
        subCompletion n st'.nextUvar st'.subst constraints' s' ∧
        tCompat s s' ∧
        st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
        s'.domain = {k : Nat | k < st'.nextUvar} ∧
        t = convertT (tWalkstar s' t') := by
  rcases hpre with ⟨hop, hsub, hdomSt, hdomS, hwSt, hmap, hcheckTs, hfreeT⟩
  have hwS : tWfs s := subCompletionWfs n st.nextUvar st.subst constraints s
    ⟨hwSt, hsub⟩
  have hboundS : ∀ uv : Nat, uv ∈ s.domain →
      checkT n (fun _ => False) (tWalkstar s (.uvar uv)) := by
    intro uv huv
    have hne : s.lookup uv ≠ none := huv
    exact hsub.2.2 uv hne
  let sBase : HolFiniteMapExact Nat InferT :=
    s.updateListEq [(st.nextUvar, unconvertT u)]
  have hext := extendOneProps st s constraints n u
    ⟨hwSt, hwS, hsub.1, hboundS, huFree, hdomS⟩
  rcases hext with ⟨hwsBase, _hpureFresh, hsubSBase, hsubStBase,
    hpureBase, hdomBaseExt, _hfreshBaseExt, hgroundBase⟩
  have hwalkBase : ∀ p ∈ xs, tWalkstar sBase p.1 = tWalkstar sBase p.2 := by
    intro p hp
    exact convertBiRemove (tWalkstar sBase p.1) (tWalkstar sBase p.2) n n
      ⟨hconv p hp, (hchk p hp).1, (hchk p hp).2⟩
  have hbaseIgnored : pureAddConstraints sBase xs sBase :=
    pureAddConstraintsIgnore sBase xs ⟨hwsBase, hwalkBase⟩
  have hcompatStBase : tCompat st.subst sBase :=
    submapTCompat sBase st.subst ⟨hwsBase, hsubStBase⟩
  obtain ⟨s1, hpureXs, _⟩ :=
    tCompatPureAddConstraints1 xs st.subst sBase ⟨hcompatStBase, hwalkBase⟩
  let st1 : InferState :=
    { st with nextUvar := st.nextUvar + 1, subst := s1 }
  have hdomBase : sBase.domain = {k : Nat | k < st1.nextUvar} := by
    change sBase.domain = {k : Nat | k < st.nextUvar + 1}
    exact hdomBaseExt
  have hcompatBase : tCompat s sBase :=
    submapTCompat sBase s ⟨hwsBase, hsubSBase⟩
  exact finishConstrainOpComplete n op ts t st constraints s ts' l
    ⟨hop, hsub, hdomSt, hdomS, hwSt, hmap, hcheckTs, hfreeT⟩
    res st1 xs sBase
    (constraints ++ [(.uvar st.nextUvar, unconvertT u)])
    (by simpa [st1] using hrun s1 hpureXs) hpureBase hpureXs
    hbaseIgnored hdomBase hgroundBase hcompatBase hres

local macro "op_run0" : tactic => `(tactic| (
  intro s1 hp
  simp only [pureAddConstraints] at hp
  subst s1
  unfold constrainOpModel ret
  simp [*]))

local macro "op_run1" : tactic => `(tactic| (
  intro s1 hp
  simp only [pureAddConstraints] at hp
  rcases hp with ⟨_, huni1, rfl⟩
  unfold constrainOpModel addConstraintModel
    Flapjack.Translator.Monadic.MonadBase.ignoreBind
    Flapjack.Translator.Monadic.MonadBase.ret
    Flapjack.Compiler.Inference.Infer.HOLState.freshUvar
    Flapjack.Translator.Monadic.MonadBase.bind
  simp [*]))

local macro "op_run2" : tactic => `(tactic| (
  intro s1 hp
  simp only [pureAddConstraints] at hp
  rcases hp with ⟨sm, huni1, hp2⟩
  rcases hp2 with ⟨_, huni2, rfl⟩
  unfold constrainOpModel addConstraintModel
    Flapjack.Translator.Monadic.MonadBase.ignoreBind
    Flapjack.Translator.Monadic.MonadBase.ret
    Flapjack.Compiler.Inference.Infer.HOLState.freshUvar
    Flapjack.Translator.Monadic.MonadBase.bind
  simp [*]))

/-- Original `constrain_op_complete`: a declaratively typed primitive operator
application completes the checked inference substitutions to a successful
constrained operator and a compatible final substitution.  The substitution
and walkstar models are equal to HOL's definitions for well-formed
substitutions only; outside t_wfs HOL leaves t_unify/t_walkstar unspecified
and Lean makes a choice.  Length note: HOL is 203 lines from the Theorem line
through QED (890-1092); this Lean file is 1,022 lines including the theorems,
witnesses, completion finalizer and operator cases, and the reusable check and
shape helpers also live in ConstrainOpCompleteAux.lean (403 lines), about
1,425 lines in total (about 7.0x), disclosed over 2x. -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "constrain_op_complete"
  (fmap_as_finite_support_relation := [InferState.subst, s])
  (fmap_as_finite_support_existentials := [s0])]
theorem constrainOpComplete (n : Nat) (op : Op) (ts : List SemanticT)
    (t : SemanticT) (st : InferState) (constraints : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT) (ts' : List InferT) (l : LocErrInfo)
    (hpre : typeOp op ts t ∧
      subCompletion n st.nextUvar st.subst constraints s ∧
      st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
      s.domain = {k : Nat | k < st.nextUvar} ∧
      tWfs st.subst ∧
      ts'.map (fun x => convertT (tWalkstar s x)) = ts ∧
      (∀ x ∈ ts'.map (tWalkstar s), checkT n (fun _ => False) x) ∧
      checkFreevars n [] t = true) :
    ∃ (t' : InferT) (st' : InferState),
      ∃ (s0 : HolFiniteMapExact Nat InferT),
        ∃ (constraints' : List (InferT × InferT)),
          constrainOpModel l op ts' st =
          ((.success t' : Exc InferT (Option Locs × MlString)), st') ∧
        subCompletion n st'.nextUvar st'.subst constraints' s0 ∧
        tCompat s s0 ∧
        st'.subst.domain ⊆ {k : Nat | k < st'.nextUvar} ∧
        s0.domain = {k : Nat | k < st'.nextUvar} ∧
        t = convertT (tWalkstar s0 t') := by
  rcases hpre with ⟨hop, hsub, hdomSt, hdomS, hwSt, hmap, hcheckTs, hfreeT⟩
  have hpreRe : typeOp op ts t ∧
      subCompletion n st.nextUvar st.subst constraints s ∧
      st.subst.domain ⊆ {k : Nat | k < st.nextUvar} ∧
      s.domain = {k : Nat | k < st.nextUvar} ∧
      tWfs st.subst ∧
      ts'.map (fun x => convertT (tWalkstar s x)) = ts ∧
      (∀ x ∈ ts'.map (tWalkstar s), checkT n (fun _ => False) x) ∧
      checkFreevars n [] t = true :=
    ⟨hop, hsub, hdomSt, hdomS, hwSt, hmap, hcheckTs, hfreeT⟩
  have hwS : tWfs s := subCompletionWfs n st.nextUvar st.subst constraints s
    ⟨hwSt, hsub⟩
  have hargChk : ∀ x ∈ ts', checkT n (fun _ => False) (tWalkstar s x) := fun x hx =>
    hcheckTs (tWalkstar s x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hboundS : ∀ uv : Nat, uv ∈ s.domain →
      checkT n (fun _ => False) (tWalkstar s (.uvar uv)) := by
    intro uv huv
    have hne : s.lookup uv ≠ none := huv
    exact hsub.2.2 uv hne
  cases hq : Core.opSimpleConstraints op with
  | mk simple rest =>
    cases rest with
    | mk args res =>
      cases simple with
      | true =>
        have hsimple : Core.opSimpleConstraints op = (true, args, res) := hq
        obtain ⟨htRes, hpureS, hrunAll⟩ :=
          simpleHelperFacts hsimple n st constraints s ts t ts'
            ⟨hsub, hop, hmap, hdomSt, hdomS, hwSt, hcheckTs, hfreeT⟩
        let xs : List (InferT × InferT) := ts'.zip args
        have hcombined : pureAddConstraints st.subst (constraints ++ xs) s :=
          (pureAddConstraintsAppend st.subst constraints s xs).mpr
            ⟨s, hsub.1, hpureS⟩
        obtain ⟨si, hpureSwapped, _⟩ :=
          pureAddConstraintsSwap st.subst constraints xs s ⟨hwSt, hcombined⟩
        rcases (pureAddConstraintsAppend st.subst xs si constraints).mp
          hpureSwapped with ⟨mid, hmidXs, _⟩
        let stM : InferState := { st with subst := mid }
        have hrunM : constrainOpModel l op ts' st =
            ((.success res : Exc InferT (Option Locs × MlString)), stM) :=
          hrunAll l stM ⟨rfl, rfl, hmidXs⟩
        exact finishConstrainOpComplete n op ts t st constraints s ts' l
          ⟨hop, hsub, hdomSt, hdomS, hwSt, hmap, hcheckTs, hfreeT⟩
          res stM xs s constraints hrunM hsub.1 hmidXs hpureS
          hdomS hboundS (tCompatRefl s hwS) htRes
      | false =>
        rw [← hmap] at hop
        cases op
        case equality =>
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            refine finishNoFreshList n .equality ts t st constraints s [a, b] l
              hpreRe [(a, b)] (.app [] 1) ?_ ?_ ?_ ?_
            · simp [hop.1]
            · simp [hargChk]
            · op_run1
            · simp [hop.2, (tWalkstarEqn1 s 0 [] 1 hwS).2,
                convertTEqn.2, Tbool]
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case opassign =>
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            refine finishNoFreshList n .opassign ts t st constraints s [a, b] l
              hpreRe [(a, .app [b] 7)] (.app [] 9) ?_ ?_ ?_ ?_
            · simp [hop.1,
                convertTWalkstarApp1 s hwS b 7, Tref]
            · simp [hargChk,
                checkTWalkstarAppIff s n hwS]
            · op_run1
            · simp [hop.2, (tWalkstarEqn1 s 0 [] 9 hwS).2,
                convertTEqn.2, Ttup]
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case aalloc =>
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            refine finishNoFreshList n .aalloc ts t st constraints s [a, b] l
              hpreRe [(a, .app [] 5)] (.app [b] 0) ?_ ?_ ?_ ?_
            · simp [hop.1, convertTWalkstarNil s hwS 5, Tint]
            · simp [hargChk, checkTWalkstarAppIff s n hwS]
            · op_run1
            · simp [hop.2, convertTWalkstarApp1 s hwS b 0, Tarray]
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case aupdate =>
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            refine finishNoFreshList n .aupdate ts t st constraints s [a, b, c] l
              hpreRe [(a, .app [c] 0), (b, .app [] 5)] (.app [] 9) ?_ ?_ ?_ ?_
            · simp [List.mem_cons, hop.1, hop.2.1,
                convertTWalkstarApp1 s hwS c 0, convertTWalkstarNil s hwS 5,
                Tint]
            · simp [List.mem_cons, hargChk,
                checkTWalkstarAppIff s n hwS]
            · op_run2
            · simp [hop.2.2, convertTWalkstarNil s hwS 9, Ttup]
          · simp [typeOp] at hop
        case opref =>
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            refine finishNoFreshList n .opref ts t st constraints s [a] l
              hpreRe [] (.app [a] 7) ?_ ?_ ?_ ?_
            · simp
            · simp
            · op_run0
            · simp [hop, convertTWalkstarApp1 s hwS a 7, Tref]
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case opderef =>
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            obtain ⟨_, hwsBase, hsubBase, hfreshWalkRaw, _⟩ :=
              freshFacts s n st.nextUvar t hwS hdomS hfreeT
            have hfreshBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT t)]) (.uvar st.nextUvar) =
                unconvertT t := hfreshWalkRaw
            have haBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT t)]) a = tWalkstar s a :=
              tWalkstar_fresh_component s _ n hwsBase hsubBase a
                (hargChk a (by simp))
            exact finishFreshList n .opderef ts t st constraints s [a] l
              hpreRe t hfreeT [(a, .app [.uvar st.nextUvar] 7)]
              (.uvar st.nextUvar)
              (hconv := by simp [haBase, hop,
                (tWalkstarEqn1 (s.updateListEq
                  [(st.nextUvar, unconvertT t)]) 0
                  [.uvar st.nextUvar] 7 hwsBase).2,
                convertTEqn.2, hfreshBase,
                checkFreevarsEmptyConvertUnconvertId t n hfreeT, Tref])
              (hchk := by simp [haBase, hargChk,
                checkTWalkstarAppIff (s.updateListEq
                  [(st.nextUvar, unconvertT t)]) n hwsBase, hfreshBase,
                checkFreevarsToCheckT n t () hfreeT])
              (hrun := by op_run1)
              (hres := by simp [hfreshBase,
                checkFreevarsEmptyConvertUnconvertId t n hfreeT])
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case opapp =>
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            obtain ⟨_, hwsBase, hsubBase, hfreshWalkRaw, _⟩ :=
              freshFacts s n st.nextUvar t hwS hdomS hfreeT
            have hfreshBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT t)]) (.uvar st.nextUvar) =
                unconvertT t := hfreshWalkRaw
            have haBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT t)]) a = tWalkstar s a :=
              tWalkstar_fresh_component s _ n hwsBase hsubBase a
                (hargChk a (by simp))
            have hbBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT t)]) b = tWalkstar s b :=
              tWalkstar_fresh_component s _ n hwsBase hsubBase b
                (hargChk b (by simp))
            refine finishFreshList n .opapp ts t st constraints s [a, b] l
              hpreRe t hfreeT [(a, .app [b, .uvar st.nextUvar] 4)]
              (.uvar st.nextUvar) ?_ ?_ ?_ ?_
            · simp [haBase, hop,
                (tWalkstarEqn1 (s.updateListEq [(st.nextUvar, unconvertT t)]) 0
                  [b, .uvar st.nextUvar] 4 hwsBase).2, convertTEqn.2,
                hbBase, hfreshBase,
                checkFreevarsEmptyConvertUnconvertId t n hfreeT, Tfn]
            · simp [haBase, hbBase, hargChk,
                checkTWalkstarAppIff (s.updateListEq
                  [(st.nextUvar, unconvertT t)]) n hwsBase, hfreshBase,
                checkFreevarsToCheckT n t () hfreeT]
            · op_run1
            · simp [hfreshBase, checkFreevarsEmptyConvertUnconvertId t n hfreeT]
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case vsub =>
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            obtain ⟨_, hwsBase, hsubBase, hfreshWalkRaw, _⟩ :=
              freshFacts s n st.nextUvar t hwS hdomS hfreeT
            have hfreshBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT t)]) (.uvar st.nextUvar) =
                unconvertT t := hfreshWalkRaw
            have haBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT t)]) a = tWalkstar s a :=
              tWalkstar_fresh_component s _ n hwsBase hsubBase a
                (hargChk a (by simp))
            have hbBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT t)]) b = tWalkstar s b :=
              tWalkstar_fresh_component s _ n hwsBase hsubBase b
                (hargChk b (by simp))
            refine finishFreshList n .vsub ts t st constraints s [a, b] l
              hpreRe t hfreeT
              [(a, .app [.uvar st.nextUvar] 10), (b, .app [] 5)]
              (.uvar st.nextUvar) ?_ ?_ ?_ ?_
            · simp [List.mem_cons, haBase, hbBase,
                hop.1, hop.2, (tWalkstarEqn1 (s.updateListEq
                  [(st.nextUvar, unconvertT t)]) 0
                  [.uvar st.nextUvar] 10 hwsBase).2,
                (tWalkstarEqn1 (s.updateListEq
                  [(st.nextUvar, unconvertT t)]) 0 [] 5 hwsBase).2,
                convertTEqn.2, hfreshBase,
                checkFreevarsEmptyConvertUnconvertId t n hfreeT, Tint]
            · simp [List.mem_cons, haBase, hbBase, hargChk,
                checkTWalkstarAppIff (s.updateListEq
                  [(st.nextUvar, unconvertT t)]) n hwsBase, hfreshBase,
                checkFreevarsToCheckT n t () hfreeT]
            · op_run2
            · simp [hfreshBase, checkFreevarsEmptyConvertUnconvertId t n hfreeT]
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case asub =>
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            obtain ⟨_, hwsBase, hsubBase, hfreshWalkRaw, _⟩ :=
              freshFacts s n st.nextUvar t hwS hdomS hfreeT
            have hfreshBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT t)]) (.uvar st.nextUvar) =
                unconvertT t := hfreshWalkRaw
            have haBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT t)]) a = tWalkstar s a :=
              tWalkstar_fresh_component s _ n hwsBase hsubBase a
                (hargChk a (by simp))
            have hbBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT t)]) b = tWalkstar s b :=
              tWalkstar_fresh_component s _ n hwsBase hsubBase b
                (hargChk b (by simp))
            refine finishFreshList n .asub ts t st constraints s [a, b] l
              hpreRe t hfreeT
              [(a, .app [.uvar st.nextUvar] 0), (b, .app [] 5)]
              (.uvar st.nextUvar) ?_ ?_ ?_ ?_
            · simp [List.mem_cons, haBase, hbBase,
                hop.1, hop.2, (tWalkstarEqn1 (s.updateListEq
                  [(st.nextUvar, unconvertT t)]) 0
                  [.uvar st.nextUvar] 0 hwsBase).2,
                (tWalkstarEqn1 (s.updateListEq
                  [(st.nextUvar, unconvertT t)]) 0 [] 5 hwsBase).2,
                convertTEqn.2, hfreshBase,
                checkFreevarsEmptyConvertUnconvertId t n hfreeT, Tint]
            · simp [List.mem_cons, haBase, hbBase, hargChk,
                checkTWalkstarAppIff (s.updateListEq
                  [(st.nextUvar, unconvertT t)]) n hwsBase, hfreshBase,
                checkFreevarsToCheckT n t () hfreeT]
            · op_run2
            · simp [hfreshBase, checkFreevarsEmptyConvertUnconvertId t n hfreeT]
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case aallocEmpty =>
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            rcases hop with ⟨hop, t2, htEq⟩
            have ht2Free : checkFreevars n [] t2 = true := by
              rw [htEq] at hfreeT
              simpa [Tarray, checkFreevars, checkFreevarsList] using hfreeT
            obtain ⟨_, hwsBase, hsubBase, hfreshWalkRaw, _⟩ :=
              freshFacts s n st.nextUvar t2 hwS hdomS ht2Free
            have hfreshBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT t2)]) (.uvar st.nextUvar) =
                unconvertT t2 := hfreshWalkRaw
            have haBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT t2)]) a = tWalkstar s a :=
              tWalkstar_fresh_component s _ n hwsBase hsubBase a
                (hargChk a (by simp))
            refine finishFreshList n .aallocEmpty ts t st constraints s [a] l
              hpreRe t2 ht2Free [(a, .app [] 9)]
              (.app [.uvar st.nextUvar] 0) ?_ ?_ ?_ ?_
            · simp [haBase, hop,
                (tWalkstarEqn1 (s.updateListEq
                  [(st.nextUvar, unconvertT t2)]) 0 [] 9 hwsBase).2,
                convertTEqn.2, Ttup]
            · simp [haBase, hargChk,
                checkTWalkstarAppIff (s.updateListEq
                  [(st.nextUvar, unconvertT t2)]) n hwsBase]
            · op_run1
            · simp [htEq, (tWalkstarEqn1 (s.updateListEq
                [(st.nextUvar, unconvertT t2)]) 0
                [.uvar st.nextUvar] 0 hwsBase).2, convertTEqn.2, hfreshBase,
                checkFreevarsEmptyConvertUnconvertId t2 n ht2Free, Tarray]
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case vfromList =>
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil] at hop
            have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hargChk a (by simp)
            obtain ⟨x, htaL, ht, _, huFree⟩ :=
              vfromListShape s n a t haChk hop
            obtain ⟨_, hwsBase, hsubBase, hfreshWalkRaw, _⟩ :=
              freshFacts s n st.nextUvar (convertT x) hwS hdomS huFree
            have hfreshBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT (convertT x))])
                (.uvar st.nextUvar) = unconvertT (convertT x) := hfreshWalkRaw
            have haBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT (convertT x))]) a =
                tWalkstar s a :=
              tWalkstar_fresh_component s _ n hwsBase hsubBase a haChk
            refine finishFreshList n .vfromList ts t st constraints s [a] l
              hpreRe (convertT x) huFree
              [(a, .app [.uvar st.nextUvar] 6)]
              (.app [.uvar st.nextUvar] 10) ?_ ?_ ?_ ?_
            · simp [haBase, htaL, (tWalkstarEqn1
                (s.updateListEq [(st.nextUvar, unconvertT (convertT x))]) 0
                [.uvar st.nextUvar] 6 hwsBase).2, convertTEqn.2, hfreshBase,
                checkFreevarsEmptyConvertUnconvertId (convertT x) n huFree,
                TlistNum]
            · simp [haBase, hargChk, checkTWalkstarAppIff
                (s.updateListEq [(st.nextUvar, unconvertT (convertT x))])
                n hwsBase, hfreshBase,
                checkFreevarsToCheckT n (convertT x) () huFree]
            · op_run1
            · simp [ht, (tWalkstarEqn1 (s.updateListEq
                [(st.nextUvar, unconvertT (convertT x))]) 0
                [.uvar st.nextUvar] 10 hwsBase).2, convertTEqn.2, hfreshBase,
                checkFreevarsEmptyConvertUnconvertId (convertT x) n huFree]
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case vlength =>
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil] at hop
            have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hargChk a (by simp)
            obtain ⟨x, htaL, ht, _, huFree⟩ :=
              vlengthShape s n a t haChk hop
            obtain ⟨_, hwsBase, hsubBase, hfreshWalkRaw, _⟩ :=
              freshFacts s n st.nextUvar (convertT x) hwS hdomS huFree
            have hfreshBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT (convertT x))])
                (.uvar st.nextUvar) = unconvertT (convertT x) := hfreshWalkRaw
            have haBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT (convertT x))]) a =
                tWalkstar s a :=
              tWalkstar_fresh_component s _ n hwsBase hsubBase a haChk
            refine finishFreshList n .vlength ts t st constraints s [a] l
              hpreRe (convertT x) huFree
              [(a, .app [.uvar st.nextUvar] 10)] (.app [] 5) ?_ ?_ ?_ ?_
            · simp [haBase, htaL, (tWalkstarEqn1
                (s.updateListEq [(st.nextUvar, unconvertT (convertT x))]) 0
                [.uvar st.nextUvar] 10 hwsBase).2, convertTEqn.2, hfreshBase,
                checkFreevarsEmptyConvertUnconvertId (convertT x) n huFree]
            · simp [haBase, hargChk, checkTWalkstarAppIff
                (s.updateListEq [(st.nextUvar, unconvertT (convertT x))])
                n hwsBase, hfreshBase,
                checkFreevarsToCheckT n (convertT x) () huFree]
            · op_run1
            · simp [ht, (tWalkstarEqn1 (s.updateListEq
                [(st.nextUvar, unconvertT (convertT x))]) 0
                [] 5 hwsBase).2, convertTEqn.2]
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case alength =>
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil] at hop
            have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hargChk a (by simp)
            obtain ⟨x, htaL, ht, _, huFree⟩ :=
              alengthShape s n a t haChk hop
            obtain ⟨_, hwsBase, hsubBase, hfreshWalkRaw, _⟩ :=
              freshFacts s n st.nextUvar (convertT x) hwS hdomS huFree
            have hfreshBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT (convertT x))])
                (.uvar st.nextUvar) = unconvertT (convertT x) := hfreshWalkRaw
            have haBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT (convertT x))]) a =
                tWalkstar s a :=
              tWalkstar_fresh_component s _ n hwsBase hsubBase a haChk
            refine finishFreshList n .alength ts t st constraints s [a] l
              hpreRe (convertT x) huFree
              [(a, .app [.uvar st.nextUvar] 0)] (.app [] 5) ?_ ?_ ?_ ?_
            · simp [haBase, htaL, (tWalkstarEqn1
                (s.updateListEq [(st.nextUvar, unconvertT (convertT x))]) 0
                [.uvar st.nextUvar] 0 hwsBase).2, convertTEqn.2, hfreshBase,
                checkFreevarsEmptyConvertUnconvertId (convertT x) n huFree]
            · simp [haBase, hargChk, checkTWalkstarAppIff
                (s.updateListEq [(st.nextUvar, unconvertT (convertT x))])
                n hwsBase, hfreshBase,
                checkFreevarsToCheckT n (convertT x) () huFree]
            · op_run1
            · simp [ht, (tWalkstarEqn1 (s.updateListEq
                [(st.nextUvar, unconvertT (convertT x))]) 0
                [] 5 hwsBase).2, convertTEqn.2]
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case listAppend =>
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil] at hop
            have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hargChk a (by simp)
            obtain ⟨x, htaL, hbeq, ht, _, huFree⟩ :=
              listAppendShape s n a b t haChk hop
            obtain ⟨_, hwsBase, hsubBase, hfreshWalkRaw, _⟩ :=
              freshFacts s n st.nextUvar (convertT x) hwS hdomS huFree
            have hfreshBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT (convertT x))])
                (.uvar st.nextUvar) = unconvertT (convertT x) := hfreshWalkRaw
            have haBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT (convertT x))]) a =
                tWalkstar s a :=
              tWalkstar_fresh_component s _ n hwsBase hsubBase a haChk
            have hbBase : tWalkstar (s.updateListEq
                [(st.nextUvar, unconvertT (convertT x))]) b =
                tWalkstar s b :=
              tWalkstar_fresh_component s _ n hwsBase hsubBase b
                (hargChk b (by simp))
            refine finishFreshList n .listAppend ts t st constraints s [a, b] l
              hpreRe (convertT x) huFree
              [(a, .app [.uvar st.nextUvar] 6),
                (b, .app [.uvar st.nextUvar] 6)]
              (.app [.uvar st.nextUvar] 6) ?_ ?_ ?_ ?_
            · simp [List.mem_cons, haBase, hbBase,
                htaL, hbeq, (tWalkstarEqn1 (s.updateListEq
                  [(st.nextUvar, unconvertT (convertT x))]) 0
                  [.uvar st.nextUvar] 6 hwsBase).2, convertTEqn.2,
                hfreshBase,
                checkFreevarsEmptyConvertUnconvertId (convertT x) n huFree,
                TlistNum]
            · simp [List.mem_cons, haBase, hbBase,
                hargChk, checkTWalkstarAppIff (s.updateListEq
                  [(st.nextUvar, unconvertT (convertT x))]) n hwsBase,
                hfreshBase,
                checkFreevarsToCheckT n (convertT x) () huFree]
            · op_run2
            · simp [ht, (tWalkstarEqn1 (s.updateListEq
                [(st.nextUvar, unconvertT (convertT x))]) 0
                [.uvar st.nextUvar] 6 hwsBase).2, convertTEqn.2, hfreshBase,
                checkFreevarsEmptyConvertUnconvertId (convertT x) n huFree]
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case fromTo =>
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
          all_goals clear hmap hpreRe
          all_goals simp_all [typeOp, Core.opSimpleConstraints]
        case test =>
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          all_goals clear hmap hpreRe
          all_goals simp_all [typeOp, Core.opSimpleConstraints]
        all_goals simp_all [typeOp, Core.opSimpleConstraints]

end Flapjack.Compiler.Inference.InferEComplete
