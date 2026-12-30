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

private theorem typeOf_eq_app_tNumOf (p : PrimType) :
    typeOf p = .app [] (Core.tNumOf p) := by
  cases p with
  | boolT => rfl
  | intT => rfl
  | charT => rfl
  | strT => rfl
  | wordT w =>
    cases w
    all_goals rfl
  | float64T => rfl

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
private theorem simpleTypeOpSpec {op : Op} {args : List InferT} {res : InferT}
    (hsimple : Core.opSimpleConstraints op = (true, args, res))
    {ts : List SemanticT} {t : SemanticT} (hop : typeOp op ts t) :
    ts = args.map convertT ∧ t = convertT res := by
  cases op
  case arith a p =>
    simp only [Core.opSimpleConstraints] at hsimple
    cases hsup : supportedArith a p with
    | none => simp [hsup] at hsimple
    | some arity =>
      simp [hsup] at hsimple
      rcases hsimple with ⟨rfl, rfl⟩
      unfold typeOp at hop
      simp only at hop
      rcases hop with ⟨harg, ht, hsup'⟩
      have har : arity = ts.length := by
        rw [hsup] at hsup'
        exact Option.some.inj hsup'
      constructor
      · have hts : ts = List.replicate ts.length (typeOf p) :=
          List.eq_replicate_length.mpr harg
        rw [hts, ← har]
        simp only [List.map_replicate]
        simp [convertTEqn.2, typeOf_eq_app_tNumOf]
      · simp [ht, convertTEqn.2, typeOf_eq_app_tNumOf]
  all_goals simp [Core.opSimpleConstraints] at hsimple
  all_goals
    unfold typeOp at hop
    repeat split at hop
    all_goals simp_all [convertTEqn.2, typeOf_eq_app_tNumOf, Core.wordTc]
    all_goals
      try (rcases hsimple with ⟨hargs, hres⟩
           subst_vars
           simp_all [convertTEqn.2, typeOf_eq_app_tNumOf, Core.wordTc])
    all_goals aesop

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem simpleArgsCheck {op : Op} {args : List InferT} {res : InferT}
    (h : Core.opSimpleConstraints op = (true, args, res)) :
    ∀ (n : Nat) (t : InferT), t ∈ args → checkT n (fun _ => False) t := by
  intro n t ht
  cases op
  all_goals
    simp only [Core.opSimpleConstraints, TypeSystemHOL.supportedArith,
      TypeSystemHOL.supportedConversion, TypeSystemHOL.supportedTest] at h
  all_goals
    repeat (split at h)
  all_goals
    simp only [Prod.mk.injEq] at h
  all_goals
    first
    | (rcases h with ⟨hargs, _⟩
       cases hargs
       all_goals
         aesop (add simp [checkT_app, checkTList_cons, checkTList_nil,
           checkT_uvar, List.mem_replicate, List.not_mem_nil]))
    | (rcases h with ⟨_, hargs, _⟩
       cases hargs
       all_goals
         aesop (add simp [checkT_app, checkTList_cons, checkTList_nil,
           checkT_uvar, List.mem_replicate, List.not_mem_nil]))
    | (rcases h with ⟨_, hargs, _, _⟩
       cases hargs
       all_goals
         aesop (add simp [checkT_app, checkTList_cons, checkTList_nil,
           checkT_uvar, List.mem_replicate, List.not_mem_nil]))

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem simpleResCheck {op : Op} {args : List InferT} {res : InferT}
    (h : Core.opSimpleConstraints op = (true, args, res)) :
    ∀ (n : Nat), checkT n (fun _ => False) res := by
  intro n
  cases op
  all_goals
    simp only [Core.opSimpleConstraints, TypeSystemHOL.supportedArith,
      TypeSystemHOL.supportedConversion, TypeSystemHOL.supportedTest] at h
  all_goals
    repeat (split at h)
  all_goals
    simp only [Prod.mk.injEq] at h
  all_goals
    first
    | (rcases h with ⟨_, hres⟩
       cases hres
       aesop (add simp [checkT_app, checkTList_cons, checkTList_nil,
         checkT_uvar, List.mem_replicate, List.not_mem_nil]))
    | (rcases h with ⟨_, _, hres⟩
       cases hres
       aesop (add simp [checkT_app, checkTList_cons, checkTList_nil,
         checkT_uvar, List.mem_replicate, List.not_mem_nil]))
    | (rcases h with ⟨_, _, _, hres⟩
       cases hres
       aesop (add simp [checkT_app, checkTList_cons, checkTList_nil,
         checkT_uvar, List.mem_replicate, List.not_mem_nil]))

private theorem zipWalkstarEq {xs ys : List InferT}
    {s : HolFiniteMapExact Nat InferT} {n : Nat} (hw : tWfs s)
    (hmap : xs.map (fun x => convertT (tWalkstar s x)) = ys.map convertT)
    (hxs : ∀ x ∈ xs, checkT n (fun _ => False) (tWalkstar s x))
    (hys : ∀ y ∈ ys, checkT n (fun _ => False) y) :
    ∀ p ∈ xs.zip ys, tWalkstar s p.1 = tWalkstar s p.2 := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at hmap
    | cons y ys =>
      intro p hp
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hp with rfl | hp
      · have hxy := convertBiRemove (tWalkstar s x) y n n
          ⟨hmap.1, hxs x (by simp), hys y (by simp)⟩
        rw [hxy, tWalkstarNoVars n y s ⟨hw, hys y (by simp)⟩]
      · refine ih (ys := ys) hmap.2 ?_ ?_ p hp
        · intro x' hx'
          exact hxs x' (List.mem_cons.mpr (Or.inr hx'))
        · intro y' hy'
          exact hys y' (List.mem_cons.mpr (Or.inr hy'))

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
(846-888); Lean is 65 lines plus private helper and check lemmas, 257
lines including helpers (about 6.0x), disclosed over 2x. -/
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

private def ValueVars (s : HolFiniteMapExact Nat InferT) : Set Nat :=
  {x | ∃ key val, s.lookup key = some val ∧ tVars val x}

private theorem mem_domain_encodeSubst_iff (s : HolFiniteMapExact Nat InferT)
    (x : Nat) :
    x ∈ (encodeSubst s).domain ↔ x ∈ s.domain := by
  change (encodeSubst s).lookup x ≠ none ↔ s.lookup x ≠ none
  simp only [encodeSubst, HolFiniteMapExact.lookup_map2]
  cases s.lookup x with
  | none => simp
  | some v => simp

private theorem mem_substVars_encodeSubst_iff (s : HolFiniteMapExact Nat InferT)
    (x : Nat) :
    x ∈ substVars (encodeSubst s) ↔ x ∈ s.domain ∨ x ∈ ValueVars s := by
  constructor
  · intro hx
    simp only [substVars, Set.mem_union, mem_domain_encodeSubst_iff] at hx
    rcases hx with hdom | hrange
    · exact Or.inl hdom
    · right
      rw [rangeVars] at hrange
      rw [Set.mem_sUnion] at hrange
      rcases hrange with ⟨T, hT, hxT⟩
      rw [Set.mem_image] at hT
      rcases hT with ⟨term, hterm, rfl⟩
      simp only [Set.mem_ofPred_eq] at hterm hxT
      rcases hterm with ⟨key, hlook⟩
      simp only [encodeSubst, HolFiniteMapExact.lookup_map2] at hlook
      cases hs : s.lookup key with
      | none => simp [hs] at hlook
      | some val =>
        simp only [hs, Option.map_some, Option.some.injEq] at hlook
        subst term
        exact ⟨key, val, hs, by simpa [tVars] using hxT⟩
  · rintro (hdom | ⟨key, val, hlook, hxval⟩)
    · exact Or.inl ((mem_domain_encodeSubst_iff s x).mpr hdom)
    · apply Or.inr
      rw [rangeVars, Set.mem_sUnion]
      refine ⟨Set.ofPred (vars (encodeInferT val)), ?_, hxval⟩
      rw [Set.mem_image]
      refine ⟨encodeInferT val, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq]
      exact ⟨key, by simp [encodeSubst, HolFiniteMapExact.lookup_map2, hlook]⟩

private theorem allVars_encodeSubst (s : HolFiniteMapExact Nat InferT)
    (t1 t2 : InferT) (x : Nat) :
    x ∈ allVars (encodeSubst s) (encodeInferT t1) (encodeInferT t2) ↔
      tVars t1 x ∨ tVars t2 x ∨ x ∈ s.domain ∨ x ∈ ValueVars s := by
  unfold allVars
  simp only [Set.union, Set.mem_ofPred_eq, tVars, mem_substVars_encodeSubst_iff]
  tauto

private theorem tUnifyModelVarsSubset (s : HolFiniteMapExact Nat InferT)
    (t1 t2 : InferT) (sx : HolFiniteMapExact Nat InferT)
    (hw : tWfs s) (huni : tUnifyModel s t1 t2 = some sx) :
    ∀ x, x ∈ sx.domain ∨ x ∈ ValueVars sx →
      x ∈ s.domain ∨ x ∈ ValueVars s ∨ tVars t1 x ∨ tVars t2 x := by
  intro x hx
  have auxEq := encodeUnifyModelAll 0 (encodeSubst s) (encodeInferT t1)
    (encodeInferT t2) s t1 t2 ⟨rfl, Or.inl ⟨rfl, rfl⟩, hw⟩
  rw [huni] at auxEq
  simp only [Option.map_some] at auxEq
  have hws : wfs (encodeSubst s) := hw
  have hup := tunifyAuxUP (encodeSubst s) (encodeInferT t1) (encodeInferT t2)
    (encodeSubst sx) ⟨hws, auxEq⟩
  have hsubst := hup.2.2
  have hxsub : x ∈ substVars (encodeSubst sx) := by
    rcases hx with hdom | hval
    · have hdomEnc : x ∈ (encodeSubst sx).domain :=
        (mem_domain_encodeSubst_iff sx x).mpr hdom
      exact Or.inl hdomEnc
    · rcases hval with ⟨key, val, hlook, hxval⟩
      apply Or.inr
      rw [rangeVars, Set.mem_sUnion]
      refine ⟨Set.ofPred (vars (encodeInferT val)), ?_, hxval⟩
      rw [Set.mem_image]
      refine ⟨encodeInferT val, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq]
      exact ⟨key, by simp [encodeSubst, HolFiniteMapExact.lookup_map2, hlook]⟩
  have hall := hsubst hxsub
  rw [allVars_encodeSubst] at hall
  rcases hall with ht1 | ht2 | hdom | hval
  · exact Or.inr (Or.inr (Or.inl ht1))
  · exact Or.inr (Or.inr (Or.inr ht2))
  · exact Or.inl hdom
  · exact Or.inr (Or.inl hval)

private theorem tUnifyModelDomainBound
    (s : HolFiniteMapExact Nat InferT) (t1 t2 : InferT)
    (sx : HolFiniteMapExact Nat InferT) (bound : Nat)
    (hw : tWfs s) (huni : tUnifyModel s t1 t2 = some sx)
    (hdom : ∀ x, x ∈ s.domain → x < bound)
    (hval : ∀ x, x ∈ ValueVars s → x < bound)
    (ht1 : ∀ x, tVars t1 x → x < bound)
    (ht2 : ∀ x, tVars t2 x → x < bound) :
    ∀ x, x ∈ sx.domain → x < bound := by
  intro x hx
  have h := tUnifyModelVarsSubset s t1 t2 sx hw huni x (Or.inl hx)
  rcases h with h1 | h2 | h3 | h4
  · exact hdom x h1
  · exact hval x h2
  · exact ht1 x h3
  · exact ht2 x h4

private theorem pureAddConstraintsDomainBound
    (s : HolFiniteMapExact Nat InferT) (ls : List (InferT × InferT))
    (sx : HolFiniteMapExact Nat InferT) (bound : Nat)
    (hw : tWfs s) (hpure : pureAddConstraints s ls sx)
    (hdom : ∀ x, x ∈ s.domain → x < bound)
    (hval : ∀ x, x ∈ ValueVars s → x < bound)
    (hls : ∀ p ∈ ls, (∀ x, tVars p.1 x → x < bound) ∧
      (∀ x, tVars p.2 x → x < bound)) :
    ∀ x, x ∈ sx.domain → x < bound := by
  induction ls generalizing s with
  | nil =>
    simp only [pureAddConstraints] at hpure
    have hsx : sx = s := hpure.symm
    subst sx
    exact hdom
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [pureAddConstraints] at hpure
    rcases hpure with ⟨mid, huni, hrest⟩
    have hwMid : tWfs mid := tUnifyWfs s a b mid ⟨hw, huni⟩
    have hboundA := (hls (a, b) (by simp)).1
    have hboundB := (hls (a, b) (by simp)).2
    have hdomMid : ∀ x, x ∈ mid.domain → x < bound :=
      tUnifyModelDomainBound s a b mid bound hw huni hdom hval hboundA hboundB
    have hvalMid : ∀ x, x ∈ ValueVars mid → x < bound := by
      intro x hx
      have hsub := tUnifyModelVarsSubset s a b mid hw huni x (Or.inr hx)
      rcases hsub with h1 | h2 | h3 | h4
      · exact hdom x h1
      · exact hval x h2
      · exact hboundA x h3
      · exact hboundB x h4
    exact ih mid hwMid hrest hdomMid hvalMid
      (fun q hq => hls q (List.mem_cons.mpr (Or.inr hq)))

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

private theorem valueVars_grounded_subset
    (s : HolFiniteMapExact Nat InferT) (n : Nat) (hw : tWfs s)
    (hground : ∀ uv : Nat, uv ∈ s.domain →
      checkT n (fun _ => False) (tWalkstar s (.uvar uv))) :
    ∀ x, x ∈ ValueVars s → x ∈ s.domain := by
  intro x hx
  rcases hx with ⟨key, val, hlook, hxval⟩
  have hkey : key ∈ s.domain := by
    change s.lookup key ≠ none
    simp [hlook]
  have hclosed : checkT n (fun _ => False) (tWalkstar s (.uvar key)) :=
    hground key hkey
  rw [tWalkstarUvarLookupSome s hw key val hlook] at hclosed
  have hcheckedVal : checkT n (fun v => v ∈ s.domain) val := by
    have h := tWalkstarUncheck s val n (fun _ => False) ⟨hclosed, hw⟩
    simpa using h
  exact (checkTTVars n (fun v => v ∈ s.domain) val hcheckedVal) hxval

private theorem subCompletionValueVarsBound
    {n nextUvar : Nat} {stSub s : HolFiniteMapExact Nat InferT}
    {constraints : List (InferT × InferT)}
    (hw : tWfs stSub) (hsub : subCompletion n nextUvar stSub constraints s)
    (hdomS : s.domain = {k : Nat | k < nextUvar}) :
    ∀ x, x ∈ ValueVars stSub → x < nextUvar := by
  have hsuccess := pureAddConstraintsSuccess stSub constraints s
    ⟨hw, hsub.1⟩
  have hwS : tWfs s := hsuccess.2.2.2
  have hground : ∀ uv : Nat, uv ∈ s.domain →
      checkT n (fun _ => False) (tWalkstar s (.uvar uv)) := by
    intro uv huv
    have hne : s.lookup uv ≠ none := huv
    exact hsub.2.2 uv hne
  have hvalS := valueVars_grounded_subset s n hwS hground
  intro x hx
  rcases hx with ⟨key, val, hlook, hxval⟩
  have hlookS : s.lookup key = some val := hsuccess.1 key val hlook
  have hxS : x ∈ s.domain := hvalS x ⟨key, val, hlookS, hxval⟩
  rw [hdomS] at hxS
  exact hxS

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
    (hnextLe : st.nextUvar ≤ st'.nextUvar)
    (hpureBase : pureAddConstraints st.subst constraintsBase sBase)
    (hpureOp : pureAddConstraints st.subst xs st'.subst)
    (hBaseIgnored : pureAddConstraints sBase xs sBase)
    (hdomBase : sBase.domain = {k : Nat | k < st'.nextUvar})
    (hgroundBase : ∀ uv : Nat, uv ∈ sBase.domain →
      checkT n (fun _ => False) (tWalkstar sBase (.uvar uv)))
    (hcompatBase : tCompat s sBase)
    (hboundXs : ∀ p ∈ xs,
      (∀ x, tVars p.1 x → x < st'.nextUvar) ∧
      (∀ x, tVars p.2 x → x < st'.nextUvar))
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
  have hdomInit : ∀ x, x ∈ st.subst.domain → x < st'.nextUvar := by
    intro x hx
    have hx' : x < st.nextUvar := hdomSt hx
    omega
  have hvalInit : ∀ x, x ∈ ValueVars st.subst → x < st'.nextUvar := by
    intro x hx
    have hx' := subCompletionValueVarsBound hwSt hsub hdomS x hx
    omega
  have hboundSt : ∀ x, x ∈ st'.subst.domain → x < st'.nextUvar :=
    pureAddConstraintsDomainBound st.subst xs st'.subst st'.nextUvar
      hwSt hpureOp hdomInit hvalInit hboundXs
  refine ⟨t', st', si, constraintsBase, hrun, hsubSi, hcompatSsi,
    ?_, ?_, ?_⟩
  · intro x hx
    exact hboundSt x hx
  · rw [← hbi.2.1]
    exact hdomBase
  · rw [htBase]
    exact congrArg convertT (hbi.2.2.1 t')

private theorem checkTWalkstarApp
    (s : HolFiniteMapExact Nat InferT) (n : Nat) (hw : tWfs s)
    (ts : List InferT) (tc : Nat)
    (h : ∀ x ∈ ts, checkT n (fun _ => False) (tWalkstar s x)) :
    checkT n (fun _ => False) (tWalkstar s (.app ts tc)) := by
  rw [(tWalkstarEqn1 s 0 ts tc hw).2, checkT_app]
  exact (checkTListForall n (fun _ => False) (ts.map (tWalkstar s))).mpr
    (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      exact h a ha)

private theorem tVars_lt_bound
    (s : HolFiniteMapExact Nat InferT) (n bound : Nat) (hw : tWfs s)
    (hdom : s.domain = {k : Nat | k < bound}) (x : InferT)
    (hcheck : checkT n (fun _ => False) (tWalkstar s x)) :
    ∀ v, tVars x v → v < bound := by
  intro v hv
  have hc : checkT n (fun v => v ∈ s.domain) x := by
    have h := tWalkstarUncheck s x n (fun _ => False) ⟨hcheck, hw⟩
    simpa using h
  have hvdom := (checkTTVars n (fun v => v ∈ s.domain) x hc) hv
  rw [hdom] at hvdom
  exact hvdom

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

private theorem addConstraintModelSuccess (l : LocErrInfo) (a b : InferT)
    (st : InferState) (s1 : HolFiniteMapExact Nat InferT)
    (huni : tUnifyModel st.subst a b = some s1) :
    addConstraintModel l a b st =
      ((.success () : Exc Unit (Option Locs × MlString)), { st with subst := s1 }) := by
  rw [addConstraintSuccess]
  exact ⟨rfl, s1, huni, rfl⟩

private theorem finishNoFresh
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
    (hrun : constrainOpModel l op ts' st =
      ((.success t' : Exc InferT (Option Locs × MlString)), st'))
    (hnext : st'.nextUvar = st.nextUvar)
    (hpureOp : pureAddConstraints st.subst xs st'.subst)
    (hBaseIgnored : pureAddConstraints s xs s)
    (hboundXs : ∀ p ∈ xs,
      (∀ x, tVars p.1 x → x < st'.nextUvar) ∧
      (∀ x, tVars p.2 x → x < st'.nextUvar))
    (htBase : t = convertT (tWalkstar s t')) :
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
  have hdomBase : s.domain = {k : Nat | k < st'.nextUvar} := by
    rw [hdomS, hnext]
  have hnextLe : st.nextUvar ≤ st'.nextUvar := by
    omega
  exact finishConstrainOpComplete n op ts t st constraints s ts' l
    ⟨hop, hsub, hdomSt, hdomS, hwSt, hmap, hcheckTs, hfreeT⟩
    t' st' xs s constraints hrun hnextLe hsub.1 hpureOp hBaseIgnored
    hdomBase hboundS (tCompatRefl s hwS) hboundXs htBase

private theorem finishFresh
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
    (t' : InferT) (st' : InferState) (xs : List (InferT × InferT))
    (hrun : constrainOpModel l op ts' st =
      ((.success t' : Exc InferT (Option Locs × MlString)), st'))
    (hnext : st'.nextUvar = st.nextUvar + 1)
    (hpureOp : pureAddConstraints st.subst xs st'.subst)
    (hwalkXsBase : ∀ p ∈ xs,
      tWalkstar (s.updateListEq [(st.nextUvar, unconvertT u)]) p.1 =
        tWalkstar (s.updateListEq [(st.nextUvar, unconvertT u)]) p.2)
    (hboundXs : ∀ p ∈ xs,
      (∀ x, tVars p.1 x → x < st'.nextUvar) ∧
      (∀ x, tVars p.2 x → x < st'.nextUvar))
    (htBase : t = convertT (tWalkstar
      (s.updateListEq [(st.nextUvar, unconvertT u)]) t')) :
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
  rcases hext with ⟨hwsBase, hpureFresh, hsubSBase, hsubStBase,
    hpureBase, hdomBaseExt, _, hgroundBase⟩
  have hdomBase : sBase.domain = {k : Nat | k < st'.nextUvar} := by
    rw [hnext]
    exact hdomBaseExt
  have hcompatBase : tCompat s sBase :=
    submapTCompat sBase s ⟨hwsBase, hsubSBase⟩
  have hwalkBase : ∀ p ∈ xs, tWalkstar sBase p.1 = tWalkstar sBase p.2 := by
    intro p hp
    simpa [sBase] using hwalkXsBase p hp
  have hBaseIgnored : pureAddConstraints sBase xs sBase :=
    pureAddConstraintsIgnore sBase xs ⟨hwsBase, hwalkBase⟩
  have hnextLe : st.nextUvar ≤ st'.nextUvar := by
    omega
  exact finishConstrainOpComplete n op ts t st constraints s ts' l
    ⟨hop, hsub, hdomSt, hdomS, hwSt, hmap, hcheckTs, hfreeT⟩
    t' st' xs sBase
    (constraints ++ [(.uvar st.nextUvar, unconvertT u)]) hrun hnextLe
    hpureBase hpureOp hBaseIgnored hdomBase hgroundBase hcompatBase
    hboundXs htBase

/-- Original `constrain_op_complete`: a declaratively typed primitive operator
application completes the checked inference substitutions to a successful
constrained operator and a compatible final substitution.  The substitution
and walkstar models are equal to HOL's definitions for well-formed
substitutions only; outside t_wfs HOL leaves t_unify/t_walkstar unspecified
and Lean makes a choice.  Length note: HOL is 203 lines from the Theorem line
through QED (890-1092); the Lean theorem and its case proof span 1,990 lines,
and with the private helper lemmas some 2,530 lines (about 12.5x), disclosed
over 2x. -/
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
        have hboundXs : ∀ p ∈ xs,
            (∀ x, tVars p.1 x → x < stM.nextUvar) ∧
            (∀ x, tVars p.2 x → x < stM.nextUvar) := by
          intro p hp
          rcases List.of_mem_zip hp with ⟨hxmem, hymem⟩
          constructor
          · intro x hx
            have hchk := hcheckTs (tWalkstar s p.1)
              (List.mem_map.mpr ⟨p.1, hxmem, rfl⟩)
            exact tVars_lt_bound s n st.nextUvar hwS hdomS p.1 hchk x hx
          · intro x hx
            have hchk := simpleArgsCheck hsimple n p.2 hymem
            exact absurd ((checkTTVars n (fun _ => False) p.2 hchk) hx) id
        exact finishConstrainOpComplete n op ts t st constraints s ts' l
          ⟨hop, hsub, hdomSt, hdomS, hwSt, hmap, hcheckTs, hfreeT⟩
          res stM xs s constraints hrunM (Nat.le_refl _) hsub.1 hmidXs hpureS
          hdomS hboundS (tCompatRefl s hwS) hboundXs htRes
      | false =>
        cases op
        case equality =>
          rw [← hmap] at hop
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hcheckTs (tWalkstar s a) (List.mem_map.mpr ⟨a, by simp, rfl⟩)
            have hbChk : checkT n (fun _ => False) (tWalkstar s b) :=
              hcheckTs (tWalkstar s b) (List.mem_map.mpr ⟨b, by simp, rfl⟩)
            have hwalkAB : tWalkstar s a = tWalkstar s b :=
              convertBiRemove (tWalkstar s a) (tWalkstar s b) n n
                ⟨hop.1, haChk, hbChk⟩
            have hcompatStS : tCompat st.subst s :=
              (pureAddConstraintsSuccess st.subst constraints s
                ⟨hwSt, hsub.1⟩).2.2.1
            obtain ⟨s1, huni, _⟩ :=
              tCompatUnifyModelComplete st.subst a b s ⟨hcompatStS, hwalkAB⟩
            let st1 : InferState := { st with subst := s1 }
            have hadd := addConstraintModelSuccess l a b st s1 huni
            have hrun : constrainOpModel l .equality [a, b] st =
                ((.success (.app [] 1) : Exc InferT (Option Locs × MlString)),
                  st1) := by
              simp [constrainOpModel, hq, hadd, ignoreBind, ret, st1]
            have hpureOp : pureAddConstraints st.subst [(a, b)] st1.subst := by
              simp [pureAddConstraints, huni, st1]
            have hBaseIgnored : pureAddConstraints s [(a, b)] s :=
              pureAddConstraintsIgnore s [(a, b)] ⟨hwS, by
                intro p hp
                simp only [List.mem_singleton] at hp
                subst p
                exact hwalkAB⟩
            have hboundXs : ∀ p ∈ [(a, b)],
                (∀ x, tVars p.1 x → x < st1.nextUvar) ∧
                (∀ x, tVars p.2 x → x < st1.nextUvar) := by
              intro p hp
              simp only [List.mem_singleton] at hp
              subst p
              constructor
              · exact tVars_lt_bound s n st1.nextUvar hwS hdomS a haChk
              · exact tVars_lt_bound s n st1.nextUvar hwS hdomS b hbChk
            have htBase : t = convertT (tWalkstar s (.app [] 1)) := by
              rw [hop.2, (tWalkstarEqn1 s 0 [] 1 hwS).2]
              simp [convertTEqn.2, Tbool]
            exact finishNoFresh n .equality ts t st constraints s [a, b] l hpreRe
              (.app [] 1) st1 [(a, b)] hrun rfl hpureOp hBaseIgnored
              hboundXs htBase
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case opassign =>
          rw [← hmap] at hop
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hcheckTs (tWalkstar s a) (List.mem_map.mpr ⟨a, by simp, rfl⟩)
            have hbChk : checkT n (fun _ => False) (tWalkstar s b) :=
              hcheckTs (tWalkstar s b) (List.mem_map.mpr ⟨b, by simp, rfl⟩)
            have htargetChk : checkT n (fun _ => False)
                (tWalkstar s (.app [b] 7)) :=
              checkTWalkstarApp s n hwS [b] 7 (by
                intro x hx
                simp only [List.mem_singleton] at hx
                subst x
                exact hbChk)
            have hconv : convertT (tWalkstar s a) =
                convertT (tWalkstar s (.app [b] 7)) := by
              rw [hop.1, (tWalkstarEqn1 s 0 [b] 7 hwS).2]
              simp [convertTEqn.2, Tref]
            have hwalk : tWalkstar s a = tWalkstar s (.app [b] 7) :=
              convertBiRemove (tWalkstar s a)
                (tWalkstar s (.app [b] 7)) n n
                ⟨hconv, haChk, htargetChk⟩
            have hcompatStS : tCompat st.subst s :=
              (pureAddConstraintsSuccess st.subst constraints s
                ⟨hwSt, hsub.1⟩).2.2.1
            obtain ⟨s1, huni, _⟩ :=
              tCompatUnifyModelComplete st.subst a (.app [b] 7) s
                ⟨hcompatStS, hwalk⟩
            let st1 : InferState := { st with subst := s1 }
            have hadd :=
              addConstraintModelSuccess l a (.app [b] 7) st s1 huni
            have hrun : constrainOpModel l .opassign [a, b] st =
                ((.success (.app [] 9) : Exc InferT (Option Locs × MlString)),
                  st1) := by
              simp [constrainOpModel, hq, hadd, ignoreBind, ret, st1]
            have hpureOp : pureAddConstraints st.subst
                [(a, .app [b] 7)] st1.subst := by
              simp [pureAddConstraints, huni, st1]
            have hBaseIgnored : pureAddConstraints s [(a, .app [b] 7)] s :=
              pureAddConstraintsIgnore s [(a, .app [b] 7)] ⟨hwS, by
                intro p hp
                simp only [List.mem_singleton] at hp
                subst p
                exact hwalk⟩
            have hboundXs : ∀ p ∈ [(a, .app [b] 7)],
                (∀ x, tVars p.1 x → x < st1.nextUvar) ∧
                (∀ x, tVars p.2 x → x < st1.nextUvar) := by
              intro p hp
              simp only [List.mem_singleton] at hp
              subst p
              constructor
              · exact tVars_lt_bound s n st1.nextUvar hwS hdomS a haChk
              · exact tVars_lt_bound s n st1.nextUvar hwS hdomS
                  (.app [b] 7) htargetChk
            have htBase : t = convertT (tWalkstar s (.app [] 9)) := by
              rw [hop.2, (tWalkstarEqn1 s 0 [] 9 hwS).2]
              simp [convertTEqn.2, Ttup]
            exact finishNoFresh n .opassign ts t st constraints s [a, b] l hpreRe
              (.app [] 9) st1 [(a, .app [b] 7)] hrun rfl hpureOp hBaseIgnored
              hboundXs htBase
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case aalloc =>
          rw [← hmap] at hop
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hcheckTs (tWalkstar s a) (List.mem_map.mpr ⟨a, by simp, rfl⟩)
            have hbChk : checkT n (fun _ => False) (tWalkstar s b) :=
              hcheckTs (tWalkstar s b) (List.mem_map.mpr ⟨b, by simp, rfl⟩)
            have htargetChk : checkT n (fun _ => False)
                (tWalkstar s (.app [] 5)) := by
              rw [(tWalkstarEqn1 s 0 [] 5 hwS).2]
              simp [checkT_app, checkTList_nil]
            have hconv : convertT (tWalkstar s a) =
                convertT (tWalkstar s (.app [] 5)) := by
              rw [hop.1, (tWalkstarEqn1 s 0 [] 5 hwS).2]
              simp [convertTEqn.2, Tint]
            have hwalk : tWalkstar s a = tWalkstar s (.app [] 5) :=
              convertBiRemove (tWalkstar s a)
                (tWalkstar s (.app [] 5)) n n
                ⟨hconv, haChk, htargetChk⟩
            have hcompatStS : tCompat st.subst s :=
              (pureAddConstraintsSuccess st.subst constraints s
                ⟨hwSt, hsub.1⟩).2.2.1
            obtain ⟨s1, huni, _⟩ :=
              tCompatUnifyModelComplete st.subst a (.app [] 5) s
                ⟨hcompatStS, hwalk⟩
            let st1 : InferState := { st with subst := s1 }
            have hadd :=
              addConstraintModelSuccess l a (.app [] 5) st s1 huni
            have hrun : constrainOpModel l .aalloc [a, b] st =
                ((.success (.app [b] 0) : Exc InferT (Option Locs × MlString)),
                  st1) := by
              simp [constrainOpModel, hq, hadd, ignoreBind, ret, st1]
            have hpureOp : pureAddConstraints st.subst
                [(a, .app [] 5)] st1.subst := by
              simp [pureAddConstraints, huni, st1]
            have hBaseIgnored : pureAddConstraints s [(a, .app [] 5)] s :=
              pureAddConstraintsIgnore s [(a, .app [] 5)] ⟨hwS, by
                intro p hp
                simp only [List.mem_singleton] at hp
                subst p
                exact hwalk⟩
            have hboundXs : ∀ p ∈ [(a, .app [] 5)],
                (∀ x, tVars p.1 x → x < st1.nextUvar) ∧
                (∀ x, tVars p.2 x → x < st1.nextUvar) := by
              intro p hp
              simp only [List.mem_singleton] at hp
              subst p
              constructor
              · exact tVars_lt_bound s n st1.nextUvar hwS hdomS a haChk
              · exact tVars_lt_bound s n st1.nextUvar hwS hdomS
                  (.app [] 5) htargetChk
            have htBase : t = convertT (tWalkstar s (.app [b] 0)) := by
              rw [hop.2, (tWalkstarEqn1 s 0 [b] 0 hwS).2]
              simp [convertTEqn.2, Tarray]
            exact finishNoFresh n .aalloc ts t st constraints s [a, b] l hpreRe
              (.app [b] 0) st1 [(a, .app [] 5)] hrun rfl hpureOp hBaseIgnored
              hboundXs htBase
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case aupdate =>
          rw [← hmap] at hop
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hcheckTs (tWalkstar s a) (List.mem_map.mpr ⟨a, by simp, rfl⟩)
            have hbChk : checkT n (fun _ => False) (tWalkstar s b) :=
              hcheckTs (tWalkstar s b) (List.mem_map.mpr ⟨b, by simp, rfl⟩)
            have hcChk : checkT n (fun _ => False) (tWalkstar s c) :=
              hcheckTs (tWalkstar s c) (List.mem_map.mpr ⟨c, by simp, rfl⟩)
            have htarget1Chk : checkT n (fun _ => False)
                (tWalkstar s (.app [c] 0)) :=
              checkTWalkstarApp s n hwS [c] 0 (by
                intro x hx
                simp only [List.mem_singleton] at hx
                subst x
                exact hcChk)
            have htarget2Chk : checkT n (fun _ => False)
                (tWalkstar s (.app [] 5)) := by
              rw [(tWalkstarEqn1 s 0 [] 5 hwS).2]
              simp [checkT_app, checkTList_nil]
            have hconv1 : convertT (tWalkstar s a) =
                convertT (tWalkstar s (.app [c] 0)) := by
              rw [hop.1, (tWalkstarEqn1 s 0 [c] 0 hwS).2]
              simp [convertTEqn.2, Tarray]
            have hwalk1 : tWalkstar s a = tWalkstar s (.app [c] 0) :=
              convertBiRemove (tWalkstar s a)
                (tWalkstar s (.app [c] 0)) n n
                ⟨hconv1, haChk, htarget1Chk⟩
            have hconv2 : convertT (tWalkstar s b) =
                convertT (tWalkstar s (.app [] 5)) := by
              rw [hop.2.1, (tWalkstarEqn1 s 0 [] 5 hwS).2]
              simp [convertTEqn.2, Tint]
            have hwalk2 : tWalkstar s b = tWalkstar s (.app [] 5) :=
              convertBiRemove (tWalkstar s b)
                (tWalkstar s (.app [] 5)) n n
                ⟨hconv2, hbChk, htarget2Chk⟩
            have hcompatStS : tCompat st.subst s :=
              (pureAddConstraintsSuccess st.subst constraints s
                ⟨hwSt, hsub.1⟩).2.2.1
            obtain ⟨s1, huni1, hcompat1S⟩ :=
              tCompatUnifyModelComplete st.subst a (.app [c] 0) s
                ⟨hcompatStS, hwalk1⟩
            obtain ⟨s2, huni2, _⟩ :=
              tCompatUnifyModelComplete s1 b (.app [] 5) s
                ⟨hcompat1S, hwalk2⟩
            let st1 : InferState := { st with subst := s1 }
            let st2 : InferState := { st with subst := s2 }
            have hadd1 :=
              addConstraintModelSuccess l a (.app [c] 0) st s1 huni1
            have hadd2 :=
              addConstraintModelSuccess l b (.app [] 5) st1 s2 huni2
            have hrun : constrainOpModel l .aupdate [a, b, c] st =
                ((.success (.app [] 9) : Exc InferT (Option Locs × MlString)),
                  st2) := by
              simp [constrainOpModel, hq, hadd1, hadd2, ignoreBind, ret,
                st1, st2]
            have hpureOp : pureAddConstraints st.subst
                [(a, .app [c] 0), (b, .app [] 5)] st2.subst := by
              simp [pureAddConstraints, huni1, huni2, st2]
            have hBaseIgnored : pureAddConstraints s
                [(a, .app [c] 0), (b, .app [] 5)] s :=
              pureAddConstraintsIgnore s _ ⟨hwS, by
                intro p hp
                simp only [List.mem_cons, List.not_mem_nil,
                  or_false] at hp
                rcases hp with rfl | rfl
                · exact hwalk1
                · exact hwalk2⟩
            have hpair1 : (∀ x, tVars a x → x < st2.nextUvar) ∧
                (∀ x, tVars (.app [c] 0) x → x < st2.nextUvar) :=
              ⟨tVars_lt_bound s n st2.nextUvar hwS hdomS a haChk,
                tVars_lt_bound s n st2.nextUvar hwS hdomS
                  (.app [c] 0) htarget1Chk⟩
            have hpair2 : (∀ x, tVars b x → x < st2.nextUvar) ∧
                (∀ x, tVars (.app [] 5) x → x < st2.nextUvar) :=
              ⟨tVars_lt_bound s n st2.nextUvar hwS hdomS b hbChk,
                tVars_lt_bound s n st2.nextUvar hwS hdomS
                  (.app [] 5) htarget2Chk⟩
            have hboundXs : ∀ p ∈ [(a, .app [c] 0), (b, .app [] 5)],
                (∀ x, tVars p.1 x → x < st2.nextUvar) ∧
                (∀ x, tVars p.2 x → x < st2.nextUvar) := by
              intro p hp
              simp only [List.mem_cons, List.not_mem_nil,
                or_false] at hp
              rcases hp with rfl | rfl
              · exact hpair1
              · exact hpair2
            have htBase : t = convertT (tWalkstar s (.app [] 9)) := by
              rw [hop.2.2, (tWalkstarEqn1 s 0 [] 9 hwS).2]
              simp [convertTEqn.2, Ttup]
            exact finishNoFresh n .aupdate ts t st constraints s [a, b, c]
              l hpreRe (.app [] 9) st2 [(a, .app [c] 0), (b, .app [] 5)]
              hrun rfl hpureOp hBaseIgnored hboundXs htBase
          · simp [typeOp] at hop
        case opderef =>
          rw [← hmap] at hop
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hcheckTs (tWalkstar s a) (List.mem_map.mpr ⟨a, by simp, rfl⟩)
            let sBase : HolFiniteMapExact Nat InferT :=
              s.updateListEq [(st.nextUvar, unconvertT t)]
            have hfreshNotDom : st.nextUvar ∉ s.domain := by
              rw [hdomS]
              simp
            have hnoneS : s.lookup st.nextUvar = none := by
              cases hs : s.lookup st.nextUvar with
              | none => rfl
              | some v =>
                have hmem : st.nextUvar ∈ s.domain := by
                  change s.lookup st.nextUvar ≠ none
                  rw [hs]
                  simp
                exact absurd hmem hfreshNotDom
            have hwsBase : tWfs sBase := by
              dsimp [sBase]
              exact tWfs_freshExtend s n hwS st.nextUvar t hfreeT
            have hsubBase : s.submap sBase := by
              dsimp [sBase]
              exact freshExtend_submap s st.nextUvar (unconvertT t) hnoneS
            have haWalkBase : tWalkstar sBase a = tWalkstar s a :=
              tWalkstar_fresh_component s sBase n hwsBase hsubBase a haChk
            have hfreshWalk : tWalkstar sBase (.uvar st.nextUvar) =
                unconvertT t := by
              dsimp [sBase]
              exact tWalkstar_freshExtend s n st.nextUvar t hwS hfreeT
            have htargetWalk : tWalkstar sBase
                (.app [InferT.uvar st.nextUvar] 7) =
                  .app [unconvertT t] 7 := by
              rw [(tWalkstarEqn1 sBase 0 [InferT.uvar st.nextUvar] 7
                hwsBase).2]
              simp [hfreshWalk]
            have haCheckedBase : checkT n (fun _ => False)
                (tWalkstar sBase a) := by
              rw [haWalkBase]
              exact haChk
            have htargetCheckedBase : checkT n (fun _ => False)
                (tWalkstar sBase (.app [InferT.uvar st.nextUvar] 7)) := by
              rw [htargetWalk, checkT_app]
              simpa [checkTList_cons, checkTList_nil] using
                checkFreevarsToCheckT n t () hfreeT
            have hconvBase : convertT (tWalkstar sBase a) =
                convertT (tWalkstar sBase
                  (.app [InferT.uvar st.nextUvar] 7)) := by
              rw [haWalkBase, htargetWalk, hop, convertTEqn.2]
              simp [checkFreevarsEmptyConvertUnconvertId t n hfreeT, Tref]
            have hwalkBase : tWalkstar sBase a =
                tWalkstar sBase (.app [InferT.uvar st.nextUvar] 7) :=
              convertBiRemove (tWalkstar sBase a)
                (tWalkstar sBase (.app [InferT.uvar st.nextUvar] 7)) n n
                ⟨hconvBase, haCheckedBase, htargetCheckedBase⟩
            have hcompatStS : tCompat st.subst s :=
              (pureAddConstraintsSuccess st.subst constraints s
                ⟨hwSt, hsub.1⟩).2.2.1
            have hcompatSBase : tCompat s sBase :=
              submapTCompat sBase s ⟨hwsBase, hsubBase⟩
            have hcompatStBase : tCompat st.subst sBase :=
              tCompatTrans st.subst s sBase ⟨hcompatStS, hcompatSBase⟩
            obtain ⟨s1, huni1, _⟩ :=
              tCompatUnifyModelComplete st.subst a
                (.app [InferT.uvar st.nextUvar] 7) sBase
                ⟨hcompatStBase, hwalkBase⟩
            let stFresh : InferState := { st with nextUvar := st.nextUvar + 1 }
            let st' : InferState :=
              { st with subst := s1, nextUvar := st.nextUvar + 1 }
            have hfreshSucc : HOLState.freshUvar
                (ε := Option Locs × MlString) st =
                ((.success (.uvar st.nextUvar) :
                  Exc InferT (Option Locs × MlString)), stFresh) :=
              (freshUvarSuccess st (.uvar st.nextUvar) stFresh).mpr
                ⟨rfl, rfl⟩
            have hadd := addConstraintModelSuccess l a
              (.app [InferT.uvar st.nextUvar] 7) stFresh s1
              (by simpa [stFresh] using huni1)
            have hrun : constrainOpModel l .opderef [a] st =
                ((.success (.uvar st.nextUvar) :
                  Exc InferT (Option Locs × MlString)), st') := by
              simp only [constrainOpModel, hq, Bool.false_eq_true, ite_false]
              rw [bindSuccess]
              refine ⟨.uvar st.nextUvar, stFresh, hfreshSucc, ?_⟩
              rw [ignoreBindSuccess]
              refine ⟨(), st', ?_, ?_⟩
              · simpa [stFresh, st'] using hadd
              · rw [retSuccess]
                exact ⟨rfl, rfl⟩
            have hpureOp : pureAddConstraints st.subst
                [(a, .app [InferT.uvar st.nextUvar] 7)] st'.subst := by
              simp [pureAddConstraints, huni1, st']
            have hwalkXsBase : ∀ p ∈
                [(a, .app [InferT.uvar st.nextUvar] 7)],
                tWalkstar (s.updateListEq
                    [(st.nextUvar, unconvertT t)]) p.1 =
                  tWalkstar (s.updateListEq
                    [(st.nextUvar, unconvertT t)]) p.2 := by
              intro p hp
              simp only [List.mem_singleton] at hp
              subst p
              simpa [sBase] using hwalkBase
            have hboundXs : ∀ p ∈
                [(a, .app [InferT.uvar st.nextUvar] 7)],
                (∀ x, tVars p.1 x → x < st'.nextUvar) ∧
                (∀ x, tVars p.2 x → x < st'.nextUvar) := by
              intro p hp
              simp only [List.mem_singleton] at hp
              subst p
              constructor
              · intro x hx
                have hx' := tVars_lt_bound s n st.nextUvar hwS hdomS a haChk x hx
                have hnextNu : st'.nextUvar = st.nextUvar + 1 := rfl
                omega
              · intro x hx
                have hx' : x ∈ Set.ofPred
                    (tVars (.app [InferT.uvar st.nextUvar] 7)) := hx
                rw [tVarsEqn.2.1 [InferT.uvar st.nextUvar] 7] at hx'
                simp only [Set.mem_sUnion, Set.mem_image, Set.mem_ofPred_eq]
                  at hx'
                rcases hx' with ⟨_, ⟨y, hy, rfl⟩, hyv⟩
                simp only [List.mem_singleton] at hy
                subst y
                have hyv' : x ∈ Set.ofPred (tVars (.uvar st.nextUvar)) := hyv
                rw [tVarsEqn.2.2] at hyv'
                have hxy : x = st.nextUvar := Set.mem_singleton_iff.mp hyv'
                have hnextNu : st'.nextUvar = st.nextUvar + 1 := rfl
                omega
            have htBase : t = convertT (tWalkstar
                (s.updateListEq [(st.nextUvar, unconvertT t)])
                (.uvar st.nextUvar)) := by
              have hwalkFresh := hfreshWalk
              dsimp [sBase] at hwalkFresh
              rw [hwalkFresh]
              exact (checkFreevarsEmptyConvertUnconvertId t n hfreeT).symm
            exact finishFresh n .opderef ts t st constraints s [a] l hpreRe
              t hfreeT (.uvar st.nextUvar) st'
              [(a, .app [InferT.uvar st.nextUvar] 7)] hrun rfl hpureOp
              hwalkXsBase hboundXs htBase
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case opapp =>
          rw [← hmap] at hop
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hcheckTs (tWalkstar s a) (List.mem_map.mpr ⟨a, by simp, rfl⟩)
            have hbChk : checkT n (fun _ => False) (tWalkstar s b) :=
              hcheckTs (tWalkstar s b) (List.mem_map.mpr ⟨b, by simp, rfl⟩)
            let sBase : HolFiniteMapExact Nat InferT :=
              s.updateListEq [(st.nextUvar, unconvertT t)]
            have hfreshNotDom : st.nextUvar ∉ s.domain := by
              rw [hdomS]
              simp
            have hnoneS : s.lookup st.nextUvar = none := by
              cases hs : s.lookup st.nextUvar with
              | none => rfl
              | some v =>
                have hmem : st.nextUvar ∈ s.domain := by
                  change s.lookup st.nextUvar ≠ none
                  rw [hs]
                  simp
                exact absurd hmem hfreshNotDom
            have hwsBase : tWfs sBase := by
              dsimp [sBase]
              exact tWfs_freshExtend s n hwS st.nextUvar t hfreeT
            have hsubBase : s.submap sBase := by
              dsimp [sBase]
              exact freshExtend_submap s st.nextUvar (unconvertT t) hnoneS
            have haWalkBase : tWalkstar sBase a = tWalkstar s a :=
              tWalkstar_fresh_component s sBase n hwsBase hsubBase a haChk
            have hbWalkBase : tWalkstar sBase b = tWalkstar s b :=
              tWalkstar_fresh_component s sBase n hwsBase hsubBase b hbChk
            have hfreshWalk : tWalkstar sBase (.uvar st.nextUvar) =
                unconvertT t := by
              dsimp [sBase]
              exact tWalkstar_freshExtend s n st.nextUvar t hwS hfreeT
            have htargetWalk : tWalkstar sBase
                (.app [b, InferT.uvar st.nextUvar] 4) =
                  .app [tWalkstar s b, unconvertT t] 4 := by
              rw [(tWalkstarEqn1 sBase 0 [b, InferT.uvar st.nextUvar] 4
                hwsBase).2]
              simp [hbWalkBase, hfreshWalk]
            have haCheckedBase : checkT n (fun _ => False)
                (tWalkstar sBase a) := by
              rw [haWalkBase]
              exact haChk
            have htargetCheckedBase : checkT n (fun _ => False)
                (tWalkstar sBase (.app [b, InferT.uvar st.nextUvar] 4)) := by
              rw [htargetWalk, checkT_app]
              have hunit : checkT n (fun _ => False) (tWalkstar s b) ∧
                  checkT n (fun _ => False) (unconvertT t) :=
                ⟨hbChk, checkFreevarsToCheckT n t () hfreeT⟩
              simpa [checkTList_cons, checkTList_nil] using hunit
            have hconvBase : convertT (tWalkstar sBase a) =
                convertT (tWalkstar sBase
                  (.app [b, InferT.uvar st.nextUvar] 4)) := by
              rw [haWalkBase, htargetWalk, hop, convertTEqn.2]
              simp [checkFreevarsEmptyConvertUnconvertId t n hfreeT, Tfn]
            have hwalkBase : tWalkstar sBase a =
                tWalkstar sBase (.app [b, InferT.uvar st.nextUvar] 4) :=
              convertBiRemove (tWalkstar sBase a)
                (tWalkstar sBase (.app [b, InferT.uvar st.nextUvar] 4)) n n
                ⟨hconvBase, haCheckedBase, htargetCheckedBase⟩
            have hcompatStS : tCompat st.subst s :=
              (pureAddConstraintsSuccess st.subst constraints s
                ⟨hwSt, hsub.1⟩).2.2.1
            have hcompatSBase : tCompat s sBase :=
              submapTCompat sBase s ⟨hwsBase, hsubBase⟩
            have hcompatStBase : tCompat st.subst sBase :=
              tCompatTrans st.subst s sBase ⟨hcompatStS, hcompatSBase⟩
            obtain ⟨s1, huni1, _⟩ :=
              tCompatUnifyModelComplete st.subst a
                (.app [b, InferT.uvar st.nextUvar] 4) sBase
                ⟨hcompatStBase, hwalkBase⟩
            let stFresh : InferState := { st with nextUvar := st.nextUvar + 1 }
            let st' : InferState :=
              { st with subst := s1, nextUvar := st.nextUvar + 1 }
            have hfreshSucc : HOLState.freshUvar
                (ε := Option Locs × MlString) st =
                ((.success (.uvar st.nextUvar) :
                  Exc InferT (Option Locs × MlString)), stFresh) :=
              (freshUvarSuccess st (.uvar st.nextUvar) stFresh).mpr
                ⟨rfl, rfl⟩
            have hadd := addConstraintModelSuccess l a
              (.app [b, InferT.uvar st.nextUvar] 4) stFresh s1
              (by simpa [stFresh] using huni1)
            have hrun : constrainOpModel l .opapp [a, b] st =
                ((.success (.uvar st.nextUvar) :
                  Exc InferT (Option Locs × MlString)), st') := by
              simp only [constrainOpModel, hq, Bool.false_eq_true, ite_false]
              rw [bindSuccess]
              refine ⟨.uvar st.nextUvar, stFresh, hfreshSucc, ?_⟩
              rw [ignoreBindSuccess]
              refine ⟨(), st', ?_, ?_⟩
              · simpa [stFresh, st'] using hadd
              · rw [retSuccess]
                exact ⟨rfl, rfl⟩
            have hpureOp : pureAddConstraints st.subst
                [(a, .app [b, InferT.uvar st.nextUvar] 4)] st'.subst := by
              simp [pureAddConstraints, huni1, st']
            have hwalkXsBase : ∀ p ∈
                [(a, .app [b, InferT.uvar st.nextUvar] 4)],
                tWalkstar (s.updateListEq
                    [(st.nextUvar, unconvertT t)]) p.1 =
                  tWalkstar (s.updateListEq
                    [(st.nextUvar, unconvertT t)]) p.2 := by
              intro p hp
              simp only [List.mem_singleton] at hp
              subst p
              simpa [sBase] using hwalkBase
            have hboundXs : ∀ p ∈
                [(a, .app [b, InferT.uvar st.nextUvar] 4)],
                (∀ x, tVars p.1 x → x < st'.nextUvar) ∧
                (∀ x, tVars p.2 x → x < st'.nextUvar) := by
              intro p hp
              simp only [List.mem_singleton] at hp
              subst p
              constructor
              · intro x hx
                have hx' := tVars_lt_bound s n st.nextUvar hwS hdomS a haChk x hx
                have hnextNu : st'.nextUvar = st.nextUvar + 1 := rfl
                omega
              · intro x hx
                have hx' : x ∈ Set.ofPred
                    (tVars (.app [b, InferT.uvar st.nextUvar] 4)) := hx
                rw [tVarsEqn.2.1 [b, InferT.uvar st.nextUvar] 4] at hx'
                simp only [Set.mem_sUnion, Set.mem_image, Set.mem_ofPred_eq]
                  at hx'
                rcases hx' with ⟨_, ⟨y, hy, rfl⟩, hyv⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                have hnextNu : st'.nextUvar = st.nextUvar + 1 := rfl
                rcases hy with hyb | hyf
                · rw [hyb] at hyv
                  have hbBound := tVars_lt_bound s n st.nextUvar hwS
                    hdomS b hbChk x hyv
                  omega
                · rw [hyf] at hyv
                  have hyv' : x ∈ Set.ofPred
                      (tVars (.uvar st.nextUvar)) := hyv
                  rw [tVarsEqn.2.2] at hyv'
                  have hxy := Set.mem_singleton_iff.mp hyv'
                  omega
            have htBase : t = convertT (tWalkstar
                (s.updateListEq [(st.nextUvar, unconvertT t)])
                (.uvar st.nextUvar)) := by
              have hwalkFresh := hfreshWalk
              dsimp [sBase] at hwalkFresh
              rw [hwalkFresh]
              exact (checkFreevarsEmptyConvertUnconvertId t n hfreeT).symm
            exact finishFresh n .opapp ts t st constraints s [a, b] l hpreRe
              t hfreeT (.uvar st.nextUvar) st'
              [(a, .app [b, InferT.uvar st.nextUvar] 4)] hrun rfl hpureOp
              hwalkXsBase hboundXs htBase
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case vsub =>
          rw [← hmap] at hop
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hcheckTs (tWalkstar s a) (List.mem_map.mpr ⟨a, by simp, rfl⟩)
            have hbChk : checkT n (fun _ => False) (tWalkstar s b) :=
              hcheckTs (tWalkstar s b) (List.mem_map.mpr ⟨b, by simp, rfl⟩)
            let sBase : HolFiniteMapExact Nat InferT :=
              s.updateListEq [(st.nextUvar, unconvertT t)]
            have hfreshNotDom : st.nextUvar ∉ s.domain := by
              rw [hdomS]
              simp
            have hnoneS : s.lookup st.nextUvar = none := by
              cases hs : s.lookup st.nextUvar with
              | none => rfl
              | some v =>
                have hmem : st.nextUvar ∈ s.domain := by
                  change s.lookup st.nextUvar ≠ none
                  rw [hs]
                  simp
                exact absurd hmem hfreshNotDom
            have hwsBase : tWfs sBase := by
              dsimp [sBase]
              exact tWfs_freshExtend s n hwS st.nextUvar t hfreeT
            have hsubBase : s.submap sBase := by
              dsimp [sBase]
              exact freshExtend_submap s st.nextUvar (unconvertT t) hnoneS
            have haWalkBase : tWalkstar sBase a = tWalkstar s a :=
              tWalkstar_fresh_component s sBase n hwsBase hsubBase a haChk
            have hbWalkBase : tWalkstar sBase b = tWalkstar s b :=
              tWalkstar_fresh_component s sBase n hwsBase hsubBase b hbChk
            have hfreshWalk : tWalkstar sBase (.uvar st.nextUvar) =
                unconvertT t := by
              dsimp [sBase]
              exact tWalkstar_freshExtend s n st.nextUvar t hwS hfreeT
            have htarget1Walk : tWalkstar sBase
                (.app [InferT.uvar st.nextUvar] 10) =
                  .app [unconvertT t] 10 := by
              rw [(tWalkstarEqn1 sBase 0 [InferT.uvar st.nextUvar] 10
                hwsBase).2]
              simp [hfreshWalk]
            have htarget2Walk : tWalkstar sBase (.app [] 5) =
                .app [] 5 := by
              rw [(tWalkstarEqn1 sBase 0 [] 5 hwsBase).2]
              simp
            have haCheckedBase : checkT n (fun _ => False)
                (tWalkstar sBase a) := by
              rw [haWalkBase]
              exact haChk
            have hbCheckedBase : checkT n (fun _ => False)
                (tWalkstar sBase b) := by
              rw [hbWalkBase]
              exact hbChk
            have htarget1CheckedBase : checkT n (fun _ => False)
                (tWalkstar sBase (.app [InferT.uvar st.nextUvar] 10)) := by
              rw [htarget1Walk, checkT_app]
              simpa [checkTList_cons, checkTList_nil] using
                checkFreevarsToCheckT n t () hfreeT
            have htarget2CheckedBase : checkT n (fun _ => False)
                (tWalkstar sBase (.app [] 5)) := by
              rw [htarget2Walk, checkT_app]
              simp [checkTList_nil]
            have hconv1 : convertT (tWalkstar sBase a) =
                convertT (tWalkstar sBase
                  (.app [InferT.uvar st.nextUvar] 10)) := by
              rw [haWalkBase, htarget1Walk, convertTEqn.2]
              simp only [List.map_cons, List.map_nil]
              rw [checkFreevarsEmptyConvertUnconvertId t n hfreeT]
              simpa [Tvector] using hop.2.symm
            have hconv2 : convertT (tWalkstar sBase b) =
                convertT (tWalkstar sBase (.app [] 5)) := by
              rw [hbWalkBase, htarget2Walk, hop.1, convertTEqn.2]
              simp [Tint]
            have hwalk1 : tWalkstar sBase a =
                tWalkstar sBase (.app [InferT.uvar st.nextUvar] 10) :=
              convertBiRemove (tWalkstar sBase a)
                (tWalkstar sBase (.app [InferT.uvar st.nextUvar] 10)) n n
                ⟨hconv1, haCheckedBase, htarget1CheckedBase⟩
            have hwalk2 : tWalkstar sBase b =
                tWalkstar sBase (.app [] 5) :=
              convertBiRemove (tWalkstar sBase b)
                (tWalkstar sBase (.app [] 5)) n n
                ⟨hconv2, hbCheckedBase, htarget2CheckedBase⟩
            have hcompatStS : tCompat st.subst s :=
              (pureAddConstraintsSuccess st.subst constraints s
                ⟨hwSt, hsub.1⟩).2.2.1
            have hcompatSBase : tCompat s sBase :=
              submapTCompat sBase s ⟨hwsBase, hsubBase⟩
            have hcompatStBase : tCompat st.subst sBase :=
              tCompatTrans st.subst s sBase ⟨hcompatStS, hcompatSBase⟩
            obtain ⟨s1, huni1, hcompat1Base⟩ :=
              tCompatUnifyModelComplete st.subst a
                (.app [InferT.uvar st.nextUvar] 10) sBase
                ⟨hcompatStBase, hwalk1⟩
            obtain ⟨s2, huni2, _⟩ :=
              tCompatUnifyModelComplete s1 b (.app [] 5) sBase
                ⟨hcompat1Base, hwalk2⟩
            let stFresh : InferState := { st with nextUvar := st.nextUvar + 1 }
            let st1 : InferState :=
              { st with subst := s1, nextUvar := st.nextUvar + 1 }
            let st2 : InferState :=
              { st with subst := s2, nextUvar := st.nextUvar + 1 }
            have hfreshSucc : HOLState.freshUvar
                (ε := Option Locs × MlString) st =
                ((.success (.uvar st.nextUvar) :
                  Exc InferT (Option Locs × MlString)), stFresh) :=
              (freshUvarSuccess st (.uvar st.nextUvar) stFresh).mpr
                ⟨rfl, rfl⟩
            have hadd1 := addConstraintModelSuccess l a
              (.app [InferT.uvar st.nextUvar] 10) stFresh s1
              (by simpa [stFresh] using huni1)
            have hadd2 := addConstraintModelSuccess l b
              (.app [] 5) st1 s2 huni2
            have hrun : constrainOpModel l .vsub [a, b] st =
                ((.success (.uvar st.nextUvar) :
                  Exc InferT (Option Locs × MlString)), st2) := by
              simp only [constrainOpModel, hq, Bool.false_eq_true, ite_false]
              rw [bindSuccess]
              refine ⟨.uvar st.nextUvar, stFresh, hfreshSucc, ?_⟩
              rw [ignoreBindSuccess]
              refine ⟨(), st1, ?_, ?_⟩
              · simpa [stFresh, st1] using hadd1
              · rw [ignoreBindSuccess]
                refine ⟨(), st2, ?_, ?_⟩
                · simpa [st1, st2] using hadd2
                · rw [retSuccess]
                  exact ⟨rfl, rfl⟩
            have hpureOp : pureAddConstraints st.subst
                [(a, .app [InferT.uvar st.nextUvar] 10),
                  (b, .app [] 5)] st2.subst := by
              simp [pureAddConstraints, huni1, huni2, st2]
            have hwalkXsBase : ∀ p ∈
                [(a, .app [InferT.uvar st.nextUvar] 10), (b, .app [] 5)],
                tWalkstar (s.updateListEq
                    [(st.nextUvar, unconvertT t)]) p.1 =
                  tWalkstar (s.updateListEq
                    [(st.nextUvar, unconvertT t)]) p.2 := by
              intro p hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with hp1 | hp2
              · rw [hp1]
                simpa [sBase] using hwalk1
              · rw [hp2]
                simpa [sBase] using hwalk2
            have hdomBaseFresh : sBase.domain = {k : Nat | k < st2.nextUvar} := by
              dsimp [sBase, st2]
              exact freshExtend_domain s st.nextUvar (unconvertT t) hdomS
            have hboundXs : ∀ p ∈
                [(a, .app [InferT.uvar st.nextUvar] 10), (b, .app [] 5)],
                (∀ x, tVars p.1 x → x < st2.nextUvar) ∧
                (∀ x, tVars p.2 x → x < st2.nextUvar) := by
              intro p hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with hp1 | hp2
              · rw [hp1]
                constructor
                · exact tVars_lt_bound sBase n st2.nextUvar hwsBase
                    hdomBaseFresh a haCheckedBase
                · exact tVars_lt_bound sBase n st2.nextUvar hwsBase
                    hdomBaseFresh (.app [InferT.uvar st.nextUvar] 10)
                    htarget1CheckedBase
              · rw [hp2]
                constructor
                · exact tVars_lt_bound sBase n st2.nextUvar hwsBase
                    hdomBaseFresh b hbCheckedBase
                · exact tVars_lt_bound sBase n st2.nextUvar hwsBase
                    hdomBaseFresh (.app [] 5) htarget2CheckedBase
            have htBase : t = convertT (tWalkstar
                (s.updateListEq [(st.nextUvar, unconvertT t)])
                (.uvar st.nextUvar)) := by
              have hwalkFresh := hfreshWalk
              dsimp [sBase] at hwalkFresh
              rw [hwalkFresh]
              exact (checkFreevarsEmptyConvertUnconvertId t n hfreeT).symm
            exact finishFresh n .vsub ts t st constraints s [a, b] l hpreRe
              t hfreeT (.uvar st.nextUvar) st2
              [(a, .app [InferT.uvar st.nextUvar] 10), (b, .app [] 5)]
              hrun rfl hpureOp hwalkXsBase hboundXs htBase
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case aallocEmpty =>
          rw [← hmap] at hop
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            rcases hop with ⟨hop, t2, htEq⟩
            have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hcheckTs (tWalkstar s a) (List.mem_map.mpr ⟨a, by simp, rfl⟩)
            have ht2Free : checkFreevars n [] t2 = true := by
              rw [htEq] at hfreeT
              simpa [Tarray, checkFreevars, checkFreevarsList] using hfreeT
            let sBase : HolFiniteMapExact Nat InferT :=
              s.updateListEq [(st.nextUvar, unconvertT t2)]
            have hfreshNotDom : st.nextUvar ∉ s.domain := by
              rw [hdomS]
              simp
            have hnoneS : s.lookup st.nextUvar = none := by
              cases hs : s.lookup st.nextUvar with
              | none => rfl
              | some v =>
                have hmem : st.nextUvar ∈ s.domain := by
                  change s.lookup st.nextUvar ≠ none
                  rw [hs]
                  simp
                exact absurd hmem hfreshNotDom
            have hwsBase : tWfs sBase := by
              dsimp [sBase]
              exact tWfs_freshExtend s n hwS st.nextUvar t2 ht2Free
            have hsubBase : s.submap sBase := by
              dsimp [sBase]
              exact freshExtend_submap s st.nextUvar (unconvertT t2) hnoneS
            have haWalkBase : tWalkstar sBase a = tWalkstar s a :=
              tWalkstar_fresh_component s sBase n hwsBase hsubBase a haChk
            have hfreshWalk : tWalkstar sBase (.uvar st.nextUvar) =
                unconvertT t2 := by
              dsimp [sBase]
              exact tWalkstar_freshExtend s n st.nextUvar t2 hwS ht2Free
            have htargetWalk : tWalkstar sBase (.app [] 9) =
                .app [] 9 := by
              rw [(tWalkstarEqn1 sBase 0 [] 9 hwsBase).2]
              simp
            have haCheckedBase : checkT n (fun _ => False)
                (tWalkstar sBase a) := by
              rw [haWalkBase]
              exact haChk
            have htargetCheckedBase : checkT n (fun _ => False)
                (tWalkstar sBase (.app [] 9)) := by
              rw [htargetWalk, checkT_app]
              simp [checkTList_nil]
            have hconv : convertT (tWalkstar sBase a) =
                convertT (tWalkstar sBase (.app [] 9)) := by
              rw [haWalkBase, htargetWalk, hop, convertTEqn.2]
              simp [Ttup]
            have hwalk : tWalkstar sBase a =
                tWalkstar sBase (.app [] 9) :=
              convertBiRemove (tWalkstar sBase a)
                (tWalkstar sBase (.app [] 9)) n n
                ⟨hconv, haCheckedBase, htargetCheckedBase⟩
            have hcompatStS : tCompat st.subst s :=
              (pureAddConstraintsSuccess st.subst constraints s
                ⟨hwSt, hsub.1⟩).2.2.1
            have hcompatSBase : tCompat s sBase :=
              submapTCompat sBase s ⟨hwsBase, hsubBase⟩
            have hcompatStBase : tCompat st.subst sBase :=
              tCompatTrans st.subst s sBase ⟨hcompatStS, hcompatSBase⟩
            obtain ⟨s1, huni1, _⟩ :=
              tCompatUnifyModelComplete st.subst a (.app [] 9) sBase
                ⟨hcompatStBase, hwalk⟩
            let stFresh : InferState := { st with nextUvar := st.nextUvar + 1 }
            let st' : InferState :=
              { st with subst := s1, nextUvar := st.nextUvar + 1 }
            have hfreshSucc : HOLState.freshUvar
                (ε := Option Locs × MlString) st =
                ((.success (.uvar st.nextUvar) :
                  Exc InferT (Option Locs × MlString)), stFresh) :=
              (freshUvarSuccess st (.uvar st.nextUvar) stFresh).mpr
                ⟨rfl, rfl⟩
            have hadd := addConstraintModelSuccess l a (.app [] 9) stFresh
              s1 (by simpa [stFresh] using huni1)
            have hrun : constrainOpModel l .aallocEmpty [a] st =
                ((.success (.app [InferT.uvar st.nextUvar] 0) :
                  Exc InferT (Option Locs × MlString)), st') := by
              simp only [constrainOpModel, hq, Bool.false_eq_true, ite_false]
              rw [bindSuccess]
              refine ⟨.uvar st.nextUvar, stFresh, hfreshSucc, ?_⟩
              rw [ignoreBindSuccess]
              refine ⟨(), st', ?_, ?_⟩
              · simpa [stFresh, st'] using hadd
              · rw [retSuccess]
                exact ⟨rfl, rfl⟩
            have hpureOp : pureAddConstraints st.subst
                [(a, .app [] 9)] st'.subst := by
              simp [pureAddConstraints, huni1, st']
            have hwalkXsBase : ∀ p ∈ [(a, .app [] 9)],
                tWalkstar (s.updateListEq
                    [(st.nextUvar, unconvertT t2)]) p.1 =
                  tWalkstar (s.updateListEq
                    [(st.nextUvar, unconvertT t2)]) p.2 := by
              intro p hp
              simp only [List.mem_singleton] at hp
              subst p
              simpa [sBase] using hwalk
            have hdomBaseFresh : sBase.domain = {k : Nat | k < st'.nextUvar} := by
              dsimp [sBase, st']
              exact freshExtend_domain s st.nextUvar (unconvertT t2) hdomS
            have hboundXs : ∀ p ∈ [(a, .app [] 9)],
                (∀ x, tVars p.1 x → x < st'.nextUvar) ∧
                (∀ x, tVars p.2 x → x < st'.nextUvar) := by
              intro p hp
              simp only [List.mem_singleton] at hp
              subst p
              constructor
              · exact tVars_lt_bound sBase n st'.nextUvar hwsBase
                  hdomBaseFresh a haCheckedBase
              · exact tVars_lt_bound sBase n st'.nextUvar hwsBase
                  hdomBaseFresh (.app [] 9) htargetCheckedBase
            have htBase : t = convertT (tWalkstar
                (s.updateListEq [(st.nextUvar, unconvertT t2)])
                (.app [InferT.uvar st.nextUvar] 0)) := by
              have hwsB : tWfs
                  (s.updateListEq [(st.nextUvar, unconvertT t2)]) := by
                dsimp [sBase] at hwsBase
                exact hwsBase
              have hwalkFresh : tWalkstar
                  (s.updateListEq [(st.nextUvar, unconvertT t2)])
                  (.uvar st.nextUvar) = unconvertT t2 := by
                dsimp [sBase] at hfreshWalk
                exact hfreshWalk
              rw [(tWalkstarEqn1 _ 0 [InferT.uvar st.nextUvar] 0 hwsB).2]
              simp only [List.map_cons, List.map_nil]
              rw [hwalkFresh, convertTEqn.2]
              simp [checkFreevarsEmptyConvertUnconvertId t2 n ht2Free]
              exact htEq
            exact finishFresh n .aallocEmpty ts t st constraints s [a] l hpreRe
              t2 ht2Free (.app [InferT.uvar st.nextUvar] 0) st'
              [(a, .app [] 9)] hrun rfl hpureOp hwalkXsBase hboundXs htBase
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case asub =>
          rw [← hmap] at hop
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hcheckTs (tWalkstar s a) (List.mem_map.mpr ⟨a, by simp, rfl⟩)
            have hbChk : checkT n (fun _ => False) (tWalkstar s b) :=
              hcheckTs (tWalkstar s b) (List.mem_map.mpr ⟨b, by simp, rfl⟩)
            let sBase : HolFiniteMapExact Nat InferT :=
              s.updateListEq [(st.nextUvar, unconvertT t)]
            have hfreshNotDom : st.nextUvar ∉ s.domain := by
              rw [hdomS]
              simp
            have hnoneS : s.lookup st.nextUvar = none := by
              cases hs : s.lookup st.nextUvar with
              | none => rfl
              | some v =>
                have hmem : st.nextUvar ∈ s.domain := by
                  change s.lookup st.nextUvar ≠ none
                  rw [hs]
                  simp
                exact absurd hmem hfreshNotDom
            have hwsBase : tWfs sBase := by
              dsimp [sBase]
              exact tWfs_freshExtend s n hwS st.nextUvar t hfreeT
            have hsubBase : s.submap sBase := by
              dsimp [sBase]
              exact freshExtend_submap s st.nextUvar (unconvertT t) hnoneS
            have haWalkBase : tWalkstar sBase a = tWalkstar s a :=
              tWalkstar_fresh_component s sBase n hwsBase hsubBase a haChk
            have hbWalkBase : tWalkstar sBase b = tWalkstar s b :=
              tWalkstar_fresh_component s sBase n hwsBase hsubBase b hbChk
            have hfreshWalk : tWalkstar sBase (.uvar st.nextUvar) =
                unconvertT t := by
              dsimp [sBase]
              exact tWalkstar_freshExtend s n st.nextUvar t hwS hfreeT
            have htarget1Walk : tWalkstar sBase
                (.app [InferT.uvar st.nextUvar] 0) =
                  .app [unconvertT t] 0 := by
              rw [(tWalkstarEqn1 sBase 0 [InferT.uvar st.nextUvar] 0
                hwsBase).2]
              simp [hfreshWalk]
            have htarget2Walk : tWalkstar sBase (.app [] 5) =
                .app [] 5 := by
              rw [(tWalkstarEqn1 sBase 0 [] 5 hwsBase).2]
              simp
            have haCheckedBase : checkT n (fun _ => False)
                (tWalkstar sBase a) := by
              rw [haWalkBase]
              exact haChk
            have hbCheckedBase : checkT n (fun _ => False)
                (tWalkstar sBase b) := by
              rw [hbWalkBase]
              exact hbChk
            have htarget1CheckedBase : checkT n (fun _ => False)
                (tWalkstar sBase (.app [InferT.uvar st.nextUvar] 0)) := by
              rw [htarget1Walk, checkT_app]
              simpa [checkTList_cons, checkTList_nil] using
                checkFreevarsToCheckT n t () hfreeT
            have htarget2CheckedBase : checkT n (fun _ => False)
                (tWalkstar sBase (.app [] 5)) := by
              rw [htarget2Walk, checkT_app]
              simp [checkTList_nil]
            have hconv1 : convertT (tWalkstar sBase a) =
                convertT (tWalkstar sBase
                  (.app [InferT.uvar st.nextUvar] 0)) := by
              rw [haWalkBase, htarget1Walk, convertTEqn.2]
              simp only [List.map_cons, List.map_nil]
              rw [checkFreevarsEmptyConvertUnconvertId t n hfreeT]
              simpa [Tarray] using hop.2.symm
            have hconv2 : convertT (tWalkstar sBase b) =
                convertT (tWalkstar sBase (.app [] 5)) := by
              rw [hbWalkBase, htarget2Walk, hop.1, convertTEqn.2]
              simp [Tint]
            have hwalk1 : tWalkstar sBase a =
                tWalkstar sBase (.app [InferT.uvar st.nextUvar] 0) :=
              convertBiRemove (tWalkstar sBase a)
                (tWalkstar sBase (.app [InferT.uvar st.nextUvar] 0)) n n
                ⟨hconv1, haCheckedBase, htarget1CheckedBase⟩
            have hwalk2 : tWalkstar sBase b =
                tWalkstar sBase (.app [] 5) :=
              convertBiRemove (tWalkstar sBase b)
                (tWalkstar sBase (.app [] 5)) n n
                ⟨hconv2, hbCheckedBase, htarget2CheckedBase⟩
            have hcompatStS : tCompat st.subst s :=
              (pureAddConstraintsSuccess st.subst constraints s
                ⟨hwSt, hsub.1⟩).2.2.1
            have hcompatSBase : tCompat s sBase :=
              submapTCompat sBase s ⟨hwsBase, hsubBase⟩
            have hcompatStBase : tCompat st.subst sBase :=
              tCompatTrans st.subst s sBase ⟨hcompatStS, hcompatSBase⟩
            obtain ⟨s1, huni1, hcompat1Base⟩ :=
              tCompatUnifyModelComplete st.subst a
                (.app [InferT.uvar st.nextUvar] 0) sBase
                ⟨hcompatStBase, hwalk1⟩
            obtain ⟨s2, huni2, _⟩ :=
              tCompatUnifyModelComplete s1 b (.app [] 5) sBase
                ⟨hcompat1Base, hwalk2⟩
            let stFresh : InferState := { st with nextUvar := st.nextUvar + 1 }
            let st1 : InferState :=
              { st with subst := s1, nextUvar := st.nextUvar + 1 }
            let st2 : InferState :=
              { st with subst := s2, nextUvar := st.nextUvar + 1 }
            have hfreshSucc : HOLState.freshUvar
                (ε := Option Locs × MlString) st =
                ((.success (.uvar st.nextUvar) :
                  Exc InferT (Option Locs × MlString)), stFresh) :=
              (freshUvarSuccess st (.uvar st.nextUvar) stFresh).mpr
                ⟨rfl, rfl⟩
            have hadd1 := addConstraintModelSuccess l a
              (.app [InferT.uvar st.nextUvar] 0) stFresh s1
              (by simpa [stFresh] using huni1)
            have hadd2 := addConstraintModelSuccess l b
              (.app [] 5) st1 s2 huni2
            have hrun : constrainOpModel l .asub [a, b] st =
                ((.success (.uvar st.nextUvar) :
                  Exc InferT (Option Locs × MlString)), st2) := by
              simp only [constrainOpModel, hq, Bool.false_eq_true, ite_false]
              rw [bindSuccess]
              refine ⟨.uvar st.nextUvar, stFresh, hfreshSucc, ?_⟩
              rw [ignoreBindSuccess]
              refine ⟨(), st1, ?_, ?_⟩
              · simpa [stFresh, st1] using hadd1
              · rw [ignoreBindSuccess]
                refine ⟨(), st2, ?_, ?_⟩
                · simpa [st1, st2] using hadd2
                · rw [retSuccess]
                  exact ⟨rfl, rfl⟩
            have hpureOp : pureAddConstraints st.subst
                [(a, .app [InferT.uvar st.nextUvar] 0),
                  (b, .app [] 5)] st2.subst := by
              simp [pureAddConstraints, huni1, huni2, st2]
            have hwalkXsBase : ∀ p ∈
                [(a, .app [InferT.uvar st.nextUvar] 0), (b, .app [] 5)],
                tWalkstar (s.updateListEq
                    [(st.nextUvar, unconvertT t)]) p.1 =
                  tWalkstar (s.updateListEq
                    [(st.nextUvar, unconvertT t)]) p.2 := by
              intro p hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with hp1 | hp2
              · rw [hp1]
                simpa [sBase] using hwalk1
              · rw [hp2]
                simpa [sBase] using hwalk2
            have hdomBaseFresh : sBase.domain = {k : Nat | k < st2.nextUvar} := by
              dsimp [sBase, st2]
              exact freshExtend_domain s st.nextUvar (unconvertT t) hdomS
            have hboundXs : ∀ p ∈
                [(a, .app [InferT.uvar st.nextUvar] 0), (b, .app [] 5)],
                (∀ x, tVars p.1 x → x < st2.nextUvar) ∧
                (∀ x, tVars p.2 x → x < st2.nextUvar) := by
              intro p hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with hp1 | hp2
              · rw [hp1]
                constructor
                · exact tVars_lt_bound sBase n st2.nextUvar hwsBase
                    hdomBaseFresh a haCheckedBase
                · exact tVars_lt_bound sBase n st2.nextUvar hwsBase
                    hdomBaseFresh (.app [InferT.uvar st.nextUvar] 0)
                    htarget1CheckedBase
              · rw [hp2]
                constructor
                · exact tVars_lt_bound sBase n st2.nextUvar hwsBase
                    hdomBaseFresh b hbCheckedBase
                · exact tVars_lt_bound sBase n st2.nextUvar hwsBase
                    hdomBaseFresh (.app [] 5) htarget2CheckedBase
            have htBase : t = convertT (tWalkstar
                (s.updateListEq [(st.nextUvar, unconvertT t)])
                (.uvar st.nextUvar)) := by
              have hwalkFresh := hfreshWalk
              dsimp [sBase] at hwalkFresh
              rw [hwalkFresh]
              exact (checkFreevarsEmptyConvertUnconvertId t n hfreeT).symm
            exact finishFresh n .asub ts t st constraints s [a, b] l hpreRe
              t hfreeT (.uvar st.nextUvar) st2
              [(a, .app [InferT.uvar st.nextUvar] 0), (b, .app [] 5)]
              hrun rfl hpureOp hwalkXsBase hboundXs htBase
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case vfromList =>
          rw [← hmap] at hop
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hcheckTs (tWalkstar s a) (List.mem_map.mpr ⟨a, by simp, rfl⟩)
            cases hta : tWalkstar s a with
            | uvar v =>
              rw [hta] at haChk
              simp at haChk
            | varDb k =>
              have hopt : typeOp .vfromList [convertT (.varDb k)] t := by
                rw [← hta]
                exact hop
              simp [convertTEqn.1, typeOp] at hopt
            | app args ctor =>
              cases args with
              | nil =>
                have hopt : typeOp .vfromList
                    [convertT (.app [] ctor)] t := by
                  rw [← hta]
                  exact hop
                simp [convertTEqn.2, typeOp] at hopt
              | cons x rest =>
                cases rest with
                | nil =>
                  have hopt : typeOp .vfromList
                      [convertT (.app [x] ctor)] t := by
                    rw [← hta]
                    exact hop
                  simp only [convertTEqn.2, List.map_cons, List.map_nil,
                    typeOp] at hopt
                  have haChk' : checkT n (fun _ => False) (.app [x] ctor) := by
                    rw [← hta]
                    exact haChk
                  rw [checkT_app] at haChk'
                  simp only [checkTList_cons, checkTList_nil] at haChk'
                  have hxChk : checkT n (fun _ => False) x := haChk'.1
                  have huFree : checkFreevars n [] (convertT x) = true :=
                    checkTToCheckFreevars n (fun _ => False) x hxChk
                  let sBase : HolFiniteMapExact Nat InferT :=
                    s.updateListEq [(st.nextUvar, unconvertT (convertT x))]
                  have hfreshNotDom : st.nextUvar ∉ s.domain := by
                    rw [hdomS]
                    simp
                  have hnoneS : s.lookup st.nextUvar = none := by
                    cases hs : s.lookup st.nextUvar with
                    | none => rfl
                    | some v =>
                      have hmem : st.nextUvar ∈ s.domain := by
                        change s.lookup st.nextUvar ≠ none
                        rw [hs]
                        simp
                      exact absurd hmem hfreshNotDom
                  have hwsBase : tWfs sBase := by
                    dsimp [sBase]
                    exact tWfs_freshExtend s n hwS st.nextUvar
                      (convertT x) huFree
                  have hsubBase : s.submap sBase := by
                    dsimp [sBase]
                    exact freshExtend_submap s st.nextUvar
                      (unconvertT (convertT x)) hnoneS
                  have haWalkBase : tWalkstar sBase a = tWalkstar s a :=
                    tWalkstar_fresh_component s sBase n hwsBase hsubBase a haChk
                  have hfreshWalk : tWalkstar sBase (.uvar st.nextUvar) =
                      unconvertT (convertT x) := by
                    dsimp [sBase]
                    exact tWalkstar_freshExtend s n st.nextUvar
                      (convertT x) hwS huFree
                  have htargetWalk : tWalkstar sBase
                      (.app [InferT.uvar st.nextUvar] 6) =
                        .app [unconvertT (convertT x)] 6 := by
                    rw [(tWalkstarEqn1 sBase 0
                      [InferT.uvar st.nextUvar] 6 hwsBase).2]
                    simp [hfreshWalk]
                  have haCheckedBase : checkT n (fun _ => False)
                      (tWalkstar sBase a) := by
                    rw [haWalkBase]
                    exact haChk
                  have htargetCheckedBase : checkT n (fun _ => False)
                      (tWalkstar sBase
                        (.app [InferT.uvar st.nextUvar] 6)) := by
                    rw [htargetWalk, checkT_app]
                    have hxUnconv : checkT n (fun _ => False)
                        (unconvertT (convertT x)) := by
                      rw [checkTEmptyUnconvertConvertId x n hxChk]
                      exact hxChk
                    simpa [checkTList_cons, checkTList_nil] using hxUnconv
                  have hconv : convertT (tWalkstar sBase a) =
                      convertT (tWalkstar sBase
                        (.app [InferT.uvar st.nextUvar] 6)) := by
                    rw [haWalkBase, htargetWalk, hta]
                    simp only [convertTEqn.2, List.map_cons, List.map_nil]
                    rw [hopt.1]
                    simp [checkFreevarsEmptyConvertUnconvertId (convertT x)
                      n huFree, TlistNum]
                  have hwalk : tWalkstar sBase a =
                      tWalkstar sBase (.app [InferT.uvar st.nextUvar] 6) :=
                    convertBiRemove (tWalkstar sBase a)
                      (tWalkstar sBase (.app [InferT.uvar st.nextUvar] 6))
                      n n ⟨hconv, haCheckedBase, htargetCheckedBase⟩
                  have hcompatStS : tCompat st.subst s :=
                    (pureAddConstraintsSuccess st.subst constraints s
                      ⟨hwSt, hsub.1⟩).2.2.1
                  have hcompatSBase : tCompat s sBase :=
                    submapTCompat sBase s ⟨hwsBase, hsubBase⟩
                  have hcompatStBase : tCompat st.subst sBase :=
                    tCompatTrans st.subst s sBase ⟨hcompatStS, hcompatSBase⟩
                  obtain ⟨s1, huni1, _⟩ :=
                    tCompatUnifyModelComplete st.subst a
                      (.app [InferT.uvar st.nextUvar] 6) sBase
                      ⟨hcompatStBase, hwalk⟩
                  let stFresh : InferState :=
                    { st with nextUvar := st.nextUvar + 1 }
                  let st' : InferState :=
                    { st with subst := s1, nextUvar := st.nextUvar + 1 }
                  have hfreshSucc : HOLState.freshUvar
                      (ε := Option Locs × MlString) st =
                      ((.success (.uvar st.nextUvar) :
                        Exc InferT (Option Locs × MlString)), stFresh) :=
                    (freshUvarSuccess st (.uvar st.nextUvar) stFresh).mpr
                      ⟨rfl, rfl⟩
                  have hadd := addConstraintModelSuccess l a
                    (.app [InferT.uvar st.nextUvar] 6) stFresh s1
                    (by simpa [stFresh] using huni1)
                  have hrun : constrainOpModel l .vfromList [a] st =
                      ((.success (.app [InferT.uvar st.nextUvar] 10) :
                        Exc InferT (Option Locs × MlString)), st') := by
                    simp only [constrainOpModel, hq, Bool.false_eq_true,
                      ite_false]
                    rw [bindSuccess]
                    refine ⟨.uvar st.nextUvar, stFresh, hfreshSucc, ?_⟩
                    rw [ignoreBindSuccess]
                    refine ⟨(), st', ?_, ?_⟩
                    · simpa [stFresh, st'] using hadd
                    · rw [retSuccess]
                      exact ⟨rfl, rfl⟩
                  have hpureOp : pureAddConstraints st.subst
                      [(a, .app [InferT.uvar st.nextUvar] 6)] st'.subst := by
                    simp [pureAddConstraints, huni1, st']
                  have hwalkXsBase : ∀ p ∈
                      [(a, .app [InferT.uvar st.nextUvar] 6)],
                      tWalkstar (s.updateListEq
                          [(st.nextUvar, unconvertT (convertT x))]) p.1 =
                        tWalkstar (s.updateListEq
                          [(st.nextUvar, unconvertT (convertT x))]) p.2 := by
                    intro p hp
                    simp only [List.mem_singleton] at hp
                    subst p
                    simpa [sBase] using hwalk
                  have hdomBaseFresh : sBase.domain =
                      {k : Nat | k < st'.nextUvar} := by
                    dsimp [sBase, st']
                    exact freshExtend_domain s st.nextUvar
                      (unconvertT (convertT x)) hdomS
                  have hboundXs : ∀ p ∈
                      [(a, .app [InferT.uvar st.nextUvar] 6)],
                      (∀ x, tVars p.1 x → x < st'.nextUvar) ∧
                      (∀ x, tVars p.2 x → x < st'.nextUvar) := by
                    intro p hp
                    simp only [List.mem_singleton] at hp
                    subst p
                    constructor
                    · exact tVars_lt_bound sBase n st'.nextUvar hwsBase
                        hdomBaseFresh a haCheckedBase
                    · exact tVars_lt_bound sBase n st'.nextUvar hwsBase
                        hdomBaseFresh (.app [InferT.uvar st.nextUvar] 6)
                        htargetCheckedBase
                  have htBase : t = convertT (tWalkstar
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                      (.app [InferT.uvar st.nextUvar] 10)) := by
                    have hwsB : tWfs (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))]) := by
                      dsimp [sBase] at hwsBase
                      exact hwsBase
                    have hwalkFresh : tWalkstar (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                        (.uvar st.nextUvar) = unconvertT (convertT x) := by
                      dsimp [sBase] at hfreshWalk
                      exact hfreshWalk
                    rw [(tWalkstarEqn1 _ 0 [InferT.uvar st.nextUvar] 10
                      hwsB).2]
                    simp only [List.map_cons, List.map_nil]
                    rw [hwalkFresh, convertTEqn.2]
                    simp only [List.map_cons, List.map_nil]
                    rw [checkFreevarsEmptyConvertUnconvertId (convertT x)
                      n huFree]
                    simpa [Tvector] using hopt.2
                  exact finishFresh n .vfromList ts t st constraints s [a]
                    l hpreRe (convertT x) huFree
                    (.app [InferT.uvar st.nextUvar] 10) st'
                    [(a, .app [InferT.uvar st.nextUvar] 6)]
                    hrun rfl hpureOp hwalkXsBase hboundXs htBase
                | cons y rest2 =>
                  have hopt : typeOp .vfromList
                      [convertT (tWalkstar s a)] t := hop
                  rw [hta] at hopt
                  simp [convertTEqn.2, typeOp] at hopt
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case vlength =>
          rw [← hmap] at hop
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hcheckTs (tWalkstar s a) (List.mem_map.mpr ⟨a, by simp, rfl⟩)
            cases hta : tWalkstar s a with
            | uvar v =>
              rw [hta] at haChk
              simp at haChk
            | varDb k =>
              have hopt : typeOp .vlength [convertT (.varDb k)] t := by
                rw [← hta]
                exact hop
              simp [convertTEqn.1, typeOp] at hopt
            | app args ctor =>
              cases args with
              | nil =>
                have hopt : typeOp .vlength
                    [convertT (.app [] ctor)] t := by
                  rw [← hta]
                  exact hop
                simp [convertTEqn.2, typeOp] at hopt
              | cons x rest =>
                cases rest with
                | nil =>
                  have hopt : typeOp .vlength
                      [convertT (.app [x] ctor)] t := by
                    rw [← hta]
                    exact hop
                  simp only [convertTEqn.2, List.map_cons, List.map_nil,
                    typeOp] at hopt
                  have haChk' : checkT n (fun _ => False) (.app [x] ctor) := by
                    rw [← hta]
                    exact haChk
                  rw [checkT_app] at haChk'
                  simp only [checkTList_cons, checkTList_nil] at haChk'
                  have hxChk : checkT n (fun _ => False) x := haChk'.1
                  have huFree : checkFreevars n [] (convertT x) = true :=
                    checkTToCheckFreevars n (fun _ => False) x hxChk
                  obtain ⟨_, hwsBase, hsubBase, hfreshWalk, hdomBaseFresh⟩ :=
                    freshFacts s n st.nextUvar (convertT x) hwS hdomS huFree
                  have haWalkBase : tWalkstar
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                      a = tWalkstar s a :=
                    tWalkstar_fresh_component s _
                      n hwsBase hsubBase a haChk
                  have htargetWalk : tWalkstar
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                      (.app [InferT.uvar st.nextUvar] 10) =
                        .app [unconvertT (convertT x)] 10 := by
                    rw [(tWalkstarEqn1 _ 0
                      [InferT.uvar st.nextUvar] 10 hwsBase).2]
                    simp [hfreshWalk]
                  have haCheckedBase : checkT n (fun _ => False)
                      (tWalkstar (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))]) a) := by
                    rw [haWalkBase]
                    exact haChk
                  have htargetCheckedBase : checkT n (fun _ => False)
                      (tWalkstar (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                        (.app [InferT.uvar st.nextUvar] 10)) := by
                    rw [htargetWalk, checkT_app]
                    have hxUnconv : checkT n (fun _ => False)
                        (unconvertT (convertT x)) := by
                      rw [checkTEmptyUnconvertConvertId x n hxChk]
                      exact hxChk
                    simpa [checkTList_cons, checkTList_nil] using hxUnconv
                  have hconv : convertT (tWalkstar
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))]) a) =
                      convertT (tWalkstar (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                        (.app [InferT.uvar st.nextUvar] 10)) := by
                    rw [haWalkBase, htargetWalk, hta]
                    simp only [convertTEqn.2, List.map_cons, List.map_nil]
                    rw [hopt.1]
                    simp [checkFreevarsEmptyConvertUnconvertId (convertT x)
                      n huFree, TvectorNum]
                  have hwalk : tWalkstar (s.updateListEq
                      [(st.nextUvar, unconvertT (convertT x))]) a =
                      tWalkstar (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                        (.app [InferT.uvar st.nextUvar] 10) :=
                    convertBiRemove (tWalkstar _ a) (tWalkstar _ _) n n
                      ⟨hconv, haCheckedBase, htargetCheckedBase⟩
                  have hcompatStS : tCompat st.subst s :=
                    (pureAddConstraintsSuccess st.subst constraints s
                      ⟨hwSt, hsub.1⟩).2.2.1
                  have hcompatSBase : tCompat s (s.updateListEq
                      [(st.nextUvar, unconvertT (convertT x))]) :=
                    submapTCompat _ s ⟨hwsBase, hsubBase⟩
                  have hcompatStBase : tCompat st.subst (s.updateListEq
                      [(st.nextUvar, unconvertT (convertT x))]) :=
                    tCompatTrans st.subst s _ ⟨hcompatStS, hcompatSBase⟩
                  obtain ⟨s1, huni1, _⟩ :=
                    tCompatUnifyModelComplete st.subst a
                      (.app [InferT.uvar st.nextUvar] 10)
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                      ⟨hcompatStBase, hwalk⟩
                  let stFresh : InferState :=
                    { st with nextUvar := st.nextUvar + 1 }
                  let st' : InferState :=
                    { st with subst := s1, nextUvar := st.nextUvar + 1 }
                  have hfreshSucc : HOLState.freshUvar
                      (ε := Option Locs × MlString) st =
                      ((.success (.uvar st.nextUvar) :
                        Exc InferT (Option Locs × MlString)), stFresh) :=
                    (freshUvarSuccess st (.uvar st.nextUvar) stFresh).mpr
                      ⟨rfl, rfl⟩
                  have hadd := addConstraintModelSuccess l a
                    (.app [InferT.uvar st.nextUvar] 10) stFresh s1
                    (by simpa [stFresh] using huni1)
                  have hrun : constrainOpModel l .vlength [a] st =
                      ((.success (.app [] 5) :
                        Exc InferT (Option Locs × MlString)), st') := by
                    simp only [constrainOpModel, hq, Bool.false_eq_true,
                      ite_false]
                    rw [bindSuccess]
                    refine ⟨.uvar st.nextUvar, stFresh, hfreshSucc, ?_⟩
                    rw [ignoreBindSuccess]
                    refine ⟨(), st', ?_, ?_⟩
                    · simpa [stFresh, st'] using hadd
                    · rw [retSuccess]
                      exact ⟨rfl, rfl⟩
                  have hpureOp : pureAddConstraints st.subst
                      [(a, .app [InferT.uvar st.nextUvar] 10)] st'.subst := by
                    simp [pureAddConstraints, huni1, st']
                  have hwalkXsBase : ∀ p ∈
                      [(a, .app [InferT.uvar st.nextUvar] 10)],
                      tWalkstar (s.updateListEq
                          [(st.nextUvar, unconvertT (convertT x))]) p.1 =
                        tWalkstar (s.updateListEq
                          [(st.nextUvar, unconvertT (convertT x))]) p.2 := by
                    intro p hp
                    simp only [List.mem_singleton] at hp
                    subst p
                    exact hwalk
                  have hdomB : (s.updateListEq
                      [(st.nextUvar, unconvertT (convertT x))]).domain =
                        {k : Nat | k < st'.nextUvar} := by
                    simpa [st'] using hdomBaseFresh
                  have hboundXs : ∀ p ∈
                      [(a, .app [InferT.uvar st.nextUvar] 10)],
                      (∀ x, tVars p.1 x → x < st'.nextUvar) ∧
                      (∀ x, tVars p.2 x → x < st'.nextUvar) := by
                    intro p hp
                    simp only [List.mem_singleton] at hp
                    subst p
                    constructor
                    · exact tVars_lt_bound _ n st'.nextUvar hwsBase hdomB
                        a haCheckedBase
                    · exact tVars_lt_bound _ n st'.nextUvar hwsBase hdomB
                        (.app [InferT.uvar st.nextUvar] 10)
                        htargetCheckedBase
                  have htBase : t = convertT (tWalkstar
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                      (.app [] 5)) := by
                    rw [hopt.2, (tWalkstarEqn1 _ 0 [] 5 hwsBase).2]
                    simp [convertTEqn.2, Tint]
                  exact finishFresh n .vlength ts t st constraints s [a]
                    l hpreRe (convertT x) huFree (.app [] 5) st'
                    [(a, .app [InferT.uvar st.nextUvar] 10)]
                    hrun rfl hpureOp hwalkXsBase hboundXs htBase
                | cons y rest2 =>
                  have hopt : typeOp .vlength
                      [convertT (tWalkstar s a)] t := hop
                  rw [hta] at hopt
                  simp [convertTEqn.2, typeOp] at hopt
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case opref =>
          rw [← hmap] at hop
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            have hrun : constrainOpModel l .opref [a] st =
                ((.success (.app [a] 7) : Exc InferT (Option Locs × MlString)),
                  st) := by
              simp [constrainOpModel, hq, ret]
            have htBase : t = convertT (tWalkstar s (.app [a] 7)) := by
              rw [hop]
              rw [(tWalkstarEqn1 s 0 [a] 7 hwS).2]
              simp [convertTEqn.2, Tref]
            exact finishNoFresh n .opref ts t st constraints s [a] l hpreRe
              (.app [a] 7) st [] hrun rfl (by simp [pureAddConstraints])
              (by simp [pureAddConstraints]) (by simp) htBase
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case alength =>
          rw [← hmap] at hop
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hcheckTs (tWalkstar s a) (List.mem_map.mpr ⟨a, by simp, rfl⟩)
            cases hta : tWalkstar s a with
            | uvar v =>
              rw [hta] at haChk
              simp at haChk
            | varDb k =>
              have hopt : typeOp .alength [convertT (.varDb k)] t := by
                rw [← hta]
                exact hop
              simp [convertTEqn.1, typeOp] at hopt
            | app args ctor =>
              cases args with
              | nil =>
                have hopt : typeOp .alength
                    [convertT (.app [] ctor)] t := by
                  rw [← hta]
                  exact hop
                simp [convertTEqn.2, typeOp] at hopt
              | cons x rest =>
                cases rest with
                | nil =>
                  have hopt : typeOp .alength
                      [convertT (.app [x] ctor)] t := by
                    rw [← hta]
                    exact hop
                  simp only [convertTEqn.2, List.map_cons, List.map_nil,
                    typeOp] at hopt
                  have haChk' : checkT n (fun _ => False) (.app [x] ctor) := by
                    rw [← hta]
                    exact haChk
                  rw [checkT_app] at haChk'
                  simp only [checkTList_cons, checkTList_nil] at haChk'
                  have hxChk : checkT n (fun _ => False) x := haChk'.1
                  have huFree : checkFreevars n [] (convertT x) = true :=
                    checkTToCheckFreevars n (fun _ => False) x hxChk
                  obtain ⟨_, hwsBase, hsubBase, hfreshWalk, hdomBaseFresh⟩ :=
                    freshFacts s n st.nextUvar (convertT x) hwS hdomS huFree
                  have haWalkBase : tWalkstar
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                      a = tWalkstar s a :=
                    tWalkstar_fresh_component s _
                      n hwsBase hsubBase a haChk
                  have htargetWalk : tWalkstar
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                      (.app [InferT.uvar st.nextUvar] 0) =
                        .app [unconvertT (convertT x)] 0 := by
                    rw [(tWalkstarEqn1 _ 0
                      [InferT.uvar st.nextUvar] 0 hwsBase).2]
                    simp [hfreshWalk]
                  have haCheckedBase : checkT n (fun _ => False)
                      (tWalkstar (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))]) a) := by
                    rw [haWalkBase]
                    exact haChk
                  have htargetCheckedBase : checkT n (fun _ => False)
                      (tWalkstar (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                        (.app [InferT.uvar st.nextUvar] 0)) := by
                    rw [htargetWalk, checkT_app]
                    have hxUnconv : checkT n (fun _ => False)
                        (unconvertT (convertT x)) := by
                      rw [checkTEmptyUnconvertConvertId x n hxChk]
                      exact hxChk
                    simpa [checkTList_cons, checkTList_nil] using hxUnconv
                  have hconv : convertT (tWalkstar
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))]) a) =
                      convertT (tWalkstar (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                        (.app [InferT.uvar st.nextUvar] 0)) := by
                    rw [haWalkBase, htargetWalk, hta]
                    simp only [convertTEqn.2, List.map_cons, List.map_nil]
                    rw [hopt.1]
                    simp [checkFreevarsEmptyConvertUnconvertId (convertT x)
                      n huFree, TarrayNum]
                  have hwalk : tWalkstar (s.updateListEq
                      [(st.nextUvar, unconvertT (convertT x))]) a =
                      tWalkstar (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                        (.app [InferT.uvar st.nextUvar] 0) :=
                    convertBiRemove (tWalkstar _ a) (tWalkstar _ _) n n
                      ⟨hconv, haCheckedBase, htargetCheckedBase⟩
                  have hcompatStS : tCompat st.subst s :=
                    (pureAddConstraintsSuccess st.subst constraints s
                      ⟨hwSt, hsub.1⟩).2.2.1
                  have hcompatSBase : tCompat s (s.updateListEq
                      [(st.nextUvar, unconvertT (convertT x))]) :=
                    submapTCompat _ s ⟨hwsBase, hsubBase⟩
                  have hcompatStBase : tCompat st.subst (s.updateListEq
                      [(st.nextUvar, unconvertT (convertT x))]) :=
                    tCompatTrans st.subst s _ ⟨hcompatStS, hcompatSBase⟩
                  obtain ⟨s1, huni1, _⟩ :=
                    tCompatUnifyModelComplete st.subst a
                      (.app [InferT.uvar st.nextUvar] 0)
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                      ⟨hcompatStBase, hwalk⟩
                  let stFresh : InferState :=
                    { st with nextUvar := st.nextUvar + 1 }
                  let st' : InferState :=
                    { st with subst := s1, nextUvar := st.nextUvar + 1 }
                  have hfreshSucc : HOLState.freshUvar
                      (ε := Option Locs × MlString) st =
                      ((.success (.uvar st.nextUvar) :
                        Exc InferT (Option Locs × MlString)), stFresh) :=
                    (freshUvarSuccess st (.uvar st.nextUvar) stFresh).mpr
                      ⟨rfl, rfl⟩
                  have hadd := addConstraintModelSuccess l a
                    (.app [InferT.uvar st.nextUvar] 0) stFresh s1
                    (by simpa [stFresh] using huni1)
                  have hrun : constrainOpModel l .alength [a] st =
                      ((.success (.app [] 5) :
                        Exc InferT (Option Locs × MlString)), st') := by
                    simp only [constrainOpModel, hq, Bool.false_eq_true,
                      ite_false]
                    rw [bindSuccess]
                    refine ⟨.uvar st.nextUvar, stFresh, hfreshSucc, ?_⟩
                    rw [ignoreBindSuccess]
                    refine ⟨(), st', ?_, ?_⟩
                    · simpa [stFresh, st'] using hadd
                    · rw [retSuccess]
                      exact ⟨rfl, rfl⟩
                  have hpureOp : pureAddConstraints st.subst
                      [(a, .app [InferT.uvar st.nextUvar] 0)] st'.subst := by
                    simp [pureAddConstraints, huni1, st']
                  have hwalkXsBase : ∀ p ∈
                      [(a, .app [InferT.uvar st.nextUvar] 0)],
                      tWalkstar (s.updateListEq
                          [(st.nextUvar, unconvertT (convertT x))]) p.1 =
                        tWalkstar (s.updateListEq
                          [(st.nextUvar, unconvertT (convertT x))]) p.2 := by
                    intro p hp
                    simp only [List.mem_singleton] at hp
                    subst p
                    exact hwalk
                  have hdomB : (s.updateListEq
                      [(st.nextUvar, unconvertT (convertT x))]).domain =
                        {k : Nat | k < st'.nextUvar} := by
                    simpa [st'] using hdomBaseFresh
                  have hboundXs : ∀ p ∈
                      [(a, .app [InferT.uvar st.nextUvar] 0)],
                      (∀ x, tVars p.1 x → x < st'.nextUvar) ∧
                      (∀ x, tVars p.2 x → x < st'.nextUvar) := by
                    intro p hp
                    simp only [List.mem_singleton] at hp
                    subst p
                    constructor
                    · exact tVars_lt_bound _ n st'.nextUvar hwsBase hdomB
                        a haCheckedBase
                    · exact tVars_lt_bound _ n st'.nextUvar hwsBase hdomB
                        (.app [InferT.uvar st.nextUvar] 0)
                        htargetCheckedBase
                  have htBase : t = convertT (tWalkstar
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                      (.app [] 5)) := by
                    rw [hopt.2, (tWalkstarEqn1 _ 0 [] 5 hwsBase).2]
                    simp [convertTEqn.2, Tint]
                  exact finishFresh n .alength ts t st constraints s [a]
                    l hpreRe (convertT x) huFree (.app [] 5) st'
                    [(a, .app [InferT.uvar st.nextUvar] 0)]
                    hrun rfl hpureOp hwalkXsBase hboundXs htBase
                | cons y rest2 =>
                  have hopt : typeOp .alength
                      [convertT (tWalkstar s a)] t := hop
                  rw [hta] at hopt
                  simp [convertTEqn.2, typeOp] at hopt
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case listAppend =>
          rw [← hmap] at hop
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          · simp [typeOp] at hop
          · simp [typeOp] at hop
          · simp only [List.map_cons, List.map_nil, typeOp] at hop
            have haChk : checkT n (fun _ => False) (tWalkstar s a) :=
              hcheckTs (tWalkstar s a) (List.mem_map.mpr ⟨a, by simp, rfl⟩)
            have hbChk : checkT n (fun _ => False) (tWalkstar s b) :=
              hcheckTs (tWalkstar s b) (List.mem_map.mpr ⟨b, by simp, rfl⟩)
            cases hta : tWalkstar s a with
            | uvar v =>
              rw [hta] at haChk
              simp at haChk
            | varDb k =>
              have hopt : typeOp .listAppend
                  [convertT (.varDb k), convertT (tWalkstar s b)] t := by
                rw [← hta]
                exact hop
              simp [convertTEqn.1, typeOp] at hopt
            | app args ctor =>
              cases args with
              | nil =>
                have hopt : typeOp .listAppend
                    [convertT (.app [] ctor),
                      convertT (tWalkstar s b)] t := by
                  rw [← hta]
                  exact hop
                simp [convertTEqn.2, typeOp] at hopt
              | cons x rest =>
                cases rest with
                | nil =>
                  have hopt : typeOp .listAppend
                      [convertT (.app [x] ctor),
                        convertT (tWalkstar s b)] t := by
                    rw [← hta]
                    exact hop
                  simp only [convertTEqn.2, List.map_cons, List.map_nil,
                    typeOp] at hopt
                  rcases hopt with ⟨hctor, hbeq, ht⟩
                  have haChk' : checkT n (fun _ => False) (.app [x] ctor) := by
                    rw [← hta]
                    exact haChk
                  rw [checkT_app] at haChk'
                  simp only [checkTList_cons, checkTList_nil] at haChk'
                  have hxChk : checkT n (fun _ => False) x := haChk'.1
                  have huFree : checkFreevars n [] (convertT x) = true :=
                    checkTToCheckFreevars n (fun _ => False) x hxChk
                  obtain ⟨_, hwsBase, hsubBase, hfreshWalk, hdomBaseFresh⟩ :=
                    freshFacts s n st.nextUvar (convertT x) hwS hdomS huFree
                  have haWalkBase : tWalkstar
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                      a = tWalkstar s a :=
                    tWalkstar_fresh_component s _
                      n hwsBase hsubBase a haChk
                  have hbWalkBase : tWalkstar
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                      b = tWalkstar s b :=
                    tWalkstar_fresh_component s _
                      n hwsBase hsubBase b hbChk
                  have htargetWalk : tWalkstar
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                      (.app [InferT.uvar st.nextUvar] 6) =
                        .app [unconvertT (convertT x)] 6 := by
                    rw [(tWalkstarEqn1 _ 0
                      [InferT.uvar st.nextUvar] 6 hwsBase).2]
                    simp [hfreshWalk]
                  have haCheckedBase : checkT n (fun _ => False)
                      (tWalkstar (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))]) a) := by
                    rw [haWalkBase]
                    exact haChk
                  have hbCheckedBase : checkT n (fun _ => False)
                      (tWalkstar (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))]) b) := by
                    rw [hbWalkBase]
                    exact hbChk
                  have htargetCheckedBase : checkT n (fun _ => False)
                      (tWalkstar (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                        (.app [InferT.uvar st.nextUvar] 6)) := by
                    rw [htargetWalk, checkT_app]
                    have hxUnconv : checkT n (fun _ => False)
                        (unconvertT (convertT x)) := by
                      rw [checkTEmptyUnconvertConvertId x n hxChk]
                      exact hxChk
                    simpa [checkTList_cons, checkTList_nil] using hxUnconv
                  have hconvA : convertT (tWalkstar
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))]) a) =
                      convertT (tWalkstar (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                        (.app [InferT.uvar st.nextUvar] 6)) := by
                    rw [haWalkBase, htargetWalk, hta]
                    simp only [convertTEqn.2, List.map_cons, List.map_nil]
                    rw [hctor]
                    simp [checkFreevarsEmptyConvertUnconvertId (convertT x)
                      n huFree, TlistNum]
                  have hconvB : convertT (tWalkstar
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))]) b) =
                      convertT (tWalkstar (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                        (.app [InferT.uvar st.nextUvar] 6)) := by
                    rw [hbWalkBase, htargetWalk]
                    simp only [convertTEqn.2, List.map_cons, List.map_nil]
                    rw [checkFreevarsEmptyConvertUnconvertId (convertT x)
                      n huFree, hbeq, hctor]
                  have hwalkA : tWalkstar (s.updateListEq
                      [(st.nextUvar, unconvertT (convertT x))]) a =
                      tWalkstar (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                        (.app [InferT.uvar st.nextUvar] 6) :=
                    convertBiRemove (tWalkstar _ a) (tWalkstar _ _) n n
                      ⟨hconvA, haCheckedBase, htargetCheckedBase⟩
                  have hwalkB : tWalkstar (s.updateListEq
                      [(st.nextUvar, unconvertT (convertT x))]) b =
                      tWalkstar (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                        (.app [InferT.uvar st.nextUvar] 6) :=
                    convertBiRemove (tWalkstar _ b) (tWalkstar _ _) n n
                      ⟨hconvB, hbCheckedBase, htargetCheckedBase⟩
                  have hcompatStS : tCompat st.subst s :=
                    (pureAddConstraintsSuccess st.subst constraints s
                      ⟨hwSt, hsub.1⟩).2.2.1
                  have hcompatSBase : tCompat s (s.updateListEq
                      [(st.nextUvar, unconvertT (convertT x))]) :=
                    submapTCompat _ s ⟨hwsBase, hsubBase⟩
                  have hcompatStBase : tCompat st.subst (s.updateListEq
                      [(st.nextUvar, unconvertT (convertT x))]) :=
                    tCompatTrans st.subst s _ ⟨hcompatStS, hcompatSBase⟩
                  obtain ⟨s1, huni1, hcompat1Base⟩ :=
                    tCompatUnifyModelComplete st.subst a
                      (.app [InferT.uvar st.nextUvar] 6)
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                      ⟨hcompatStBase, hwalkA⟩
                  obtain ⟨s2, huni2, _⟩ :=
                    tCompatUnifyModelComplete s1 b
                      (.app [InferT.uvar st.nextUvar] 6)
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                      ⟨hcompat1Base, hwalkB⟩
                  let stFresh : InferState :=
                    { st with nextUvar := st.nextUvar + 1 }
                  let st1 : InferState :=
                    { st with subst := s1, nextUvar := st.nextUvar + 1 }
                  let st2 : InferState :=
                    { st with subst := s2, nextUvar := st.nextUvar + 1 }
                  have hfreshSucc : HOLState.freshUvar
                      (ε := Option Locs × MlString) st =
                      ((.success (.uvar st.nextUvar) :
                        Exc InferT (Option Locs × MlString)), stFresh) :=
                    (freshUvarSuccess st (.uvar st.nextUvar) stFresh).mpr
                      ⟨rfl, rfl⟩
                  have hadd1 := addConstraintModelSuccess l a
                    (.app [InferT.uvar st.nextUvar] 6) stFresh s1
                    (by simpa [stFresh] using huni1)
                  have hadd2 := addConstraintModelSuccess l b
                    (.app [InferT.uvar st.nextUvar] 6) st1 s2 huni2
                  have hrun : constrainOpModel l .listAppend [a, b] st =
                      ((.success (.app [InferT.uvar st.nextUvar] 6) :
                        Exc InferT (Option Locs × MlString)), st2) := by
                    simp only [constrainOpModel, hq, Bool.false_eq_true,
                      ite_false]
                    rw [bindSuccess]
                    refine ⟨.uvar st.nextUvar, stFresh, hfreshSucc, ?_⟩
                    rw [ignoreBindSuccess]
                    refine ⟨(), st1, ?_, ?_⟩
                    · simpa [stFresh, st1] using hadd1
                    · rw [ignoreBindSuccess]
                      refine ⟨(), st2, ?_, ?_⟩
                      · simpa [st1, st2] using hadd2
                      · rw [retSuccess]
                        exact ⟨rfl, rfl⟩
                  have hpureOp : pureAddConstraints st.subst
                      [(a, .app [InferT.uvar st.nextUvar] 6),
                        (b, .app [InferT.uvar st.nextUvar] 6)] st2.subst := by
                    simp [pureAddConstraints, huni1, huni2, st2]
                  have hwalkXsBase : ∀ p ∈
                      [(a, .app [InferT.uvar st.nextUvar] 6),
                        (b, .app [InferT.uvar st.nextUvar] 6)],
                      tWalkstar (s.updateListEq
                          [(st.nextUvar, unconvertT (convertT x))]) p.1 =
                        tWalkstar (s.updateListEq
                          [(st.nextUvar, unconvertT (convertT x))]) p.2 := by
                    intro p hp
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with hp1 | hp2
                    · rw [hp1]
                      exact hwalkA
                    · rw [hp2]
                      exact hwalkB
                  have hdomB : (s.updateListEq
                      [(st.nextUvar, unconvertT (convertT x))]).domain =
                        {k : Nat | k < st2.nextUvar} := by
                    simpa [st2] using hdomBaseFresh
                  have hboundXs : ∀ p ∈
                      [(a, .app [InferT.uvar st.nextUvar] 6),
                        (b, .app [InferT.uvar st.nextUvar] 6)],
                      (∀ x, tVars p.1 x → x < st2.nextUvar) ∧
                      (∀ x, tVars p.2 x → x < st2.nextUvar) := by
                    intro p hp
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with hp1 | hp2
                    · rw [hp1]
                      constructor
                      · exact tVars_lt_bound _ n st2.nextUvar hwsBase hdomB
                          a haCheckedBase
                      · exact tVars_lt_bound _ n st2.nextUvar hwsBase hdomB
                          (.app [InferT.uvar st.nextUvar] 6)
                          htargetCheckedBase
                    · rw [hp2]
                      constructor
                      · exact tVars_lt_bound _ n st2.nextUvar hwsBase hdomB
                          b hbCheckedBase
                      · exact tVars_lt_bound _ n st2.nextUvar hwsBase hdomB
                          (.app [InferT.uvar st.nextUvar] 6)
                          htargetCheckedBase
                  have htBase : t = convertT (tWalkstar
                      (s.updateListEq
                        [(st.nextUvar, unconvertT (convertT x))])
                      (.app [InferT.uvar st.nextUvar] 6)) := by
                    rw [ht, htargetWalk]
                    simp only [convertTEqn.2, List.map_cons, List.map_nil]
                    rw [checkFreevarsEmptyConvertUnconvertId (convertT x)
                      n huFree, hbeq, hctor]
                  exact finishFresh n .listAppend ts t st constraints s [a, b]
                    l hpreRe (convertT x) huFree
                    (.app [InferT.uvar st.nextUvar] 6) st2
                    [(a, .app [InferT.uvar st.nextUvar] 6),
                      (b, .app [InferT.uvar st.nextUvar] 6)]
                    hrun rfl hpureOp hwalkXsBase hboundXs htBase
                | cons y rest2 =>
                  have hopt : typeOp .listAppend
                      [convertT (tWalkstar s a),
                        convertT (tWalkstar s b)] t := hop
                  rw [hta] at hopt
                  simp [convertTEqn.2, typeOp] at hopt
          · simp [typeOp] at hop
          · simp [typeOp] at hop
        case fromTo =>
          rw [← hmap] at hop
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
          all_goals clear hmap hpreRe
          all_goals simp_all [typeOp, Core.opSimpleConstraints]
        case test =>
          rw [← hmap] at hop
          rcases ts' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩
          all_goals clear hmap hpreRe
          all_goals simp_all [typeOp, Core.opSimpleConstraints]
        all_goals simp_all [typeOp, Core.opSimpleConstraints]

end Flapjack.Compiler.Inference.InferEComplete
