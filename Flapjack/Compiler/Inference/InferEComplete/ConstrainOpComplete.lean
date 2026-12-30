module

public import Flapjack.Compiler.Inference.InferEComplete
public import Flapjack.Compiler.Inference.InferEComplete.PureConstraints
public import Flapjack.Compiler.Inference.InferEComplete.UnifyIgnore
public import Flapjack.Compiler.Inference.Infer.Operations
public import Flapjack.Compiler.Inference.Infer.Primitive
public import Flapjack.Compiler.Inference.InferProps.Success
public import Flapjack.Compiler.Inference.InferProps.VwalkCheck
public import Flapjack.Compiler.Inference.Unify

@[expose] public section

/-! Completeness of primitive-operator constraints: the simple-constraint helper
and `constrain_op_complete`. -/
namespace Flapjack.Compiler.Inference.InferEComplete
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Primitive
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.Unify
  Flapjack.Compiler.Inference.EnvRel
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

/-- Same-module relation witness for the `InferState.subst` field. -/
private theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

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
  rcases hp with ⟨hsub, hop, hmap, hsimpleT, _hdomSt, _hdomS, hwSt,
    hcheckTs, _hfreeT⟩
  have hpair : ∃ args res, Core.opSimpleConstraints op = (true, args, res) := by
    cases hq : Core.opSimpleConstraints op with
    | mk simple rest =>
      cases rest with
      | mk a r =>
        cases simple with
        | false => simp [hq] at hsimpleT
        | true => exact ⟨a, r, rfl⟩
  obtain ⟨args, res, hsimple⟩ := hpair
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
  refine ⟨ts'.zip args, res, ?_, hpure, ?_⟩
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

end Flapjack.Compiler.Inference.InferEComplete
