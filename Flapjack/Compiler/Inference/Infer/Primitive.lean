module

public import Flapjack.Compiler.Inference.Infer.Constraint
public import Flapjack.Basis.Pure.MlString.Ops

@[expose] public section

/-! Source-shaped primitive constraints for the inference correctness proof. -/
namespace Flapjack.Compiler.Inference.Infer.Primitive
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.Basis.Pure.MlString
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Unify
  Flapjack.Compiler.Inference.InferTDisplay
  Flapjack.Translator.Monadic.MonadBase

/-- Re-exported canonical codec witness for the `InferState.subst` field used
by primitive constraints. -/
theorem holFmapAsFiniteSupportWitness :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- Original `constrain_op_def`: infer primitive operator arguments and return
the operator result type in the source inference monad.
Clause by clause this is HOL's definition. It equals HOL's for well-formed
substitutions only: outside `t_wfs` HOL leaves `t_unify`/`t_walkstar`
unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferScript.sml" "constrain_op_def"
  (fmap_as_finite_support := [subst]) (equal_on_wfs_substitutions)]
noncomputable def constrainOpModel (l : LocErrInfo) (op : Op) (ts : List InferT) :
    M InferState InferT (Option Locs × MlString) :=
  let (simple, args, result) := Core.opSimpleConstraints op
  if simple then
    if ts.length != args.length then failwith l (Core.opNArgsMessage op ts.length)
    else ignoreBind (addConstraintsModel l ts args) (ret result)
  else
    match op, ts with
    | .equality, [a, b] =>
      ignoreBind (addConstraintModel l a b) (ret (.app [] 1))
    | .opapp, [f, x] => bind HOLState.freshUvar (fun r =>
      ignoreBind (addConstraintModel l f (.app [x, r] 4)) (ret r))
    | .opassign, [a, b] =>
      ignoreBind (addConstraintModel l a (.app [b] 7)) (ret (.app [] 9))
    | .opref, [a] => ret (.app [a] 7)
    | .opderef, [a] => bind HOLState.freshUvar (fun r =>
      ignoreBind (addConstraintModel l a (.app [r] 7)) (ret r))
    | .vfromList, [a] => bind HOLState.freshUvar (fun r =>
      ignoreBind (addConstraintModel l a (.app [r] 6)) (ret (.app [r] 10)))
    | .vsub, [a, b] => bind HOLState.freshUvar (fun r =>
      ignoreBind (addConstraintModel l a (.app [r] 10))
        (ignoreBind (addConstraintModel l b (.app [] 5)) (ret r)))
    | .vlength, [a] => bind HOLState.freshUvar (fun r =>
      ignoreBind (addConstraintModel l a (.app [r] 10)) (ret (.app [] 5)))
    | .aalloc, [a, b] =>
      ignoreBind (addConstraintModel l a (.app [] 5)) (ret (.app [b] 0))
    | .aallocEmpty, [a] => bind HOLState.freshUvar (fun r =>
      ignoreBind (addConstraintModel l a (.app [] 9)) (ret (.app [r] 0)))
    | .asub, [a, b] => bind HOLState.freshUvar (fun r =>
      ignoreBind (addConstraintModel l a (.app [r] 0))
        (ignoreBind (addConstraintModel l b (.app [] 5)) (ret r)))
    | .alength, [a] => bind HOLState.freshUvar (fun r =>
      ignoreBind (addConstraintModel l a (.app [r] 0)) (ret (.app [] 5)))
    | .aupdate, [a, b, c] =>
      ignoreBind (addConstraintModel l a (.app [c] 0))
        (ignoreBind (addConstraintModel l b (.app [] 5)) (ret (.app [] 9)))
    | .listAppend, [a, b] => bind HOLState.freshUvar (fun r =>
      ignoreBind (addConstraintModel l a (.app [r] 6))
        (ignoreBind (addConstraintModel l b (.app [r] 6)) (ret (.app [r] 6))))
    | .vsubUnsafe, _ | .asubUnsafe, _ | .aupdateUnsafe, _ | .aw8subUnsafe, _
    | .aw8updateUnsafe, _ | .xorAw8StrUnsafe, _ | .aallocFixed, _ | .eval, _ | .envId, _ =>
      failwith l (ofString "Unsafe ops do not have a type")
    | .thunkOp _, _ => failwith l (ofString "Thunk ops do not have a type")
    | .arith _ _, _ | .fromTo _ _, _ | .test _ _, _ => failwith l (ofString "Type mismatch")
    | _, _ => failwith l (Core.opNArgsMessage op ts.length)

private abbrev MessagePrefixOk (msg : MlString) : Prop :=
  (ofString "Type mismatch").explode <+: msg.explode ∨
    (ofString "Unsafe").explode <+: msg.explode ∨
    (ofString "Thunk").explode <+: msg.explode

private theorem prefix_explode_concat_cons (s : MlString) (rest : List MlString) :
    s.explode <+: (MlString.concat (s :: rest)).explode :=
  ⟨(MlString.concat rest).explode, by rw [concat_cons, explode_strcat]⟩

private theorem typeMismatch_prefix_between :
    (ofString "Type mismatch").explode <+:
      (ofString "Type mismatch between ").explode := by
  refine ⟨(ofString " between ").explode, ?_⟩
  decide

private theorem unsafe_prefix_message :
    (ofString "Unsafe").explode <+:
      (ofString "Unsafe ops do not have a type").explode := by
  refine ⟨(ofString " ops do not have a type").explode, ?_⟩
  decide

private theorem thunk_prefix_message :
    (ofString "Thunk").explode <+:
      (ofString "Thunk ops do not have a type").explode := by
  refine ⟨(ofString " ops do not have a type").explode, ?_⟩
  decide

private theorem mismatchMessage_prefix (l : LocErrInfo) (a b : InferT) :
    (ofString "Type mismatch").explode <+: (mismatchMessage l a b).explode := by
  unfold mismatchMessage
  exact typeMismatch_prefix_between.trans
    (prefix_explode_concat_cons (ofString "Type mismatch between ")
      [inferTypeToString l.err a, ofString " and ", inferTypeToString l.err b])

private theorem failure_pair_inj {state value error : Type} {e e' : error} {s s' : state}
    (h : ((.failure e : Exc value error), s) = (.failure e', s')) : e = e' ∧ s = s' := by
  cases h
  exact ⟨rfl, rfl⟩

private theorem addConstraintModel_failure_prefix (l : LocErrInfo) (a b : InferT)
    (s : InferState) (l' : Option Locs) (s' : InferState) (msg : MlString)
    (h : addConstraintModel l a b s = (.failure (l', msg), s')) :
    MessagePrefixOk msg := by
  unfold addConstraintModel at h
  cases ht : tUnifyModel s.subst a b with
  | none =>
    simp only [ht] at h
    obtain ⟨he, hs⟩ := failure_pair_inj h
    have hmsg : mismatchMessage l (tWalkstar s.subst a) (tWalkstar s.subst b) = msg :=
      congrArg Prod.snd he
    rw [← hmsg]
    exact Or.inl (mismatchMessage_prefix l _ _)
  | some subst =>
    simp only [ht] at h
    cases h

private theorem ignoreBindRet_failure {state value result error : Type}
    (f : M state value error) (r : result) (s s' : state) (e : error)
    (h : ignoreBind f (ret (state := state) (exception := error) r) s =
      (.failure e, s')) : f s = (.failure e, s') := by
  cases hf : f s with
  | mk outcome st =>
    cases outcome with
    | success v =>
      simp only [ignoreBind, ret, hf, Prod.mk.injEq] at h
      cases h.1
    | failure err =>
      simp only [ignoreBind, hf] at h
      obtain ⟨he, hs⟩ := failure_pair_inj h
      rw [he, hs]

private theorem ignoreBind_failure_cases {state value result error : Type}
    (f : M state value error) (g : M state result error) (s s' : state) (e : error)
    (h : ignoreBind f g s = (.failure e, s')) :
    f s = (.failure e, s') ∨
      ∃ x st, f s = (.success x, st) ∧ g st = (.failure e, s') := by
  cases hf : f s with
  | mk outcome st =>
    cases outcome with
    | success x =>
      simp only [ignoreBind, hf] at h
      exact Or.inr ⟨x, st, rfl, h⟩
    | failure err =>
      simp only [ignoreBind, hf] at h
      obtain ⟨he, hs⟩ := failure_pair_inj h
      refine Or.inl ?_
      rw [he, hs]

private theorem ignoreBind_addConstraint_ret_failure_prefix {value : Type}
    (l : LocErrInfo) (a b : InferT) (r : value)
    (s s' : InferState) (l' : Option Locs) (msg : MlString)
    (h : ignoreBind (addConstraintModel l a b)
      (ret (state := InferState) (exception := Option Locs × MlString) r) s =
      (.failure (l', msg), s')) : MessagePrefixOk msg := by
  have hf : addConstraintModel l a b s = (.failure (l', msg), s') :=
    ignoreBindRet_failure (addConstraintModel l a b) r s s' (l', msg) h
  exact addConstraintModel_failure_prefix l a b s l' s' msg hf

private theorem ignoreBind_two_failure_prefix {value : Type}
    (l : LocErrInfo) (a b c d : InferT) (r : value)
    (s s' : InferState) (l' : Option Locs) (msg : MlString)
    (h : ignoreBind (addConstraintModel l a b)
      (ignoreBind (addConstraintModel l c d)
        (ret (state := InferState) (exception := Option Locs × MlString) r)) s =
      (.failure (l', msg), s')) : MessagePrefixOk msg := by
  rcases ignoreBind_failure_cases (addConstraintModel l a b)
      (ignoreBind (addConstraintModel l c d)
        (ret (state := InferState) (exception := Option Locs × MlString) r))
      s s' (l', msg) h with hf | ⟨x, st, hf, hg⟩
  · exact addConstraintModel_failure_prefix l a b s l' s' msg hf
  · exact ignoreBind_addConstraint_ret_failure_prefix l c d r st s' l' msg hg

private theorem addConstraintsModel_failure_prefix (l : LocErrInfo)
    (xs ys : List InferT) (hlen : xs.length = ys.length)
    (s : InferState) (l' : Option Locs) (s' : InferState) (msg : MlString)
    (h : addConstraintsModel l xs ys s = (.failure (l', msg), s')) :
    MessagePrefixOk msg := by
  induction xs generalizing ys s with
  | nil =>
    cases ys with
    | nil => simp [addConstraintsModel, ret] at h
    | cons b bs => simp at hlen
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [addConstraintsModel] at h
      cases hhead : addConstraintModel l a b s with
      | mk headOutcome st1 =>
        cases headOutcome with
        | success x =>
          simp only [Flapjack.Translator.Monadic.MonadBase.bind, hhead] at h
          cases htail : addConstraintsModel l as bs st1 with
          | mk tailOutcome st2 =>
            cases tailOutcome with
            | success y =>
              simp [Flapjack.Translator.Monadic.MonadBase.ret, htail] at h
            | failure e =>
              simp only [htail] at h
              obtain ⟨he, hs⟩ := failure_pair_inj h
              have htail' : addConstraintsModel l as bs st1 = (.failure (l', msg), s') := by
                simpa [he, hs] using htail
              exact ih bs (by simpa using hlen) st1 htail'
        | failure e =>
          simp only [Flapjack.Translator.Monadic.MonadBase.bind, hhead] at h
          obtain ⟨he, hs⟩ := failure_pair_inj h
          have hhead' : addConstraintModel l a b s = (.failure (l', msg), s') := by
            simpa [he, hs] using hhead
          exact addConstraintModel_failure_prefix l a b s l' s' msg hhead'

private theorem bindFresh_failure {α : Type}
    (body : InferT → M InferState α (Option Locs × MlString))
    (s s' : InferState) (l' : Option Locs) (msg : MlString)
    (h : Flapjack.Translator.Monadic.MonadBase.bind
      (HOLState.freshUvar (ε := Option Locs × MlString)) body s =
      (.failure (l', msg), s')) :
    body (.uvar s.nextUvar) { s with nextUvar := s.nextUvar + 1 } =
      (.failure (l', msg), s') := by
  simp only [Flapjack.Translator.Monadic.MonadBase.bind, HOLState.freshUvar] at h
  exact h

private theorem bindFresh_constraint_failure_prefix {value : Type}
    (l : LocErrInfo) (a b : InferT) (f : InferT → value)
    (s s' : InferState) (l' : Option Locs) (msg : MlString)
    (h : Flapjack.Translator.Monadic.MonadBase.bind
      (HOLState.freshUvar (ε := Option Locs × MlString))
      (fun r => ignoreBind (addConstraintModel l a b) (ret (f r))) s =
      (.failure (l', msg), s')) : MessagePrefixOk msg := by
  have h' := bindFresh_failure
    (fun r => ignoreBind (addConstraintModel l a b) (ret (f r))) s s' l' msg h
  exact ignoreBind_addConstraint_ret_failure_prefix l a b
    (f (InferT.uvar s.nextUvar)) { s with nextUvar := s.nextUvar + 1 } s' l' msg h'

private theorem bindFresh_two_failure_prefix {value : Type}
    (l : LocErrInfo) (a b c d : InferT) (f : InferT → value)
    (s s' : InferState) (l' : Option Locs) (msg : MlString)
    (h : Flapjack.Translator.Monadic.MonadBase.bind
      (HOLState.freshUvar (ε := Option Locs × MlString))
      (fun r => ignoreBind (addConstraintModel l a b)
        (ignoreBind (addConstraintModel l c d) (ret (f r)))) s =
      (.failure (l', msg), s')) : MessagePrefixOk msg := by
  have h' := bindFresh_failure
    (fun r => ignoreBind (addConstraintModel l a b)
      (ignoreBind (addConstraintModel l c d) (ret (f r)))) s s' l' msg h
  exact ignoreBind_two_failure_prefix l a b c d (f (InferT.uvar s.nextUvar))
    { s with nextUvar := s.nextUvar + 1 } s' l' msg h'

private theorem failwith_prefix_of_message {state value : Type}
    (l : LocErrInfo) (m : MlString) (hm : MessagePrefixOk m)
    (s : state) (l' : Option Locs) (s' : state) (msg : MlString)
    (h : failwith (value := value) l m s =
      (((.failure (l', msg) : Exc value (Option Locs × MlString)), s'))) :
    MessagePrefixOk msg := by
  unfold failwith at h
  obtain ⟨he, hs⟩ := failure_pair_inj h
  have hmsg : m = msg := congrArg Prod.snd he
  rw [← hmsg]
  exact hm

private theorem messagePrefixOK_typeMismatch :
    MessagePrefixOk (ofString "Type mismatch") :=
  Or.inl ⟨[], by simp⟩

private theorem messagePrefixOK_unsafe :
    MessagePrefixOk (ofString "Unsafe ops do not have a type") :=
  Or.inr (Or.inl unsafe_prefix_message)

private theorem messagePrefixOK_thunk :
    MessagePrefixOk (ofString "Thunk ops do not have a type") :=
  Or.inr (Or.inr thunk_prefix_message)

private theorem opSimpleConstraints_length (op : Op)
    (h : (Core.opSimpleConstraints op).1 = true) :
    (Core.opSimpleConstraints op).2.1.length = (Core.opToString op).2 := by
  cases op with
  | arith a t =>
    simp only [Core.opSimpleConstraints, Core.opToString] at h ⊢
    cases ha : TypeSystemHOL.supportedArith a t with
    | none => simp [ha] at h
    | some n => simp
  | fromTo a b =>
    simp only [Core.opSimpleConstraints, Core.opToString] at h ⊢
    cases hb : TypeSystemHOL.supportedConversion a b
    all_goals simp [hb] at h ⊢
  | test t ty =>
    simp only [Core.opSimpleConstraints, Core.opToString] at h ⊢
    cases hb : TypeSystemHOL.supportedTest t ty
    all_goals simp [hb] at h ⊢
  | _ =>
    simp [Core.opSimpleConstraints, Core.opToString] at h ⊢

/-- HOL's `constrain_op_error_msg_sanity`. The constraint models equal HOL's
definitions for well-formed substitutions only, and HOL has no `t_wfs` premise
here. Length note: HOL is 41 lines (811-851), the Lean theorem is 95 lines plus
the 230 lines of private failure-prefix helpers in the same module (325 lines
total, about 7.9x overall, disclosed over 2x). -/
@[hol "cakeml/compiler/inference/inferScript.sml" "constrain_op_error_msg_sanity"
  (fmap_as_finite_support := [subst])]
theorem constrainOpErrorMsgSanity (l : LocErrInfo) (op : Op) (args : List InferT)
    (s : InferState) (l' : Option Locs) (s' : InferState) (msg : MlString)
    (h : args.length = (Core.opToString op).2 ∧
      constrainOpModel l op args s = (.failure (l', msg), s')) :
    (ofString "Type mismatch").explode <+: msg.explode ∨
      (ofString "Unsafe").explode <+: msg.explode ∨
      (ofString "Thunk").explode <+: msg.explode := by
  obtain ⟨hlen, hrun⟩ := h
  generalize hsc : Core.opSimpleConstraints op = sc at hrun
  rcases sc with ⟨simple, cargs, result⟩
  simp only [constrainOpModel, hsc] at hrun
  cases simple with
  | true =>
    simp only [↓reduceIte] at hrun
    have hcarlen : cargs.length = (Core.opToString op).2 := by
      have hlen0 := opSimpleConstraints_length op (h := by rw [hsc])
      simpa [hsc] using hlen0
    have hargsEq : args.length = cargs.length := by rw [hlen, hcarlen]
    cases hb : (args.length != cargs.length) with
    | true =>
      have hbne : args.length ≠ cargs.length := by simpa using hb
      exact absurd hargsEq hbne
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hrun
      have hf : addConstraintsModel l args cargs s = (.failure (l', msg), s') :=
        ignoreBindRet_failure (addConstraintsModel l args cargs) result s s' (l', msg) hrun
      exact addConstraintsModel_failure_prefix l args cargs hargsEq s l' s' msg hf
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    split at hrun
    case h_1 =>
      exact ignoreBind_addConstraint_ret_failure_prefix _ _ _ _ _ _ _ _ hrun
    case h_2 =>
      exact bindFresh_constraint_failure_prefix _ _ _ (fun r => r) _ _ _ _ hrun
    case h_3 =>
      exact ignoreBind_addConstraint_ret_failure_prefix _ _ _ _ _ _ _ _ hrun
    case h_4 =>
      simp [Flapjack.Translator.Monadic.MonadBase.ret] at hrun
    case h_5 =>
      exact bindFresh_constraint_failure_prefix _ _ _ (fun r => r) _ _ _ _ hrun
    case h_6 =>
      exact bindFresh_constraint_failure_prefix _ _ _
        (fun r => InferT.app [r] 10) _ _ _ _ hrun
    case h_7 =>
      exact bindFresh_two_failure_prefix _ _ _ _ _ (fun r => r) _ _ _ _ hrun
    case h_8 =>
      exact bindFresh_constraint_failure_prefix _ _ _
        (fun _ => InferT.app [] 5) _ _ _ _ hrun
    case h_9 =>
      exact ignoreBind_addConstraint_ret_failure_prefix _ _ _ _ _ _ _ _ hrun
    case h_10 =>
      exact bindFresh_constraint_failure_prefix _ _ _
        (fun r => InferT.app [r] 0) _ _ _ _ hrun
    case h_11 =>
      exact bindFresh_two_failure_prefix _ _ _ _ _ (fun r => r) _ _ _ _ hrun
    case h_12 =>
      exact bindFresh_constraint_failure_prefix _ _ _
        (fun _ => InferT.app [] 5) _ _ _ _ hrun
    case h_13 =>
      exact ignoreBind_two_failure_prefix _ _ _ _ _ _ _ _ _ _ hrun
    case h_14 =>
      exact bindFresh_two_failure_prefix _ _ _ _ _
        (fun r => InferT.app [r] 6) _ _ _ _ hrun
    case h_15 =>
      exact failwith_prefix_of_message _ _ messagePrefixOK_unsafe _ _ _ _ hrun
    case h_16 =>
      exact failwith_prefix_of_message _ _ messagePrefixOK_unsafe _ _ _ _ hrun
    case h_17 =>
      exact failwith_prefix_of_message _ _ messagePrefixOK_unsafe _ _ _ _ hrun
    case h_18 =>
      exact failwith_prefix_of_message _ _ messagePrefixOK_unsafe _ _ _ _ hrun
    case h_19 =>
      exact failwith_prefix_of_message _ _ messagePrefixOK_unsafe _ _ _ _ hrun
    case h_20 =>
      exact failwith_prefix_of_message _ _ messagePrefixOK_unsafe _ _ _ _ hrun
    case h_21 =>
      exact failwith_prefix_of_message _ _ messagePrefixOK_unsafe _ _ _ _ hrun
    case h_22 =>
      exact failwith_prefix_of_message _ _ messagePrefixOK_unsafe _ _ _ _ hrun
    case h_23 =>
      exact failwith_prefix_of_message _ _ messagePrefixOK_unsafe _ _ _ _ hrun
    case h_24 =>
      exact failwith_prefix_of_message _ _ messagePrefixOK_thunk _ _ _ _ hrun
    case h_25 =>
      exact failwith_prefix_of_message _ _ messagePrefixOK_typeMismatch _ _ _ _ hrun
    case h_26 =>
      exact failwith_prefix_of_message _ _ messagePrefixOK_typeMismatch _ _ _ _ hrun
    case h_27 =>
      exact failwith_prefix_of_message _ _ messagePrefixOK_typeMismatch _ _ _ _ hrun
    case h_28 =>
      exfalso
      cases op
      all_goals cases args
      all_goals simp_all [Core.opSimpleConstraints, Core.opToString,
        List.length_eq_one_iff, List.length_eq_two]

end Flapjack.Compiler.Inference.Infer.Primitive
