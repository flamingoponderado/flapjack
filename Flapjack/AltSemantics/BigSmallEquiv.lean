module

public import Flapjack.AltSemantics.BigSmallEquiv.Basic
public import Flapjack.AltSemantics.BigSmallEquiv.ExpToSmall
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-!
# `bigSmallEquivScript`: big-step and small-step equivalence

Counterpart of `cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml`.
-/

namespace Flapjack.AltSemantics

open Flapjack AstHOL SemanticPrimitivesHOL NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

/-- HOL `evaluate_ctxts_cons` (`bigSmallEquivScript.sml:802-832`).
    HOL's vacuous existential binders `v'` (independent types β and γ in the
    first and third disjuncts, δ in the fourth) and the vacuous `res2 : ε`
    in the fourth disjunct are omitted: they occur in no premise or
    conclusion.
    Proof-length note: HOL's proof is 5 lines; this port is 27 lines (about
    5.4x), because the five context constructors and both directions of the
    disjunction are written out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_ctxts_cons" 802]
theorem evaluateCtxtsCons {σ : Type} :
    ∀ (ck : Bool) (s1 : State σ) (f : SmallCtxt) (cs : List SmallCtxt)
      (res1 : Result Value Value) (bv : State σ × Result Value Value),
      EvaluateCtxts ck s1 (f :: cs) res1 bv ↔
        (∃ (c : SmallCtxtFrame) (s2 : State σ) (env : SemEnv Value)
          (res2 : Result Value Value) (v : Value),
          res1 = .val v ∧ f = (c, env) ∧
          EvaluateCtxt ck env s1 c v (s2, res2) ∧
          EvaluateCtxts ck s2 cs res2 bv) ∨
        (∃ (c : SmallCtxtFrame) (env : SemEnv Value)
          (err : ErrorResult Value),
          res1 = .err err ∧ f = (c, env) ∧
          ((∀ pes : List (Pat × AstHOL.Exp), c ≠ .chandle () pes) ∨
            (∀ v : Value, err ≠ .raise v)) ∧
          EvaluateCtxts ck s1 cs res1 bv) ∨
        (∃ (pes : List (Pat × AstHOL.Exp)) (s2 : State σ)
          (env : SemEnv Value) (res2 : Result Value Value) (v : Value),
          res1 = .err (.raise v) ∧ f = (.chandle () pes, env) ∧
          canPmatchAll env.c s1.refs (pes.map Prod.fst) v = true ∧
          BigStepEvaluateMatch ck env s1 v pes v (s2, res2) ∧
          EvaluateCtxts ck s2 cs res2 bv) ∨
        ∃ (pes : List (Pat × AstHOL.Exp)) (env : SemEnv Value)
          (v : Value),
          res1 = .err (.raise v) ∧ f = (.chandle () pes, env) ∧
          ¬ (canPmatchAll env.c s1.refs (pes.map Prod.fst) v = true) ∧
          EvaluateCtxts ck s1 cs (.err (.abort .typeError)) bv := by
  intro ck s1 f cs res1 bv
  constructor
  · intro h
    cases h
    case cons =>
        rename_i env s2 c v res hctxt hrest
        exact Or.inl ⟨c, s2, env, res, v, rfl, rfl, hctxt, hrest⟩
    case err =>
        rename_i env c err hnot hrest
        exact Or.inr (Or.inl ⟨c, env, err, rfl, rfl, hnot, hrest⟩)
    case handleNoMatch =>
        rename_i env pes v hcan hrest
        exact Or.inr (Or.inr (Or.inr ⟨pes, env, v, rfl, rfl, hcan, hrest⟩))
    case handleMatch =>
        rename_i env pes s' v res1 hmatch hcan hrest
        exact Or.inr (Or.inr (Or.inl ⟨pes, s', env, res1, v, rfl, rfl,
          hcan, hmatch, hrest⟩))
  · intro h
    rcases h with ⟨c, s2, env, res2, v, rfl, rfl, hctxt, hrest⟩ |
      ⟨c, env, err, rfl, rfl, hnot, hrest⟩ |
      ⟨pes, s2, env, res2, v, rfl, rfl, hcan, hmatch, hrest⟩ |
      ⟨pes, env, v, rfl, rfl, hcan, hrest⟩
    · exact EvaluateCtxts.cons ck env s1 s2 c v cs res2 bv hctxt hrest
    · exact EvaluateCtxts.err ck env s1 c cs err bv hrest hnot
    · exact EvaluateCtxts.handleMatch ck env pes s1 s2 v res2 cs bv
        hmatch hcan hrest
    · exact EvaluateCtxts.handleNoMatch ck env pes s1 v cs bv hcan hrest

/-- HOL `evaluate_state_app_cons`
    (`bigSmallEquivScript.sml:851-899`).
    Proof-length note: HOL's proof is 44 lines; this port is 209 lines (about
    4.8x), because every application context constructor is linked explicitly
    to its big-step application clause and each combines the head expression
    evaluation with the evaluated argument list. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_state_app_cons" 851]
theorem evaluateStateAppCons {σ : Type} (ck : Bool) (env : SemEnv Value)
    (s : State σ) (e : AstHOL.Exp) (op : Op) (es : List AstHOL.Exp)
    (c : List SmallCtxt) (bv : State σ × Result Value Value) :
    EvaluateState ck (env, s, .exp e, ((.capp op [] () es, env) :: c)) bv →
    EvaluateState ck (env, s, .exp (.app op (List.reverse es ++ [e])), c) bv := by
  intro h
  cases h
  rename_i st clk res heval hctxts
  cases hctxts
  case cons =>
      rename_i s2Post v resPost hctxt hrest
      have hrev : (List.reverse es ++ [e]).reverse = e :: es := by simp
      have hevalVal : BigStepEvaluate ck env { s with clock := clk } e
          (st, .val v) := by
        simpa using heval
      cases hctxt
      case appFunApp =>
          rename_i vs2 env' body s2Arg hclock hclass hlist happ hevalBody
          have hlistAll : BigStepEvaluateList ck env { s with clock := clk }
              (e :: es) (s2Arg, .val (v :: vs2)) :=
            BigStepEvaluateList.consVal ck env e es v vs2
              { s with clock := clk } st s2Arg hevalVal hlist
          refine EvaluateState.exp ck env s s2Post clk
            (.app op (List.reverse es ++ [e])) c resPost bv ?_ hrest
          apply BigStepEvaluate.appFunApp
          · simpa [hrev] using hlistAll
          · simpa [List.reverse_cons] using happ
          · exact hclock
          · exact hclass
          · exact hevalBody
      case appFunAppTimeout =>
          rename_i vs2 env' body hclass happ hclock hlist
          have hlistAll : BigStepEvaluateList true env { s with clock := clk }
              (e :: es) (s2Post, .val (v :: vs2)) :=
            BigStepEvaluateList.consVal true env e es v vs2
              { s with clock := clk } st s2Post hevalVal hlist
          refine EvaluateState.exp true env s s2Post clk
            (.app op (List.reverse es ++ [e])) c
            (.err (.abort .timeoutError)) bv ?_ hrest
          apply BigStepEvaluate.appFunAppTimeout
          · simpa [hrev] using hlistAll
          · simpa [List.reverse_cons] using happ
          · exact hclock
          · exact hclass
          · simp
      case appFunAppNone =>
          rename_i vs2 hclass happ hlist
          have hlistAll : BigStepEvaluateList ck env { s with clock := clk }
              (e :: es) (s2Post, .val (v :: vs2)) :=
            BigStepEvaluateList.consVal ck env e es v vs2
              { s with clock := clk } st s2Post hevalVal hlist
          refine EvaluateState.exp ck env s s2Post clk
            (.app op (List.reverse es ++ [e])) c
            (.err (.abort .typeError)) bv ?_ hrest
          apply BigStepEvaluate.appFunAppNone
          · simpa [hrev] using hlistAll
          · simpa [List.reverse_cons] using happ
          · exact hclass
      case appSimple =>
          rename_i vs2 s2Arg newRefs newFfi hclass hlist happ
          have hlistAll : BigStepEvaluateList ck env { s with clock := clk }
              (e :: es) (s2Arg, .val (v :: vs2)) :=
            BigStepEvaluateList.consVal ck env e es v vs2
              { s with clock := clk } st s2Arg hevalVal hlist
          refine EvaluateState.exp ck env s
            { s2Arg with ffi := newFfi, refs := newRefs } clk
            (.app op (List.reverse es ++ [e])) c resPost bv ?_ hrest
          apply BigStepEvaluate.appSimple
          · simpa [hrev] using hlistAll
          · simpa [List.reverse_cons] using happ
          · exact hclass
      case appForceBad =>
          rename_i vs2 f hclass hlist hthunk
          have hlistAll : BigStepEvaluateList ck env { s with clock := clk }
              (e :: es) (s2Post, .val (v :: vs2)) :=
            BigStepEvaluateList.consVal ck env e es v vs2
              { s with clock := clk } st s2Post hevalVal hlist
          rcases hthunk with hbad | hnot | ⟨hne, happNone⟩
          · refine EvaluateState.exp ck env s s2Post clk
              (.app op (List.reverse es ++ [e])) c
              (.err (.abort .typeError)) bv ?_ hrest
            apply BigStepEvaluate.appForceBadRef
            · simpa [hrev] using hlistAll
            · exact hclass
            · simpa [List.reverse_cons] using hbad
          · refine EvaluateState.exp ck env s s2Post clk
              (.app op (List.reverse es ++ [e])) c
              (.err (.abort .typeError)) bv ?_ hrest
            apply BigStepEvaluate.appForceNotThunk
            · simpa [hrev] using hlistAll
            · exact hclass
            · simpa [List.reverse_cons] using hnot
          · refine EvaluateState.exp ck env s s2Post clk
              (.app op (List.reverse es ++ [e])) c
              (.err (.abort .typeError)) bv ?_ hrest
            apply BigStepEvaluate.appForceNoApp
            · simpa [hrev] using hlistAll
            · exact hclass
            · simpa [List.reverse_cons] using hne
            · exact happNone
      case appForceEvaluated =>
          rename_i vsPrime vs2 hclass hlist hthunk
          have hlistAll : BigStepEvaluateList ck env { s with clock := clk }
              (e :: es) (s2Post, .val (v :: vs2)) :=
            BigStepEvaluateList.consVal ck env e es v vs2
              { s with clock := clk } st s2Post hevalVal hlist
          refine EvaluateState.exp ck env s s2Post clk
            (.app op (List.reverse es ++ [e])) c (.val vsPrime) bv ?_ hrest
          apply BigStepEvaluate.appForceEvaluated
          · simpa [hrev] using hlistAll
          · exact hclass
          · simpa [List.reverse_cons] using hthunk
      case appForceTimeout =>
          rename_i vs2 f envE happ hclass hclock hlist hthunk
          have hlistAll : BigStepEvaluateList true env { s with clock := clk }
              (e :: es) (s2Post, .val (v :: vs2)) :=
            BigStepEvaluateList.consVal true env e es v vs2
              { s with clock := clk } st s2Post hevalVal hlist
          refine EvaluateState.exp true env s s2Post clk
            (.app op (List.reverse es ++ [e])) c
            (.err (.abort .timeoutError)) bv ?_ hrest
          apply BigStepEvaluate.appForceTimeout
          · simpa [hrev] using hlistAll
          · exact hclass
          · simpa [List.reverse_cons] using hthunk
          · exact happ
          · simp
          · exact hclock
      case appForceErr =>
          rename_i vs2 s2Arg f env' body err happ hclock hclass hlist
            hthunk hevalBody
          have hlistAll : BigStepEvaluateList ck env { s with clock := clk }
              (e :: es) (s2Arg, .val (v :: vs2)) :=
            BigStepEvaluateList.consVal ck env e es v vs2
              { s with clock := clk } st s2Arg hevalVal hlist
          refine EvaluateState.exp ck env s s2Post clk
            (.app op (List.reverse es ++ [e])) c (.err err) bv ?_ hrest
          apply BigStepEvaluate.appForceErr
          · simpa [hrev] using hlistAll
          · exact hclass
          · simpa [List.reverse_cons] using hthunk
          · exact happ
          · exact hclock
          · exact hevalBody
      case appForceUpdateNone =>
          rename_i vs2 s2Arg f env' body vsPrime happ hclock hclass hlist
            hthunk hevalBody hupdate
          have hlistAll : BigStepEvaluateList ck env { s with clock := clk }
              (e :: es) (s2Arg, .val (v :: vs2)) :=
            BigStepEvaluateList.consVal ck env e es v vs2
              { s with clock := clk } st s2Arg hevalVal hlist
          refine EvaluateState.exp ck env s s2Post clk
            (.app op (List.reverse es ++ [e])) c
            (.err (.abort .typeError)) bv ?_ hrest
          apply BigStepEvaluate.appForceUpdateNone
          · simpa [hrev] using hlistAll
          · exact hclass
          · simpa [List.reverse_cons] using hthunk
          · exact happ
          · exact hclock
          · exact hevalBody
          · simpa [List.reverse_cons] using hupdate
      case appForceUpdateSome =>
          rename_i vs2 s2Arg f env' body s3Arg vsPrime refs happ
            hclock hevalBody hclass hlist hthunk hupdate
          have hlistAll : BigStepEvaluateList ck env { s with clock := clk }
              (e :: es) (s2Arg, .val (v :: vs2)) :=
            BigStepEvaluateList.consVal ck env e es v vs2
              { s with clock := clk } st s2Arg hevalVal hlist
          refine EvaluateState.exp ck env s { s3Arg with refs := refs } clk
            (.app op (List.reverse es ++ [e])) c (.val vsPrime) bv ?_ hrest
          apply BigStepEvaluate.appForceUpdateSome
          · simpa [hrev] using hlistAll
          · exact hclass
          · simpa [List.reverse_cons] using hthunk
          · exact happ
          · exact hclock
          · exact hevalBody
          · simpa [List.reverse_cons] using hupdate
      case appBad =>
          rename_i vs2 hclass hlist happ
          have hlistAll : BigStepEvaluateList ck env { s with clock := clk }
              (e :: es) (s2Post, .val (v :: vs2)) :=
            BigStepEvaluateList.consVal ck env e es v vs2
              { s with clock := clk } st s2Post hevalVal hlist
          refine EvaluateState.exp ck env s s2Post clk
            (.app op (List.reverse es ++ [e])) c
            (.err (.abort .typeError)) bv ?_ hrest
          apply BigStepEvaluate.appBad
          · simpa [hrev] using hlistAll
          · simpa [List.reverse_cons] using happ
          · exact hclass.1
          · exact hclass.2
      case appErr =>
          rename_i err hlist
          have hlistAll : BigStepEvaluateList ck env { s with clock := clk }
              (e :: es) (s2Post, .err err) :=
            BigStepEvaluateList.consTailErr ck env e es v err
              { s with clock := clk } st s2Post hevalVal hlist
          refine EvaluateState.exp ck env s s2Post clk
            (.app op (List.reverse es ++ [e])) c (.err err) bv ?_ hrest
          apply BigStepEvaluate.appErr
          simpa [hrev] using hlistAll
  case err =>
      rename_i err hnot hrest
      have hrev : (List.reverse es ++ [e]).reverse = e :: es := by simp
      have hlistAll : BigStepEvaluateList ck env { s with clock := clk }
          (e :: es) (st, .err err) :=
        BigStepEvaluateList.consErr ck env e es err
          { s with clock := clk } st heval
      refine EvaluateState.exp ck env s st clk
        (.app op (List.reverse es ++ [e])) c (.err err) bv ?_ hrest
      apply BigStepEvaluate.appErr
      simpa [hrev] using hlistAll

private theorem op_eq_eval_of_getOpClass {op : Op}
    (h : getOpClass op = .evalOp) : op = .eval := by
  cases op with
  | eval => rfl
  | thunkOp t =>
      by_cases ht : t = .forceThunk
      · simp [getOpClass, ht] at h
      · simp [getOpClass, ht] at h
  | _ => simp [getOpClass] at h

private theorem evaluateCtxtCappCons {σ : Type}
    {ck : Bool} {env : SemEnv Value} {op : Op} {vs : List Value}
    {e : AstHOL.Exp} {es : List AstHOL.Exp} {v v2 : Value}
    {st0 st : State σ} {res2 : Result Value Value} {s2 : State σ}
    (heval : BigStepEvaluate ck env st0 e (st, .val v2))
    (hctxt : EvaluateCtxt ck env st (.capp op (v :: vs) () es) v2
      (s2, res2)) :
    EvaluateCtxt ck env st0 (.capp op vs () (e :: es)) v (s2, res2) := by
  cases hctxt with
  | appFunApp =>
      rename_i vs2 env' e' s2s hclock hclass hlist happ heval_body
      exact EvaluateCtxt.appFunApp ck env op (e :: es) v vs (v2 :: vs2)
        env' e' st0 s2s (s2, res2)
        (BigStepEvaluateList.consVal ck env e es v2 vs2 st0 st s2s heval hlist)
        (by simpa [List.reverse_cons, List.append_assoc] using happ)
        hclock hclass heval_body
  | appFunAppTimeout =>
      rename_i vs2 env' e' hclass happ hclock hlist
      exact EvaluateCtxt.appFunAppTimeout env op (e :: es) v vs
        (v2 :: vs2) env' e' st0 s2
        (BigStepEvaluateList.consVal true env e es v2 vs2 st0 st s2 heval hlist)
        (by simpa [List.reverse_cons, List.append_assoc] using happ)
        hclock hclass
  | appFunAppNone =>
      rename_i vs2 hclass happ hlist
      exact EvaluateCtxt.appFunAppNone ck env op (e :: es) v vs
        (v2 :: vs2) st0 s2
        (BigStepEvaluateList.consVal ck env e es v2 vs2 st0 st s2 heval hlist)
        (by simpa [List.reverse_cons, List.append_assoc] using happ) hclass
  | appSimple =>
      rename_i vs2 s2s newRefs newFfi hclass hlist happ
      exact EvaluateCtxt.appSimple ck env op (e :: es) v vs
        (v2 :: vs2) st0 s2s newRefs newFfi res2 hclass
        (BigStepEvaluateList.consVal ck env e es v2 vs2 st0 st s2s heval hlist)
        (by simpa [List.reverse_cons, List.append_assoc] using happ)
  | appForceBad =>
      rename_i vs2 f hclass hlist hthunk
      exact EvaluateCtxt.appForceBad ck env op (e :: es) v vs
        (v2 :: vs2) st0 s2 f hclass
        (BigStepEvaluateList.consVal ck env e es v2 vs2 st0 st s2 heval hlist)
        (by simpa [List.reverse_cons, List.append_assoc] using hthunk)
  | appForceEvaluated =>
      rename_i vsPrime vs2 hclass hlist hthunk
      exact EvaluateCtxt.appForceEvaluated ck env op (e :: es)
        v vsPrime vs (v2 :: vs2) st0 s2 hclass
        (BigStepEvaluateList.consVal ck env e es v2 vs2 st0 st s2 heval hlist)
        (by simpa [List.reverse_cons, List.append_assoc] using hthunk)
  | appForceTimeout =>
      rename_i vs2 f envE happ hclass hclock hlist hthunk
      exact EvaluateCtxt.appForceTimeout env op (e :: es) v vs
        (v2 :: vs2) st0 s2 f envE hclass
        (BigStepEvaluateList.consVal true env e es v2 vs2 st0 st s2 heval hlist)
        (by simpa [List.reverse_cons, List.append_assoc] using hthunk)
        happ hclock
  | appForceErr =>
      rename_i vs2 s2s f env' e' err happ hclock hclass hlist hthunk heval_body
      exact EvaluateCtxt.appForceErr ck env op (e :: es) v vs
        (v2 :: vs2) st0 s2s f env' e' s2 err hclass
        (BigStepEvaluateList.consVal ck env e es v2 vs2 st0 st s2s heval hlist)
        (by simpa [List.reverse_cons, List.append_assoc] using hthunk)
        happ hclock heval_body
  | appForceUpdateNone =>
      rename_i vs2 s2s f env' e' vsPrime happ hclock hclass hlist hthunk
        heval_body hupdate
      exact EvaluateCtxt.appForceUpdateNone ck env op (e :: es) v vs
        (v2 :: vs2) st0 s2s f env' e' s2 vsPrime hclass
        (BigStepEvaluateList.consVal ck env e es v2 vs2 st0 st s2s heval hlist)
        (by simpa [List.reverse_cons, List.append_assoc] using hthunk)
        happ hclock heval_body
        (by simpa [List.reverse_cons, List.append_assoc] using hupdate)
  | appForceUpdateSome =>
      rename_i vs2 s2s f env' e' s3 vsPrime refs happ hclock heval_body
        hclass hlist hthunk hupdate
      exact EvaluateCtxt.appForceUpdateSome ck env op (e :: es) v vs
        (v2 :: vs2) st0 s2s f env' e' s3 vsPrime refs hclass
        (BigStepEvaluateList.consVal ck env e es v2 vs2 st0 st s2s heval hlist)
        (by simpa [List.reverse_cons, List.append_assoc] using hthunk)
        happ hclock heval_body
        (by simpa [List.reverse_cons, List.append_assoc] using hupdate)
  | appBad =>
      rename_i vs2 hclass hlist happ
      exact EvaluateCtxt.appBad ck env op (e :: es) v vs (v2 :: vs2)
        st0 s2 hclass
        (BigStepEvaluateList.consVal ck env e es v2 vs2 st0 st s2 heval hlist)
        (by simpa [List.reverse_cons, List.append_assoc] using happ)
  | appErr =>
      rename_i err hlist
      exact EvaluateCtxt.appErr ck env op (e :: es) v vs st0 s2 err
        (BigStepEvaluateList.consTailErr ck env e es v2 err st0 st s2 heval hlist)


/-- HOL `one_step_backward` (`bigSmallEquivScript.sml:901-1015`).
    Proof-length note: HOL's proof is 107 lines; this port is 1283 lines with
    the private helpers counted (1195 own lines and 88 helper lines, about
    12.0x), because each small-step expression and continuation-frame case is
    expanded explicitly into its big-step constructor. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "one_step_backward" 901]
theorem oneStepBackward {σ : Type} :
    ∀ (env : SemEnv Value) (s : State σ) (e : ExpValExn)
      (c : List SmallCtxt) (env' : SemEnv Value) (e' : ExpValExn)
      (c' : List SmallCtxt) (ck : Bool)
      (bv : State σ × Result Value Value)
      (refs : Store Value) (ffi : HolFfiState σ)
      (refs' : Store Value) (ffi' : HolFfiState σ),
      smallEStep (env, (refs, ffi), e, c) =
          .estep (env', (refs', ffi'), e', c') ∧
        EvaluateState ck (env', { s with refs := refs', ffi := ffi' }, e', c') bv →
      EvaluateState ck (env, { s with refs := refs, ffi := ffi }, e, c) bv := by
  intro env s e c env' e' c' ck bv refs ffi refs' ffi' h
  rcases h with ⟨hstep, hEval⟩
  cases e with
  | exp e0 =>
      cases e0 with
      | lit l =>
          simp only [smallEStep, smallReturn] at hstep
          cases hstep
          cases hEval
          rename_i clk hctxts
          refine EvaluateState.exp ck env _ _ clk (.lit l) c _ bv
            (BigStepEvaluate.lit ck env l _) hctxts
      | raise e1 =>
          simp only [smallEStep, smallPush] at hstep
          cases hstep
          cases hEval
          rename_i st clk res heval1 hctxts1
          cases res with
          | val v =>
              cases hctxts1
              rename_i s2 res2 hctxt hrest
              cases hctxt
              exact EvaluateState.exp ck env _ st clk (.raise e1) c
                (.err (.raise v)) bv
                (BigStepEvaluate.raiseRval ck env e1 _ st v heval1) hrest
          | err err =>
              cases hctxts1
              rename_i hnot hrest
              exact EvaluateState.exp ck env _ st clk (.raise e1) c
                (.err err) bv
                (BigStepEvaluate.raiseRerr ck env e1 _ st err heval1) hrest
      | handle e1 pes =>
          simp only [smallEStep, smallPush] at hstep
          cases hstep
          cases hEval
          rename_i st clk res heval1 hctxts1
          cases res with
          | val v =>
              cases hctxts1
              rename_i s2 res2 hctxt hrest
              cases hctxt
              exact EvaluateState.exp ck env _ st clk (.handle e1 pes) c
                (.val v) bv
                (BigStepEvaluate.handleRval ck env e1 pes _ st v heval1) hrest
          | err err =>
              cases err with
              | raise v =>
                  cases hctxts1
                  case err =>
                      rename_i hnot hrest
                      exfalso
                      rcases hnot with h | h
                      · exact h pes rfl
                      · exact h v rfl
                  case handleNoMatch =>
                      rename_i hcan hrest
                      exact EvaluateState.exp ck env _ st clk (.handle e1 pes) c
                        (.err (.abort .typeError)) bv
                        (BigStepEvaluate.handleNoMatch ck env e1 pes v _ st
                          heval1 hcan) hrest
                  case handleMatch =>
                      rename_i s' res1 hmatch hcan hrest
                      exact EvaluateState.exp ck env _ s' clk
                        (.handle e1 pes) c res1 bv
                        (BigStepEvaluate.handleMatch ck env e1 pes v _ st
                          (s', res1) heval1 hmatch hcan) hrest
              | abort a =>
                  cases hctxts1
                  rename_i hnot hrest
                  exact EvaluateState.exp ck env _ st clk (.handle e1 pes) c
                    (.err (.abort a)) bv
                    (BigStepEvaluate.handleAbort ck env e1 pes _ st a heval1)
                    hrest
      | var n =>
          simp only [smallEStep] at hstep
          cases hlook : nsLookup env.v n with
          | none => simp [hlook] at hstep
          | some v =>
              simp only [hlook, smallReturn] at hstep
              cases hstep
              cases hEval
              rename_i clk hctxts
              refine EvaluateState.exp ck env _ _ clk (.var n) c _ bv
                (BigStepEvaluate.varSome ck env n v _ hlook) hctxts
      | fn n body =>
          simp only [smallEStep, smallReturn] at hstep
          cases hstep
          cases hEval
          rename_i clk hctxts
          refine EvaluateState.exp ck env _ _ clk (.fn n body) c _ bv
            (BigStepEvaluate.fn ck env n body _) hctxts
      | letrec funs body =>
          simp only [smallEStep] at hstep
          by_cases hdist : (funs.map Prod.fst).Nodup
          · simp only [hdist] at hstep
            cases hstep
            cases hEval
            rename_i st clk res hevalBody hctxts
            exact EvaluateState.exp ck env _ st clk (.letrec funs body) c
              res bv
              (BigStepEvaluate.letrecOk ck env funs body (st, res) _
                hdist hevalBody) hctxts
          · simp [hdist] at hstep
      | tannot e1 t =>
          simp only [smallEStep, smallPush] at hstep
          cases hstep
          cases hEval
          rename_i st clk res heval1 hctxts1
          cases res with
          | val v =>
              cases hctxts1
              rename_i s2 res2 hctxt hrest
              cases hctxt
              exact EvaluateState.exp ck env _ st clk (.tannot e1 t) c
                (.val v) bv
                (BigStepEvaluate.tannot ck env e1 t _ (st, .val v) heval1)
                hrest
          | err err =>
              cases hctxts1
              rename_i hnot hrest
              exact EvaluateState.exp ck env _ st clk (.tannot e1 t) c
                (.err err) bv
                (BigStepEvaluate.tannot ck env e1 t _ (st, .err err) heval1)
                hrest
      | lannot e1 l =>
          simp only [smallEStep, smallPush] at hstep
          cases hstep
          cases hEval
          rename_i st clk res heval1 hctxts1
          cases res with
          | val v =>
              cases hctxts1
              rename_i s2 res2 hctxt hrest
              cases hctxt
              exact EvaluateState.exp ck env _ st clk (.lannot e1 l) c
                (.val v) bv
                (BigStepEvaluate.lannot ck env e1 l _ (st, .val v) heval1)
                hrest
          | err err =>
              cases hctxts1
              rename_i hnot hrest
              exact EvaluateState.exp ck env _ st clk (.lannot e1 l) c
                (.err err) bv
                (BigStepEvaluate.lannot ck env e1 l _ (st, .err err) heval1)
                hrest
      | log op e1 e2 =>
          simp only [smallEStep, smallPush] at hstep
          cases hstep
          cases hEval
          rename_i st clk res heval1 hctxts1
          cases res with
          | val v =>
              cases hctxts1
              rename_i s2Post resPost hctxt hrest
              cases hctxt
              case logExp =>
                  rename_i e' hlog heval2
                  exact EvaluateState.exp ck env _ s2Post clk
                    (.log op e1 e2) c resPost bv
                    (BigStepEvaluate.logExp ck env op e1 e2 v e'
                      (s2Post, resPost) _ st heval1 hlog heval2)
                    hrest
              case logVal =>
                  rename_i v' hlog
                  exact EvaluateState.exp ck env _ st clk
                    (.log op e1 e2) c (.val v') bv
                    (BigStepEvaluate.logVal ck env op e1 e2 v v'
                      _ st heval1 hlog)
                    hrest
              case logNone =>
                  rename_i hlog
                  exact EvaluateState.exp ck env _ st clk
                    (.log op e1 e2) c (.err (.abort .typeError)) bv
                    (BigStepEvaluate.logNone ck env op e1 e2 v
                      _ st heval1 hlog)
                    hrest
          | err err =>
              cases hctxts1
              rename_i hnot hrest
              exact EvaluateState.exp ck env _ st clk (.log op e1 e2) c
                (.err err) bv
                (BigStepEvaluate.logErr ck env op e1 e2 err _ st heval1)
                hrest
      | if_ e1 e2 e3 =>
          simp only [smallEStep, smallPush] at hstep
          cases hstep
          cases hEval
          rename_i st clk res heval1 hctxts1
          cases res with
          | val v =>
              cases hctxts1
              rename_i s2Post resPost hctxt hrest
              cases hctxt
              case ifExp =>
                  rename_i e' hif heval2
                  exact EvaluateState.exp ck env _ s2Post clk
                    (.if_ e1 e2 e3) c resPost bv
                    (BigStepEvaluate.ifExp ck env e1 e2 e3 v e'
                      (s2Post, resPost) _ st heval1 hif heval2)
                    hrest
              case ifNone =>
                  rename_i hif
                  exact EvaluateState.exp ck env _ st clk
                    (.if_ e1 e2 e3) c (.err (.abort .typeError)) bv
                    (BigStepEvaluate.ifNone ck env e1 e2 e3 v
                      _ st heval1 hif)
                    hrest
          | err err =>
              cases hctxts1
              rename_i hnot hrest
              exact EvaluateState.exp ck env _ st clk (.if_ e1 e2 e3) c
                (.err err) bv
                (BigStepEvaluate.ifErr ck env e1 e2 e3 err _ st heval1)
                hrest
      | mat e1 pes =>
          simp only [smallEStep, smallPush] at hstep
          cases hstep
          cases hEval
          rename_i st clk res heval1 hctxts1
          cases res with
          | val v =>
              cases hctxts1
              rename_i s2Post resPost hctxt hrest
              cases hctxt
              case matCheck =>
                  rename_i hcan hmatch
                  exact EvaluateState.exp ck env _ s2Post clk
                    (.mat e1 pes) c resPost bv
                    (BigStepEvaluate.matMatch ck env e1 pes v
                      (s2Post, resPost) _ st heval1 hmatch hcan)
                    hrest
              case matCheckFail =>
                  rename_i hcan
                  exact EvaluateState.exp ck env _ st clk
                    (.mat e1 pes) c (.err (.abort .typeError)) bv
                    (BigStepEvaluate.matNoMatch ck env e1 pes v
                      _ st heval1 hcan)
                    hrest
          | err err =>
              cases hctxts1
              rename_i hnot hrest
              exact EvaluateState.exp ck env _ st clk (.mat e1 pes) c
                (.err err) bv
                (BigStepEvaluate.matErr ck env e1 pes err _ st heval1)
                hrest
      | let_ n e1 e2 =>
          simp only [smallEStep, smallPush] at hstep
          cases hstep
          cases hEval
          rename_i st clk res heval1 hctxts1
          cases res with
          | val v =>
              cases hctxts1
              rename_i s2Post resPost hctxt hrest
              cases hctxt
              rename_i heval2
              exact EvaluateState.exp ck env _ s2Post clk
                (.let_ n e1 e2) c resPost bv
                (BigStepEvaluate.letExp ck env n e1 e2 v
                  (s2Post, resPost) _ st heval1 heval2)
                hrest
          | err err =>
              cases hctxts1
              rename_i hnot hrest
              exact EvaluateState.exp ck env _ st clk (.let_ n e1 e2) c
                (.err err) bv
                (BigStepEvaluate.letErr ck env n e1 e2 err _ st heval1)
                hrest
      | con cn es =>
          by_cases hcheck : doConCheck env.c cn es.length = true
          · simp only [smallEStep, hcheck, ↓reduceIte] at hstep
            cases hrev : es.reverse with
            | nil =>
                have hes : es = [] := by simpa using hrev
                subst hes
                simp only [List.reverse_nil] at hstep
                cases hb : buildConv env.c cn [] with
                | none => simp [hb] at hstep
                | some v =>
                    simp only [hb, smallReturn] at hstep
                    cases hstep
                    cases hEval
                    rename_i clk hctxts
                    refine EvaluateState.exp ck env _ _ clk (.con cn []) c
                      (.val v) bv ?_ hctxts
                    apply BigStepEvaluate.conNone (vs := [])
                    · simpa using hcheck
                    · simpa using hb
                    · exact BigStepEvaluateList.nil ck env _
            | cons e es' =>
                have hes : es = es'.reverse ++ [e] := by
                  have h := congrArg List.reverse hrev
                  simpa [List.reverse_cons] using h
                simp only [hrev, smallPush] at hstep
                cases hstep
                cases hEval
                rename_i st clk res heval hctxts
                cases res with
                | val v1 =>
                    cases hctxts
                    rename_i s2 res2 hctxt hrest
                    cases hctxt with
                    | conOk =>
                        rename_i v' vs' hcheck2 hbuild hlist
                        have hbuildFull :
                            buildConv env.c cn (v1 :: vs').reverse = some v' := by
                          simpa [List.reverse_cons] using hbuild
                        have hlistFull : BigStepEvaluateList ck env
                            { s with refs := refs, ffi := ffi, clock := clk }
                            (e :: es') (s2, .val (v1 :: vs')) :=
                          BigStepEvaluateList.consVal ck env e es' v1 vs'
                            { s with refs := refs, ffi := ffi, clock := clk }
                            st s2 (by simpa using heval) hlist
                        have hcon : BigStepEvaluate ck env
                            { s with refs := refs, ffi := ffi, clock := clk }
                            (.con cn es) (s2, .val v') := by
                          refine BigStepEvaluate.conNone ck env cn es
                            (v1 :: vs') _ s2 v' hcheck hbuildFull ?_
                          simpa [hrev] using hlistFull
                        exact EvaluateState.exp ck env _ _ clk (.con cn es) c
                          (.val v') bv hcon hrest
                    | conBad =>
                        rename_i hcheck2
                        exfalso
                        apply hcheck2
                        simpa [hes, List.length_append] using hcheck
                    | conErr =>
                        rename_i err' hcheck2 hlist
                        have hlistFull : BigStepEvaluateList ck env
                            { s with refs := refs, ffi := ffi, clock := clk }
                            (e :: es') (s2, .err err') :=
                          BigStepEvaluateList.consTailErr ck env e es' v1 err'
                            { s with refs := refs, ffi := ffi, clock := clk }
                            st s2 (by simpa using heval) hlist
                        have hcon : BigStepEvaluate ck env
                            { s with refs := refs, ffi := ffi, clock := clk }
                            (.con cn es) (s2, .err err') := by
                          refine BigStepEvaluate.conErr ck env cn es err'
                            { s with refs := refs, ffi := ffi, clock := clk }
                            s2 hcheck ?_
                          simpa [hrev] using hlistFull
                        exact EvaluateState.exp ck env _ _ clk (.con cn es) c
                          (.err err') bv hcon hrest
                | err err =>
                    cases hctxts
                    rename_i hnot hrest
                    have hlistFull : BigStepEvaluateList ck env
                        { s with refs := refs, ffi := ffi, clock := clk }
                        (e :: es') (st, .err err) :=
                      BigStepEvaluateList.consErr ck env e es' err
                        { s with refs := refs, ffi := ffi, clock := clk }
                        st (by simpa using heval)
                    have hcon : BigStepEvaluate ck env
                        { s with refs := refs, ffi := ffi, clock := clk }
                        (.con cn es) (st, .err err) := by
                      refine BigStepEvaluate.conErr ck env cn es err
                        { s with refs := refs, ffi := ffi, clock := clk }
                        st hcheck ?_
                      simpa [hrev] using hlistFull
                    exact EvaluateState.exp ck env _ _ clk (.con cn es) c
                      (.err err) bv hcon hrest
          · simp [smallEStep, hcheck] at hstep
      | app op es =>
          cases hrev : es.reverse with
          | cons e es' =>
              have hes : es = es'.reverse ++ [e] := by
                have h := congrArg List.reverse hrev
                simpa [List.reverse_cons] using h
              simp only [smallEStep, hrev, smallPush] at hstep
              cases hstep
              rw [hes]
              exact evaluateStateAppCons ck env { s with refs := refs, ffi := ffi }
                e op es' c bv hEval
          | nil =>
              have hes : es = [] := by simpa using hrev
              subst hes
              simp only [smallEStep, List.reverse_nil] at hstep
              cases hg : getOpClass op with
              | funApp =>
                  simp [smallApplication, hg, doOpApp] at hstep
              | force =>
                  simp [smallApplication, hg] at hstep
              | evalOp =>
                  have hop := op_eq_eval_of_getOpClass hg
                  subst hop
                  simp [smallApplication, hg, doApp,
                    doAppNumericCore, doAppBasic] at hstep
              | simple =>
                  simp only [smallApplication, hg] at hstep
                  cases hdo : doApp (refs, ffi) op [] with
                  | none => simp [hdo] at hstep
                  | some p =>
                      rcases p with ⟨⟨refs', ffi'⟩, res⟩
                      simp only [hdo] at hstep
                      cases res with
                      | val v =>
                          simp only [smallReturn] at hstep
                          cases hstep
                          cases hEval
                          rename_i clk hctxts
                          have hclass : BigStepOpClass op .simple :=
                            ((getOpClassOpClass op).2.1).mp hg
                          have hdo' : doApp (refs, ffi) op ([] : List Value).reverse =
                              some ((refs', ffi'), .val v) := by
                            simpa using hdo
                          have hcon : BigStepEvaluate ck env
                              { s with refs := refs, ffi := ffi, clock := clk }
                              (.app op [])
                              ({ s with refs := refs', ffi := ffi', clock := clk },
                                .val v) := by
                            refine BigStepEvaluate.appSimple ck env op []
                              ([] : List Value) (.val v) _ _ refs' ffi'
                              (BigStepEvaluateList.nil ck env _) ?_ hclass
                            simpa using hdo'
                          exact EvaluateState.exp ck env _ _ clk (.app op []) c
                            (.val v) bv hcon hctxts
                      | err err =>
                          cases err with
                          | raise v =>
                              cases hstep
                              cases hEval
                              rename_i clk hctxts
                              have hclass : BigStepOpClass op .simple :=
                                ((getOpClassOpClass op).2.1).mp hg
                              have hdo' : doApp (refs, ffi) op
                                  ([] : List Value).reverse =
                                  some ((refs', ffi'), .err (.raise v)) := by
                                simpa using hdo
                              let stOut : State σ :=
                                { s with refs := refs', ffi := ffi', clock := clk }
                              have hcon : BigStepEvaluate ck env
                                  { s with refs := refs, ffi := ffi, clock := clk }
                                  (.app op []) (stOut, .err (.raise v)) := by
                                refine BigStepEvaluate.appSimple ck env op []
                                  ([] : List Value) (.err (.raise v)) _ _ refs' ffi'
                                  (BigStepEvaluateList.nil ck env _) ?_ hclass
                                simpa using hdo'
                              exact EvaluateState.exp ck env _ _ clk (.app op []) c
                                (.err (.raise v)) bv hcon hctxts
                          | abort a => simp at hstep

  | val v =>
      simp only [smallEStep] at hstep
      cases c with
      | nil => simp [smallContinue] at hstep
      | cons c cs =>
          rcases c with ⟨cf, env_c⟩
          cases cf with
          | craise _ =>
              simp only [smallContinue] at hstep
              cases hstep
              cases hEval
              rename_i clk hctxts
              refine EvaluateState.val ck env _ clk v _ bv ?_
              exact EvaluateCtxts.cons ck _ _ _ (.craise ()) v _
                (.err (.raise v)) bv (EvaluateCtxt.craise ck _ _ v) hctxts
          | chandle _ pes =>
              simp only [smallContinue, smallReturn] at hstep
              cases hstep
              cases hEval
              rename_i clk hctxts
              refine EvaluateState.val ck env _ clk v _ bv ?_
              exact EvaluateCtxts.cons ck _ _ _ (.chandle () pes) v _
                (.val v) bv (EvaluateCtxt.chandle ck _ pes _ v) hctxts
          | capp op vs _ es =>
              cases es with
              | nil =>
                  simp only [smallContinue] at hstep
                  cases hg : getOpClass op with
                  | funApp =>
                      simp only [smallApplication, hg] at hstep
                      cases hdo : doOpApp (v :: vs) with
                      | none => simp [hdo] at hstep
                      | some p =>
                          rcases p with ⟨env1, e'⟩
                          simp only [hdo] at hstep
                          cases hstep
                          cases hEval
                          rename_i st clk res heval hctxts
                          let s0 : State σ :=
                            { s with refs := refs, ffi := ffi }
                          let clk' : Nat := if ck then clk + 1 else clk
                          let stIn : State σ := { s0 with clock := clk' }
                          have hstate :
                              (if ck = true then
                                { stIn with clock := stIn.clock - 1 } else stIn) =
                                { s0 with clock := clk } := by
                            cases ck with
                            | false => simp [stIn, clk', s0]
                            | true => simp [stIn, clk', s0]
                          have hclock : ck = true → stIn.clock ≠ 0 := by
                            intro hck
                            simp [stIn, clk', hck]
                          have hclass : BigStepOpClass op .funApp :=
                            ((getOpClassOpClass op).1).mp hg
                          have heval0 : BigStepEvaluate ck env'
                              { s0 with clock := clk } e' (st, res) := by
                            simpa [s0] using heval
                          have hctxt : EvaluateCtxt ck env_c stIn
                              (.capp op vs () []) v (st, res) := by
                            refine EvaluateCtxt.appFunApp ck env_c op [] v vs []
                              env' e' stIn stIn (st, res)
                              (BigStepEvaluateList.nil ck env_c stIn) ?_ ?_ ?_ ?_
                            · simpa [List.append_nil] using hdo
                            · exact hclock
                            · exact hclass
                            · simpa [hstate] using heval0
                          refine EvaluateState.val ck env _ clk' v _ bv ?_
                          exact EvaluateCtxts.cons ck env_c stIn st
                            (.capp op vs () []) v c' res bv hctxt hctxts
                  | force =>
                      cases vs with
                      | cons x xs => simp [smallApplication, hg] at hstep
                      | nil =>
                          cases v with
                          | loc b n =>
                              simp only [smallApplication, hg] at hstep
                              cases hd : destThunk [.loc b n] refs with
                              | badRef => simp [hd] at hstep
                              | notThunk => simp [hd] at hstep
                              | isThunk mode value =>
                                  cases mode with
                                  | evaluated =>
                                      simp only [hd] at hstep
                                      cases hstep
                                      cases hEval
                                      rename_i clk hctxts
                                      let st0 : State σ :=
                                        { s with refs := refs, ffi := ffi, clock := clk }
                                      have hclass : BigStepOpClass op .force :=
                                        ((getOpClassOpClass op).2.2).mp hg
                                      have hthunk :
                                          destThunk ([] ++ [Value.loc b n] ++ [])
                                            st0.refs =
                                            .isThunk .evaluated value := by
                                        simpa [st0] using hd
                                      have hctxt : EvaluateCtxt ck env' st0
                                          (.capp op [] () []) (Value.loc b n)
                                          (st0, .val value) :=
                                        EvaluateCtxt.appForceEvaluated ck env' op []
                                          (Value.loc b n) value [] [] st0 st0 hclass
                                          (BigStepEvaluateList.nil ck env' st0) hthunk
                                      refine EvaluateState.val ck env _ clk _ _ bv ?_
                                      exact EvaluateCtxts.cons ck env' st0 st0
                                        (.capp op [] () []) (Value.loc b n) c'
                                        (.val value) bv hctxt hctxts
                                  | notEvaluated =>
                                      simp only [hd] at hstep
                                      cases hstep
                                      cases hEval
                                      rename_i clk hctxts
                                      let st0 : State σ :=
                                        { s with refs := refs, ffi := ffi, clock := clk }
                                      have hb : b = false := by
                                        cases b with
                                        | false => rfl
                                        | true =>
                                            cases hs : storeLookup n refs with
                                            | none => simp [destThunk, hs] at hd
                                            | some sv =>
                                                cases sv with
                                                | refv _ => simp [destThunk, hs] at hd
                                                | w8array _ => simp [destThunk, hs] at hd
                                                | varray _ => simp [destThunk, hs] at hd
                                                | thunk _ _ => simp [destThunk, hs] at hd
                                      have hthunk0 :
                                          destThunk ([] ++ [Value.loc b n] ++ [])
                                            st0.refs =
                                            .isThunk .notEvaluated value := by
                                        simpa [st0, hb, List.append_nil] using hd
                                      have hclassForce : BigStepOpClass op .force :=
                                        ((getOpClassOpClass op).2.2).mp hg
                                      cases hctxts
                                      rename_i sApp resApp hctxtApp hrestApp
                                      cases hctxtApp with
                                      | appFunApp =>
                                          rename_i vs2 env_app e_app s2s hclock_app
                                            hclass_app hlist_app happ_app heval_app
                                          cases hlist_app
                                          have happ0 :
                                              doOpApp [value, .conv none []] =
                                                some (env_app, e_app) := by
                                            simpa using happ_app
                                          have hclock0 :
                                              ck = true → st0.clock ≠ 0 := by
                                            simpa [st0] using hclock_app
                                          have heval0 :
                                              BigStepEvaluate ck env_app
                                                (if ck = true then
                                                  { st0 with clock := st0.clock - 1 }
                                                else st0)
                                                e_app (sApp, resApp) := by
                                            simpa [st0] using heval_app
                                          cases resApp with
                                          | val vsPrime =>
                                              cases hrestApp
                                              rename_i sForce resForce hctxtForce hrestFinal
                                              cases hctxtForce with
                                              | forceBad =>
                                                  rename_i mode badVal hbad
                                                  have hupdate :
                                                      updateThunk
                                                        ([] ++ [Value.loc b n] ++ [])
                                                        sApp.refs [vsPrime] = none := by
                                                    rcases hbad with h | h | ⟨h, hassign⟩
                                                    · simp [updateThunk, hb, h]
                                                    · simp [updateThunk, hb, h]
                                                    · simp [updateThunk, hb, h, hassign]
                                                  have hctxtForceOrig :
                                                      EvaluateCtxt ck env' st0
                                                        (.capp op [] () [])
                                                        (Value.loc b n)
                                                        (sApp, .err (.abort .typeError)) :=
                                                    EvaluateCtxt.appForceUpdateNone ck env'
                                                      op [] (Value.loc b n) [] [] st0 st0
                                                      value env_app e_app sApp vsPrime
                                                      hclassForce
                                                      (BigStepEvaluateList.nil ck env' st0)
                                                      hthunk0 happ0 hclock0 heval0 hupdate
                                                  refine EvaluateState.val ck env _ clk
                                                    (Value.loc b n) _ bv ?_
                                                  exact EvaluateCtxts.cons ck env' st0 sApp
                                                    (.capp op [] () []) (Value.loc b n) cs
                                                    (.err (.abort .typeError)) bv
                                                    hctxtForceOrig hrestFinal
                                              | forceOk =>
                                                  rename_i refsForce hdest hassign
                                                  have hupdate :
                                                      updateThunk
                                                        ([] ++ [Value.loc b n] ++ [])
                                                        sApp.refs [vsPrime] =
                                                        some refsForce := by
                                                    simp [updateThunk, hb, hdest, hassign]
                                                  have hctxtForceOrig :
                                                      EvaluateCtxt ck env' st0
                                                        (.capp op [] () [])
                                                        (Value.loc b n)
                                                        ({ sApp with refs := refsForce },
                                                          .val vsPrime) :=
                                                    EvaluateCtxt.appForceUpdateSome ck env'
                                                      op [] (Value.loc b n) [] [] st0 st0
                                                      value env_app e_app sApp vsPrime refsForce
                                                      hclassForce
                                                      (BigStepEvaluateList.nil ck env' st0)
                                                      hthunk0 happ0 hclock0 heval0 hupdate
                                                  refine EvaluateState.val ck env _ clk
                                                    (Value.loc b n) _ bv ?_
                                                  exact EvaluateCtxts.cons ck env' st0
                                                    { sApp with refs := refsForce }
                                                    (.capp op [] () []) (Value.loc b n) cs
                                                    (.val vsPrime) bv hctxtForceOrig hrestFinal
                                          | err err =>
                                              cases hrestApp
                                              rename_i hnot hrestFinal
                                              have hctxtForceOrig :
                                                  EvaluateCtxt ck env' st0
                                                    (.capp op [] () [])
                                                    (Value.loc b n) (sApp, .err err) :=
                                                EvaluateCtxt.appForceErr ck env' op []
                                                  (Value.loc b n) [] [] st0 st0 value
                                                  env_app e_app sApp err hclassForce
                                                  (BigStepEvaluateList.nil ck env' st0)
                                                  hthunk0 happ0 hclock0 (by simpa using heval0)
                                              refine EvaluateState.val ck env _ clk
                                                (Value.loc b n) _ bv ?_
                                              exact EvaluateCtxts.cons ck env' st0 sApp
                                                (.capp op [] () []) (Value.loc b n) cs
                                                (.err err) bv hctxtForceOrig hrestFinal
                                      | appFunAppTimeout =>
                                          rename_i vs2 env_app e_app hclass_app
                                            happ_app hclock_app hlist_app
                                          cases hlist_app
                                          have happ0 :
                                              doOpApp [value, .conv none []] =
                                                some (env_app, e_app) := by
                                            simpa using happ_app
                                          have hclock0 : st0.clock = 0 := by
                                            simpa [st0] using hclock_app
                                          cases hrestApp
                                          rename_i hnot hrestFinal
                                          have hctxtForceOrig :
                                              EvaluateCtxt true env' st0
                                                (.capp op [] () [])
                                                (Value.loc b n)
                                                (st0, .err (.abort .timeoutError)) :=
                                            EvaluateCtxt.appForceTimeout env' op []
                                              (Value.loc b n) [] [] st0 st0 value
                                              (env_app, e_app) hclassForce
                                              (BigStepEvaluateList.nil true env' st0)
                                              hthunk0 happ0 hclock0
                                          refine EvaluateState.val true env _ clk
                                            (Value.loc b n) _ bv ?_
                                          exact EvaluateCtxts.cons true env' st0 st0
                                            (.capp op [] () []) (Value.loc b n) cs
                                            (.err (.abort .timeoutError)) bv
                                            hctxtForceOrig (by simpa using hrestFinal)
                                      | appFunAppNone =>
                                          rename_i vs2 hclass_app happ_app hlist_app
                                          cases hlist_app
                                          have happ0 : doOpApp [value, .conv none []] = none := by
                                            simpa using happ_app
                                          cases hrestApp
                                          rename_i hnot hrestFinal
                                          have hctxtForceOrig :
                                              EvaluateCtxt ck env' st0
                                                (.capp op [] () [])
                                                (Value.loc b n)
                                                (st0, .err (.abort .typeError)) :=
                                            EvaluateCtxt.appForceBad ck env' op []
                                              (Value.loc b n) [] [] st0 st0 value
                                              hclassForce
                                              (BigStepEvaluateList.nil ck env' st0)
                                              (Or.inr (Or.inr ⟨hthunk0, happ0⟩))
                                          refine EvaluateState.val ck env _ clk
                                            (Value.loc b n) _ bv ?_
                                          exact EvaluateCtxts.cons ck env' st0 st0
                                            (.capp op [] () []) (Value.loc b n) cs
                                            (.err (.abort .typeError)) bv
                                            hctxtForceOrig hrestFinal
                                      | appSimple =>
                                          rename_i vs2 s2s newRefs newFfi
                                            hclass_bad hlist_app happ_app
                                          exfalso
                                          exact ((opClass11 .opapp).2.2
                                            BigStepOpClass.opapp).1 hclass_bad
                                      | appForceBad =>
                                          rename_i vs2 f hclass_bad hlist_app hthunk_app
                                          exfalso
                                          exact ((opClass11 .opapp).2.2
                                            BigStepOpClass.opapp).2 hclass_bad
                                      | appForceEvaluated =>
                                          rename_i vsPrime vs2 hclass_bad hlist_app hthunk_app
                                          exfalso
                                          exact ((opClass11 .opapp).2.2
                                            BigStepOpClass.opapp).2 hclass_bad
                                      | appForceTimeout =>
                                          rename_i vs2 f envE happ_app hclass_bad
                                            hclock_app hlist_app hthunk_app
                                          exfalso
                                          exact ((opClass11 .opapp).2.2
                                            BigStepOpClass.opapp).2 hclass_bad
                                      | appForceErr =>
                                          rename_i vs2 s2s f env_app e_app err
                                            happ_app hclock_app hclass_bad hlist_app
                                            hthunk_app heval_app
                                          exfalso
                                          exact ((opClass11 .opapp).2.2
                                            BigStepOpClass.opapp).2 hclass_bad
                                      | appForceUpdateNone =>
                                          rename_i vs2 s2s f env_app e_app vsPrime
                                            happ_app hclock_app hclass_bad hlist_app
                                            hthunk_app heval_app hupdate_app
                                          exfalso
                                          exact ((opClass11 .opapp).2.2
                                            BigStepOpClass.opapp).2 hclass_bad
                                      | appForceUpdateSome =>
                                          rename_i vs2 s2s f env_app e_app s3
                                            vsPrime refs happ_app hclock_app heval_app
                                            hclass_bad hlist_app hthunk_app hupdate_app
                                          exfalso
                                          exact ((opClass11 .opapp).2.2
                                            BigStepOpClass.opapp).2 hclass_bad
                                      | appBad =>
                                          rename_i vs2 hclass_bad hlist_app happ_app
                                          exfalso
                                          exact hclass_bad.1 BigStepOpClass.opapp
                                      | appErr =>
                                          rename_i err hlist_app
                                          cases hlist_app

                          | _ => simp [smallApplication, hg] at hstep
                  | evalOp =>
                      have hop := op_eq_eval_of_getOpClass hg
                      subst hop
                      simp [smallApplication, hg, doApp, doAppNumericCore,
                        doAppBasic] at hstep
                  | simple =>
                      simp only [smallApplication, hg] at hstep
                      cases hdo : doApp (refs, ffi) op (v :: vs) with
                      | none => simp [hdo] at hstep
                      | some p =>
                          rcases p with ⟨⟨refs', ffi'⟩, res⟩
                          simp only [hdo] at hstep
                          cases res with
                          | val v' =>
                              simp only [smallReturn] at hstep
                              cases hstep
                              cases hEval
                              rename_i clk hctxts
                              let st0 : State σ :=
                                { s with refs := refs, ffi := ffi, clock := clk }
                              have hclass : BigStepOpClass op .simple :=
                                ((getOpClassOpClass op).2.1).mp hg
                              have hdo' : doApp (st0.refs, st0.ffi) op
                                  ([] ++ [v] ++ vs) =
                                  some ((refs', ffi'), .val v') := by
                                simpa [st0] using hdo
                              have hctxt : EvaluateCtxt ck env' st0
                                  (.capp op vs () []) v
                                  ({ st0 with refs := refs', ffi := ffi' }, .val v') :=
                                EvaluateCtxt.appSimple ck env' op [] v vs []
                                  st0 st0 refs' ffi' (.val v') hclass
                                  (BigStepEvaluateList.nil ck env' st0) hdo'
                              refine EvaluateState.val ck env _ clk v _ bv ?_
                              exact EvaluateCtxts.cons ck env' st0
                                { st0 with refs := refs', ffi := ffi' }
                                (.capp op vs () []) v c' (.val v') bv hctxt hctxts
                          | err err =>
                              cases err with
                              | raise v' =>
                                  cases hstep
                                  cases hEval
                                  rename_i clk hctxts
                                  let st0 : State σ :=
                                    { s with refs := refs, ffi := ffi, clock := clk }
                                  have hclass : BigStepOpClass op .simple :=
                                    ((getOpClassOpClass op).2.1).mp hg
                                  have hdo' : doApp (st0.refs, st0.ffi) op
                                      ([] ++ [v] ++ vs) =
                                      some ((refs', ffi'), .err (.raise v')) := by
                                    simpa [st0] using hdo
                                  have hctxt : EvaluateCtxt ck env' st0
                                      (.capp op vs () []) v
                                      ({ st0 with refs := refs', ffi := ffi' },
                                        .err (.raise v')) :=
                                    EvaluateCtxt.appSimple ck env' op [] v vs []
                                      st0 st0 refs' ffi' (.err (.raise v')) hclass
                                      (BigStepEvaluateList.nil ck env' st0) hdo'
                                  refine EvaluateState.val ck env _ clk v _ bv ?_
                                  exact EvaluateCtxts.cons ck env' st0
                                    { st0 with refs := refs', ffi := ffi' }
                                    (.capp op vs () []) v c' (.err (.raise v')) bv
                                    hctxt hctxts
                              | abort a => simp at hstep
              | cons e es' =>
                  simp only [smallContinue, smallPush] at hstep
                  cases hstep
                  cases hEval
                  rename_i st clk res heval hctxts
                  let st0 : State σ :=
                    { s with refs := refs, ffi := ffi, clock := clk }
                  cases res with
                  | val v2 =>
                      cases hctxts
                      rename_i s2 res2 hctxt hrest
                      have hctxt' : EvaluateCtxt ck env' st0
                          (.capp op vs () (e :: es')) v (s2, res2) :=
                        evaluateCtxtCappCons (es := es') (st0 := st0) (st := st)
                          (by simpa [st0] using heval) (by simpa using hctxt)
                      refine EvaluateState.val ck env _ clk v _ bv ?_
                      exact EvaluateCtxts.cons ck env' st0 s2
                        (.capp op vs () (e :: es')) v cs res2 bv hctxt' hrest
                  | err err =>
                      cases hctxts
                      rename_i hnot hrest
                      have hlistAll : BigStepEvaluateList ck env' st0
                          (e :: es') (st, .err err) :=
                        BigStepEvaluateList.consErr ck env' e es' err st0 st
                          (by simpa [st0] using heval)
                      have hctxt' : EvaluateCtxt ck env' st0
                          (.capp op vs () (e :: es')) v (st, .err err) :=
                        EvaluateCtxt.appErr ck env' op (e :: es') v vs st0 st
                          err hlistAll
                      refine EvaluateState.val ck env _ clk v _ bv ?_
                      exact EvaluateCtxts.cons ck env' st0 st
                        (.capp op vs () (e :: es')) v cs (.err err) bv
                        hctxt' hrest
          | cforce n =>
              simp only [smallContinue] at hstep
              cases hd : destThunk [v] refs with
              | badRef => simp [hd] at hstep
              | notThunk =>
                  cases hs : storeAssign n (.thunk .evaluated v) refs with
                  | none => simp [hd, hs] at hstep
                  | some refs' =>
                      simp only [hd, hs, smallReturn] at hstep
                      cases hstep
                      cases hEval
                      rename_i clk hctxts
                      refine EvaluateState.val ck env _ clk v _ bv ?_
                      exact EvaluateCtxts.cons ck _ _ _ (.cforce n) v _
                        (.val v) bv
                        (EvaluateCtxt.forceOk ck _ _ n v refs' hd hs)
                        hctxts
              | isThunk mode value => simp [hd] at hstep
          | clog lop _ e2 =>
              simp only [smallContinue] at hstep
              cases hl : doLog lop v e2 with
              | none => simp [hl] at hstep
              | some r =>
                  cases r with
                  | exp e' =>
                      simp only [hl] at hstep
                      cases hstep
                      cases hEval
                      rename_i st clk res heval hctxts
                      have hctxt : EvaluateCtxt ck _ _
                          (.clog lop () e2) v (st, res) :=
                        EvaluateCtxt.logExp ck _ lop e2 e' _ v (st, res)
                          (by simpa using hl) (by simpa using heval)
                      refine EvaluateState.val ck env _ clk v _ bv ?_
                      exact EvaluateCtxts.cons ck _ _ _ (.clog lop () e2) v
                        _ res bv hctxt hctxts
                  | val v' =>
                      simp only [hl, smallReturn] at hstep
                      cases hstep
                      cases hEval
                      rename_i clk hctxts
                      let st0 : State σ :=
                        { s with refs := refs, ffi := ffi, clock := clk }
                      have hctxt : EvaluateCtxt ck env' st0
                          (.clog lop () e2) v (st0, .val v') :=
                        EvaluateCtxt.logVal ck env' lop e2 st0 v v'
                          (by simpa using hl)
                      refine EvaluateState.val ck env _ clk v _ bv ?_
                      exact EvaluateCtxts.cons ck _ st0 st0 (.clog lop () e2) v
                        _ (.val v') bv hctxt hctxts
          | cif _ e1 e2 =>
              simp only [smallContinue] at hstep
              cases hi : doIf v e1 e2 with
              | none => simp [hi] at hstep
              | some e' =>
                  simp only [hi] at hstep
                  cases hstep
                  cases hEval
                  rename_i st clk res heval hctxts
                  have hctxt : EvaluateCtxt ck _ _
                      (.cif () e1 e2) v (st, res) :=
                    EvaluateCtxt.ifExp ck _ e1 e2 e' _ v (st, res)
                      (by simpa using hi) (by simpa using heval)
                  refine EvaluateState.val ck env _ clk v _ bv ?_
                  exact EvaluateCtxts.cons ck _ _ _ (.cif () e1 e2) v _
                    res bv hctxt hctxts
          | cmatCheck _ pes errV =>
              simp only [smallContinue] at hstep
              by_cases hcan :
                  canPmatchAll env_c.c refs (pes.map Prod.fst) v = true
              · simp only [hcan, ↓reduceIte] at hstep
                cases hstep
                cases hEval
                rename_i clk hctxts
                cases hctxts
                rename_i s2 res2 hctxt hrest
                cases hctxt with
                | mat =>
                    rename_i hmatch
                    have hctxt' : EvaluateCtxt ck _ _
                        (.cmatCheck () pes errV) v (s2, res2) :=
                      EvaluateCtxt.matCheck ck _ pes errV _ v (s2, res2)
                        (by simpa using hmatch) (by simpa using hcan)
                    refine EvaluateState.val ck env _ clk v _ bv ?_
                    exact EvaluateCtxts.cons ck _ _ _ (.cmatCheck () pes errV)
                      v _ res2 bv hctxt' hrest
              · simp [hcan] at hstep
          | cmat _ pes errV =>
              simp only [smallContinue] at hstep
              cases pes with
              | nil =>
                  cases hstep
                  cases hEval
                  rename_i clk hctxts
                  let st0 : State σ :=
                    { s with refs := refs, ffi := ffi, clock := clk }
                  have hctxt : EvaluateCtxt ck env' st0
                      (.cmat () [] errV) v (st0, .err (.raise errV)) :=
                    EvaluateCtxt.mat ck env' [] errV st0 v
                      (st0, .err (.raise errV))
                      (BigStepEvaluateMatch.nil ck env' v errV st0)
                  refine EvaluateState.val ck env _ clk v _ bv ?_
                  exact EvaluateCtxts.cons ck env' st0 st0
                    (.cmat () [] errV) v _ (.err (.raise errV)) bv
                    hctxt hctxts
              | cons pe pes' =>
                  rcases pe with ⟨p, e⟩
                  by_cases hnodup : (patBindings p).Nodup
                  · simp only [hnodup, ↓reduceIte] at hstep
                    cases hp : pmatch env_c.c refs p v [] with
                    | typeError => simp [hp] at hstep
                    | noMatch =>
                        simp only [hp] at hstep
                        cases hstep
                        cases hEval
                        rename_i clk hctxts
                        cases hctxts
                        rename_i s2 res2 hctxt hrest
                        cases hctxt with
                        | mat =>
                            rename_i hmatch
                            let st0 : State σ :=
                              { s with refs := refs, ffi := ffi, clock := clk }
                            have hmatchFull : BigStepEvaluateMatch ck _ st0
                                v ((p, e) :: pes') errV (s2, res2) :=
                              BigStepEvaluateMatch.consNoMatch ck _ v p e
                                pes' (s2, res2) st0 errV hnodup
                                (by simpa using hp) (by simpa using hmatch)
                            have hctxt' : EvaluateCtxt ck _ st0
                                (.cmat () ((p, e) :: pes') errV) v
                                (s2, res2) :=
                              EvaluateCtxt.mat ck _ _ errV st0 v
                                (s2, res2) hmatchFull
                            refine EvaluateState.val ck env _ clk v _ bv ?_
                            exact EvaluateCtxts.cons ck _ st0 s2
                              (.cmat () ((p, e) :: pes') errV) v _ res2 bv
                              hctxt' hrest
                    | «match» env' =>
                        simp only [hp] at hstep
                        cases hstep
                        cases hEval
                        rename_i st clk res heval hctxts
                        let st0 : State σ :=
                          { s with refs := refs, ffi := ffi, clock := clk }
                        have hmatchFull : BigStepEvaluateMatch ck _ st0 v
                            ((p, e) :: pes') errV (st, res) :=
                          BigStepEvaluateMatch.consMatch ck _ env' v p
                            pes' e (st, res) errV st0 hnodup
                            (by simpa using hp) (by simpa using heval)
                        have hctxt' : EvaluateCtxt ck _ st0
                            (.cmat () ((p, e) :: pes') errV) v
                            (st, res) :=
                          EvaluateCtxt.mat ck _ _ errV st0 v
                            (st, res) hmatchFull
                        refine EvaluateState.val ck env _ clk v _ bv ?_
                        exact EvaluateCtxts.cons ck _ st0 st
                          (.cmat () ((p, e) :: pes') errV) v _ res bv
                          hctxt' hctxts
                  · simp_all
          | clet n _ e2 =>
              simp only [smallContinue] at hstep
              cases hstep
              cases hEval
              rename_i st clk res heval hctxts
              have hctxt : EvaluateCtxt ck _ _
                  (.clet n () e2) v (st, res) :=
                EvaluateCtxt.letExp ck _ n e2 _ v (st, res)
                  (by simpa using heval)
              refine EvaluateState.val ck env _ clk v _ bv ?_
              exact EvaluateCtxts.cons ck _ _ _ (.clet n () e2) v _
                res bv hctxt hctxts
          | ccon cn vs _ es =>
              simp only [smallContinue] at hstep
              cases es with
              | nil =>
                  by_cases hcheck : doConCheck env_c.c cn (vs.length + 1) = true
                  · simp only [hcheck] at hstep
                    cases hb : buildConv env_c.c cn (v :: vs) with
                    | none => simp [hb] at hstep
                    | some v' =>
                        simp only [hb, smallReturn] at hstep
                        cases hstep
                        cases hEval
                        rename_i clk hctxts
                        let st0 : State σ :=
                          { s with refs := refs, ffi := ffi, clock := clk }
                        have hcheck' : doConCheck env'.c cn
                            (vs.length + ([] : List AstHOL.Exp).length + 1) = true := by
                          simpa using hcheck
                        have hbuild' : buildConv env'.c cn
                            (([] : List Value).reverse ++ [v] ++ vs) = some v' := by
                          simpa using hb
                        have hctxt : EvaluateCtxt ck env' st0
                            (.ccon cn vs () []) v (st0, .val v') :=
                          EvaluateCtxt.conOk ck env' cn [] st0 st0 v v' vs []
                            hcheck' hbuild' (BigStepEvaluateList.nil ck env' st0)
                        refine EvaluateState.val ck env _ clk v _ bv ?_
                        exact EvaluateCtxts.cons ck env' st0 st0
                          (.ccon cn vs () []) v _ (.val v') bv hctxt hctxts
                  · simp [hcheck] at hstep
              | cons e es' =>
                  by_cases hcheck : doConCheck env_c.c cn
                      (vs.length + 1 + 1 + es'.length) = true
                  · simp only [hcheck, ↓reduceIte, smallPush] at hstep
                    cases hstep
                    cases hEval
                    rename_i st clk res heval hctxts
                    let st0 : State σ :=
                      { s with refs := refs, ffi := ffi, clock := clk }
                    have hcheckAll : doConCheck env'.c cn
                        (vs.length + (e :: es').length + 1) = true := by
                      have hlen : vs.length + (e :: es').length + 1 =
                          vs.length + 1 + 1 + es'.length := by
                        simp only [List.length_cons]
                        omega
                      rw [hlen]
                      exact hcheck
                    cases res with
                    | val v2 =>
                        cases hctxts
                        rename_i s2 res2 hctxt hrest
                        cases hctxt with
                        | conOk =>
                            rename_i v' vs' hcheck2 hbuild hlist
                            have hbuildAll : buildConv env'.c cn
                                ((v2 :: vs').reverse ++ [v] ++ vs) = some v' := by
                              simpa [List.reverse_cons, List.append_assoc] using hbuild
                            have hlistAll : BigStepEvaluateList ck env' st0
                                (e :: es') (s2, .val (v2 :: vs')) :=
                              BigStepEvaluateList.consVal ck env' e es' v2 vs'
                                st0 st s2 (by simpa [st0] using heval) hlist
                            have hctxtAll : EvaluateCtxt ck env' st0
                                (.ccon cn vs () (e :: es')) v (s2, .val v') :=
                              EvaluateCtxt.conOk ck env' cn (e :: es') st0 s2
                                v v' vs (v2 :: vs') hcheckAll hbuildAll hlistAll
                            refine EvaluateState.val ck env _ clk v _ bv ?_
                            exact EvaluateCtxts.cons ck env' st0 s2
                              (.ccon cn vs () (e :: es')) v _ (.val v') bv
                              hctxtAll hrest
                        | conBad =>
                            rename_i hcheck2
                            exfalso
                            apply hcheck2
                            have hlen : vs.length + 1 + 1 + es'.length =
                                (v :: vs).length + es'.length + 1 := by
                              simp only [List.length_cons]
                              omega
                            rw [← hlen]
                            exact hcheck
                        | conErr =>
                            rename_i err' hcheck2 hlist
                            have hlistAll : BigStepEvaluateList ck env' st0
                                (e :: es') (s2, .err err') :=
                              BigStepEvaluateList.consTailErr ck env' e es' v2
                                err' st0 st s2 (by simpa [st0] using heval) hlist
                            have hctxtAll : EvaluateCtxt ck env' st0
                                (.ccon cn vs () (e :: es')) v (s2, .err err') :=
                              EvaluateCtxt.conErr ck env' cn (e :: es')
                                st0 s2 v vs err' hcheckAll hlistAll
                            refine EvaluateState.val ck env _ clk v _ bv ?_
                            exact EvaluateCtxts.cons ck env' st0 s2
                              (.ccon cn vs () (e :: es')) v _ (.err err') bv
                              hctxtAll hrest
                    | err err =>
                        cases hctxts
                        rename_i hnot hrest
                        have hlistAll : BigStepEvaluateList ck env' st0
                            (e :: es') (st, .err err) :=
                          BigStepEvaluateList.consErr ck env' e es' err
                            st0 st (by simpa [st0] using heval)
                        have hctxtAll : EvaluateCtxt ck env' st0
                            (.ccon cn vs () (e :: es')) v (st, .err err) :=
                          EvaluateCtxt.conErr ck env' cn (e :: es')
                            st0 st v vs err hcheckAll hlistAll
                        refine EvaluateState.val ck env _ clk v _ bv ?_
                        exact EvaluateCtxts.cons ck env' st0 st
                          (.ccon cn vs () (e :: es')) v _ (.err err) bv
                          hctxtAll hrest
                  · simp [hcheck] at hstep
          | ctannot _ t =>
              simp only [smallContinue, smallReturn] at hstep
              cases hstep
              cases hEval
              rename_i clk hctxts
              refine EvaluateState.val ck env _ clk v _ bv ?_
              exact EvaluateCtxts.cons ck _ _ _ (.ctannot () t) v _
                (.val v) bv (EvaluateCtxt.ctannot ck _ _ t v) hctxts
          | clannot _ l =>
              simp only [smallContinue, smallReturn] at hstep
              cases hstep
              cases hEval
              rename_i clk hctxts
              refine EvaluateState.val ck env _ clk v _ bv ?_
              exact EvaluateCtxts.cons ck _ _ _ (.clannot () l) v _
                (.val v) bv (EvaluateCtxt.clannot ck _ _ l v) hctxts
  | exn v =>
      cases c with
      | nil => simp [smallEStep] at hstep
      | cons c cs =>
          rcases c with ⟨cf, env_c⟩
          cases cf with
          | chandle _ pes =>
              simp only [smallEStep] at hstep
              cases hstep
              cases hEval
              rename_i clk hctxts
              cases hctxts
              rename_i s2 res2 hctxt hrest
              cases hctxt with
              | matCheck =>
                  rename_i hcan hmatch
                  refine EvaluateState.exn ck env _ clk v _ bv ?_
                  exact EvaluateCtxts.handleMatch ck env_c pes _ _ v _ cs bv
                    hmatch hcan hrest
              | matCheckFail =>
                  rename_i hcan
                  refine EvaluateState.exn ck env _ clk v _ bv ?_
                  exact EvaluateCtxts.handleNoMatch ck env_c pes _ v cs bv
                    hcan hrest
          | _ =>
              simp only [smallEStep] at hstep
              cases hstep
              cases hEval
              rename_i clk hctxts
              refine EvaluateState.exn ck env _ clk v _ bv ?_
              apply EvaluateCtxts.err
              · exact hctxts
              · exact Or.inl (by
                  intro pes h
                  cases h)

/-- HOL `evaluate_ctxts_type_error` (`bigSmallEquivScript.sml:1017-1026`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_ctxts_type_error" 1017]
theorem evaluateCtxtsTypeError {σ : Type} :
    ∀ (a : Abort) (s : State σ) (c : List SmallCtxt) (ck : Bool),
      EvaluateCtxts ck s c (.err (.abort a)) (s, .err (.abort a)) := by
  intro a s c ck
  induction c with
  | nil => exact EvaluateCtxts.nil ck s (.err (.abort a))
  | cons frame cs ih =>
      rcases frame with ⟨cf, env⟩
      exact EvaluateCtxts.err ck env s cf cs (.abort a)
        (s, .err (.abort a)) ih (Or.inr (by
          intro v h
          cases h))

/-- HOL `evaluate_ctxts_type_error_matchable`
    (`bigSmallEquivScript.sml:1028-1033`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_ctxts_type_error_matchable" 1028]
theorem evaluateCtxtsTypeErrorMatchable {σ : Type} :
    ∀ (a : Abort) (s1 s2 : State σ) (c : List SmallCtxt) (ck : Bool),
      s1 = s2 →
        EvaluateCtxts ck s1 c (.err (.abort a)) (s2, .err (.abort a)) := by
  intro a s1 s2 c ck h
  rw [← h]
  exact evaluateCtxtsTypeError a s1 c ck

/-- HOL `evaluate_list_NIL` (`bigSmallEquivScript.sml:1035-1039`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_list_NIL" 1035]
theorem evaluateListNil {σ : Type} (ck : Bool) (env : SemEnv Value)
    (s1 : State σ) (r : State σ × Result (List Value) Value) :
    BigStepEvaluateList ck env s1 [] r ↔ r = (s1, .val []) := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    rw [h]
    exact BigStepEvaluateList.nil ck env s1

/-- HOL `evaluate_change_state` (`bigSmallEquivScript.sml:1173-1176`,
    `[local]`, `= Q.prove(…) |> GEN_ALL`). Its `GEN_ALL` explicitly
    quantifies `f e' e d c' c b a` in that order. HOL states this without a
    separate Proof/QED, so no proof-length ratio applies. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_change_state" 1173]
theorem evaluateChangeState {σ : Type} :
    ∀ (f : Result Value Value) (e' : State σ) (e : State σ) (d : AstHOL.Exp)
      (c' : State σ) (c : State σ) (b : SemEnv Value) (a : Bool),
      BigStepEvaluate a b c d (e, f) ∧ c = c' ∧ e = e' →
        BigStepEvaluate a b c' d (e', f) := by
  intro f e' e d c' c b a h
  rcases h with ⟨heval, hc, he⟩
  cases hc
  cases he
  exact heval

private theorem evaluateCtxtsValAbort {σ : Type}
    (s : State σ) (v : Value) (c : List SmallCtxt) (ck : Bool) (a : Abort)
    (h : smallContinue (s.refs, s.ffi) v c = .eabort a) :
    EvaluateCtxts ck s c (.val v) (s, .err (.abort a)) := by
  cases c with
  | nil => simp [smallContinue] at h
  | cons frame cs =>
      rcases frame with ⟨cf, env_c⟩
      cases cf with
      | craise _ => simp [smallContinue] at h
      | chandle _ pes => simp [smallContinue, smallReturn] at h
      | capp op vs _ es =>
          cases es with
          | cons e es' => simp [smallContinue, smallPush] at h
          | nil =>
              simp only [smallContinue] at h
              cases hg : getOpClass op with
              | funApp =>
                  simp only [smallApplication, hg] at h
                  cases hdo : doOpApp (v :: vs) with
                  | some p => simp [hdo] at h
                  | none =>
                      simp only [hdo] at h
                      have hEq : (.eabort a : EStepResult σ) =
                          .eabort .typeError := by
                        simpa using h.symm
                      have ha : a = .typeError := by injection hEq
                      rw [ha]
                      have hclass : BigStepOpClass op .funApp :=
                        ((getOpClassOpClass op).1).mp hg
                      refine EvaluateCtxts.cons ck env_c s s
                        (.capp op vs () []) v cs
                        (.err (.abort .typeError))
                        (s, .err (.abort .typeError)) ?_
                        (evaluateCtxtsTypeErrorMatchable .typeError s s cs ck rfl)
                      refine EvaluateCtxt.appFunAppNone ck env_c op [] v vs []
                        s s (BigStepEvaluateList.nil ck env_c s) ?_ hclass
                      simpa using hdo
              | force =>
                  cases vs with
                  | cons x xs =>
                      simp [smallApplication, hg] at h
                      have hEq : (.eabort a : EStepResult σ) =
                          .eabort .typeError := by
                        simpa using h.symm
                      have ha : a = .typeError := by injection hEq
                      rw [ha]
                      have hclass : BigStepOpClass op .force :=
                        ((getOpClassOpClass op).2.2).mp hg
                      refine EvaluateCtxts.cons ck env_c s s
                        (.capp op (x :: xs) () []) v cs
                        (.err (.abort .typeError))
                        (s, .err (.abort .typeError)) ?_
                        (evaluateCtxtsTypeErrorMatchable .typeError s s cs ck rfl)
                      refine EvaluateCtxt.appForceBad ck env_c op []
                        v (x :: xs) [] s s (Value.conv none []) hclass
                        (BigStepEvaluateList.nil ck env_c s) ?_
                      right
                      left
                      simp [destThunk]
                  | nil =>
                      cases v with
                      | loc b n =>
                          simp only [smallApplication, hg] at h
                          cases hd : destThunk [Value.loc b n] s.refs with
                          | badRef =>
                              simp only [hd] at h
                              have hEq : (.eabort a : EStepResult σ) =
                                  .eabort .typeError := by
                                simpa using h.symm
                              have ha : a = .typeError := by injection hEq
                              rw [ha]
                              have hclass : BigStepOpClass op .force :=
                                ((getOpClassOpClass op).2.2).mp hg
                              refine EvaluateCtxts.cons ck env_c s s
                                (.capp op [] () []) (Value.loc b n) cs
                                (.err (.abort .typeError))
                                (s, .err (.abort .typeError)) ?_
                                (evaluateCtxtsTypeErrorMatchable .typeError
                                  s s cs ck rfl)
                              refine EvaluateCtxt.appForceBad ck env_c op []
                                (Value.loc b n) [] [] s s (Value.conv none [])
                                hclass (BigStepEvaluateList.nil ck env_c s) ?_
                              left
                              simpa using hd
                          | notThunk =>
                              simp only [hd] at h
                              have hEq : (.eabort a : EStepResult σ) =
                                  .eabort .typeError := by
                                simpa using h.symm
                              have ha : a = .typeError := by injection hEq
                              rw [ha]
                              have hclass : BigStepOpClass op .force :=
                                ((getOpClassOpClass op).2.2).mp hg
                              refine EvaluateCtxts.cons ck env_c s s
                                (.capp op [] () []) (Value.loc b n) cs
                                (.err (.abort .typeError))
                                (s, .err (.abort .typeError)) ?_
                                (evaluateCtxtsTypeErrorMatchable .typeError
                                  s s cs ck rfl)
                              refine EvaluateCtxt.appForceBad ck env_c op []
                                (Value.loc b n) [] [] s s (Value.conv none [])
                                hclass (BigStepEvaluateList.nil ck env_c s) ?_
                              right
                              left
                              simpa using hd
                          | isThunk mode value =>
                              cases mode with
                              | evaluated => simp [hd] at h
                              | notEvaluated => simp [hd] at h
                      | _ =>
                          simp only [smallApplication, hg] at h
                          have hEq : (.eabort a : EStepResult σ) =
                              .eabort .typeError := by
                            simpa using h.symm
                          have ha : a = .typeError := by injection hEq
                          rw [ha]
                          have hclass : BigStepOpClass op .force :=
                            ((getOpClassOpClass op).2.2).mp hg
                          refine EvaluateCtxts.cons ck env_c s s
                            (.capp op [] () []) _ cs
                            (.err (.abort .typeError))
                            (s, .err (.abort .typeError)) ?_
                            (evaluateCtxtsTypeErrorMatchable .typeError
                              s s cs ck rfl)
                          refine EvaluateCtxt.appForceBad ck env_c op [] _
                            [] [] s s (Value.conv none []) hclass
                            (BigStepEvaluateList.nil ck env_c s) ?_
                          right
                          left
                          simp [destThunk]
              | evalOp =>
                  have hop := op_eq_eval_of_getOpClass hg
                  subst hop
                  simp [smallApplication, hg, doApp, doAppNumericCore,
                    doAppBasic] at h
                  have hEq : (.eabort a : EStepResult σ) =
                      .eabort .typeError := by
                    simpa using h.symm
                  have ha : a = .typeError := by injection hEq
                  rw [ha]
                  have hnotFun : ¬ BigStepOpClass .eval .funApp := by
                    intro hc
                    cases hc
                  have hnotForce : ¬ BigStepOpClass .eval .force := by
                    intro hc
                    cases hc
                  have hctxt : EvaluateCtxt ck env_c s
                      (.capp .eval vs () []) v
                      (s, .err (.abort .typeError)) :=
                    EvaluateCtxt.appBad ck env_c .eval [] v vs [] s s
                      ⟨hnotFun, hnotForce⟩
                      (BigStepEvaluateList.nil ck env_c s) (by
                        simp [doApp, doAppNumericCore, doAppBasic])
                  exact EvaluateCtxts.cons ck env_c s s
                    (.capp .eval vs () []) v cs (.err (.abort .typeError))
                    (s, .err (.abort .typeError)) hctxt
                    (evaluateCtxtsTypeErrorMatchable .typeError s s cs ck rfl)
              | simple =>
                  simp only [smallApplication, hg] at h
                  cases hdo : doApp (s.refs, s.ffi) op (v :: vs) with
                  | none =>
                      simp only [hdo] at h
                      have hEq : (.eabort a : EStepResult σ) =
                          .eabort .typeError := by
                        simpa using h.symm
                      have ha : a = .typeError := by injection hEq
                      rw [ha]
                      have hclass : BigStepOpClass op .simple :=
                        ((getOpClassOpClass op).2.1).mp hg
                      have hnot := (opClass11 op).1 hclass
                      refine EvaluateCtxts.cons ck env_c s s
                        (.capp op vs () []) v cs
                        (.err (.abort .typeError))
                        (s, .err (.abort .typeError)) ?_
                        (evaluateCtxtsTypeErrorMatchable .typeError s s cs ck rfl)
                      refine EvaluateCtxt.appBad ck env_c op [] v vs [] s s
                        ⟨hnot.2, hnot.1⟩
                        (BigStepEvaluateList.nil ck env_c s) ?_
                      simpa using hdo
                  | some p =>
                      rcases p with ⟨⟨refs', ffi'⟩, res⟩
                      cases res with
                      | val v' => simp [hdo, smallReturn] at h
                      | err err =>
                          cases err with
                          | raise v' => simp [hdo] at h
                          | abort a' =>
                              simp only [hdo] at h
                              have hEq : (.eabort a : EStepResult σ) =
                                  .eabort a' := by
                                simpa using h.symm
                              have ha : a = a' := by injection hEq
                              rw [ha]
                              have hclass : BigStepOpClass op .simple :=
                                ((getOpClassOpClass op).2.1).mp hg
                              have hdo' : doApp (s.refs, s.ffi) op
                                  ([] ++ [v] ++ vs) =
                                  some ((refs', ffi'), .err (.abort a')) := by
                                simpa using hdo
                              have hstate := doApp_type_error
                                (s.refs, s.ffi) op ([] ++ [v] ++ vs)
                                (refs', ffi') a' hdo'
                              have hrefs : refs' = s.refs := by
                                have := congrArg Prod.fst hstate
                                simpa using this
                              have hffi : ffi' = s.ffi := by
                                have := congrArg Prod.snd hstate
                                simpa using this
                              have hstateEq :
                                  ({ s with refs := refs', ffi := ffi' } :
                                    State σ) = s := by
                                rw [hrefs, hffi]
                              have hctxt0 : EvaluateCtxt ck env_c s
                                  (.capp op vs () []) v
                                  ({ s with refs := refs', ffi := ffi' },
                                    .err (.abort a')) :=
                                EvaluateCtxt.appSimple ck env_c op [] v vs []
                                  s s refs' ffi' (.err (.abort a')) hclass
                                  (BigStepEvaluateList.nil ck env_c s) hdo'
                              have hctxt : EvaluateCtxt ck env_c s
                                  (.capp op vs () []) v
                                  (s, .err (.abort a')) := by
                                simpa [hstateEq] using hctxt0
                              exact EvaluateCtxts.cons ck env_c s s
                                (.capp op vs () []) v cs (.err (.abort a'))
                                (s, .err (.abort a')) hctxt
                                (evaluateCtxtsTypeErrorMatchable a'
                                  s s cs ck rfl)
      | cforce n =>
          simp only [smallContinue] at h
          cases hd : destThunk [v] s.refs with
          | badRef =>
              simp only [hd] at h
              have hEq : (.eabort a : EStepResult σ) =
                  .eabort .typeError := by
                simpa using h.symm
              have ha : a = .typeError := by injection hEq
              rw [ha]
              have hctxt : EvaluateCtxt ck env_c s (.cforce n) v
                  (s, .err (.abort .typeError)) :=
                EvaluateCtxt.forceBad ck env_c s n v .evaluated
                  (Value.conv none []) (Or.inl hd)
              exact EvaluateCtxts.cons ck env_c s s (.cforce n) v cs
                (.err (.abort .typeError)) (s, .err (.abort .typeError))
                hctxt (evaluateCtxtsTypeErrorMatchable .typeError s s cs ck rfl)
          | notThunk =>
              cases hs : storeAssign n (.thunk .evaluated v) s.refs with
              | some refs' => simp [hd, hs, smallReturn] at h
              | none =>
                  simp only [hd, hs] at h
                  have hEq : (.eabort a : EStepResult σ) =
                      .eabort .typeError := by
                    simpa using h.symm
                  have ha : a = .typeError := by injection hEq
                  rw [ha]
                  have hctxt : EvaluateCtxt ck env_c s (.cforce n) v
                      (s, .err (.abort .typeError)) :=
                    EvaluateCtxt.forceBad ck env_c s n v .evaluated
                      (Value.conv none []) (Or.inr (Or.inr ⟨hd, hs⟩))
                  exact EvaluateCtxts.cons ck env_c s s (.cforce n) v cs
                    (.err (.abort .typeError)) (s, .err (.abort .typeError))
                    hctxt
                    (evaluateCtxtsTypeErrorMatchable .typeError s s cs ck rfl)
          | isThunk mode value =>
              simp only [hd] at h
              have hEq : (.eabort a : EStepResult σ) =
                  .eabort .typeError := by
                simpa using h.symm
              have ha : a = .typeError := by injection hEq
              rw [ha]
              have hctxt : EvaluateCtxt ck env_c s (.cforce n) v
                  (s, .err (.abort .typeError)) :=
                EvaluateCtxt.forceBad ck env_c s n v mode value
                  (Or.inr (Or.inl hd))
              exact EvaluateCtxts.cons ck env_c s s (.cforce n) v cs
                (.err (.abort .typeError)) (s, .err (.abort .typeError))
                hctxt (evaluateCtxtsTypeErrorMatchable .typeError s s cs ck rfl)
      | clog lop _ e2 =>
          simp only [smallContinue] at h
          cases hl : doLog lop v e2 with
          | some r =>
              cases r with
              | exp e' => simp [hl] at h
              | val v' => simp [hl, smallReturn] at h
          | none =>
              simp only [hl] at h
              have hEq : (.eabort a : EStepResult σ) =
                  .eabort .typeError := by
                simpa using h.symm
              have ha : a = .typeError := by injection hEq
              rw [ha]
              have hctxt : EvaluateCtxt ck env_c s (.clog lop () e2) v
                  (s, .err (.abort .typeError)) :=
                EvaluateCtxt.logNone ck env_c lop e2 s v hl
              exact EvaluateCtxts.cons ck env_c s s (.clog lop () e2) v cs
                (.err (.abort .typeError)) (s, .err (.abort .typeError))
                hctxt (evaluateCtxtsTypeErrorMatchable .typeError s s cs ck rfl)
      | cif _ e1 e2 =>
          simp only [smallContinue] at h
          cases hi : doIf v e1 e2 with
          | some e' => simp [hi] at h
          | none =>
              simp only [hi] at h
              have hEq : (.eabort a : EStepResult σ) =
                  .eabort .typeError := by
                simpa using h.symm
              have ha : a = .typeError := by injection hEq
              rw [ha]
              have hctxt : EvaluateCtxt ck env_c s (.cif () e1 e2) v
                  (s, .err (.abort .typeError)) :=
                EvaluateCtxt.ifNone ck env_c e1 e2 s v hi
              exact EvaluateCtxts.cons ck env_c s s (.cif () e1 e2) v cs
                (.err (.abort .typeError)) (s, .err (.abort .typeError))
                hctxt (evaluateCtxtsTypeErrorMatchable .typeError s s cs ck rfl)
      | cmatCheck _ pes errV =>
          simp only [smallContinue] at h
          by_cases hcan :
              canPmatchAll env_c.c s.refs (pes.map Prod.fst) v = true
          · simp [hcan] at h
          · simp only [hcan] at h
            have hEq : (.eabort a : EStepResult σ) =
                .eabort .typeError := by
              simpa using h.symm
            have ha : a = .typeError := by injection hEq
            rw [ha]
            have hctxt : EvaluateCtxt ck env_c s
                (.cmatCheck () pes errV) v
                (s, .err (.abort .typeError)) :=
              EvaluateCtxt.matCheckFail ck env_c pes errV s v hcan
            exact EvaluateCtxts.cons ck env_c s s
              (.cmatCheck () pes errV) v cs
              (.err (.abort .typeError)) (s, .err (.abort .typeError))
              hctxt (evaluateCtxtsTypeErrorMatchable .typeError s s cs ck rfl)
      | cmat _ pes errV =>
          simp only [smallContinue] at h
          cases pes with
          | nil => simp at h
          | cons pe pes' =>
              rcases pe with ⟨p, e⟩
              by_cases hnodup : (patBindings p).Nodup
              · simp only [hnodup, ↓reduceIte] at h
                cases hp : pmatch env_c.c s.refs p v [] with
                | typeError =>
                    simp only [hp] at h
                    have hEq : (.eabort a : EStepResult σ) =
                        .eabort .typeError := by
                      simpa using h.symm
                    have ha : a = .typeError := by injection hEq
                    rw [ha]
                    have hmatch : BigStepEvaluateMatch ck env_c s v
                        ((p, e) :: pes') errV
                        (s, .err (.abort .typeError)) :=
                      BigStepEvaluateMatch.consTypeError ck env_c v p e pes'
                        s errV (by simpa using hp)
                    have hctxt : EvaluateCtxt ck env_c s
                        (.cmat () ((p, e) :: pes') errV) v
                        (s, .err (.abort .typeError)) :=
                      EvaluateCtxt.mat ck env_c ((p, e) :: pes') errV s v
                        (s, .err (.abort .typeError)) hmatch
                    exact EvaluateCtxts.cons ck env_c s s
                      (.cmat () ((p, e) :: pes') errV) v cs
                      (.err (.abort .typeError))
                      (s, .err (.abort .typeError)) hctxt
                      (evaluateCtxtsTypeErrorMatchable .typeError
                        s s cs ck rfl)
                | noMatch => simp [hp] at h
                | «match» env' => simp [hp] at h
              · simp [hnodup] at h
                have hEq : (.eabort a : EStepResult σ) =
                    .eabort .typeError := by
                  simpa using h.symm
                have ha : a = .typeError := by injection hEq
                rw [ha]
                have hmatch : BigStepEvaluateMatch ck env_c s v
                    ((p, e) :: pes') errV
                    (s, .err (.abort .typeError)) :=
                  BigStepEvaluateMatch.consBadBindings ck env_c v p e pes'
                    s errV hnodup
                have hctxt : EvaluateCtxt ck env_c s
                    (.cmat () ((p, e) :: pes') errV) v
                    (s, .err (.abort .typeError)) :=
                  EvaluateCtxt.mat ck env_c ((p, e) :: pes') errV s v
                    (s, .err (.abort .typeError)) hmatch
                exact EvaluateCtxts.cons ck env_c s s
                  (.cmat () ((p, e) :: pes') errV) v cs
                  (.err (.abort .typeError)) (s, .err (.abort .typeError))
                  hctxt (evaluateCtxtsTypeErrorMatchable .typeError
                    s s cs ck rfl)
      | clet n _ e2 => simp [smallContinue] at h
      | ccon cn vs _ es =>
          simp only [smallContinue] at h
          cases es with
          | nil =>
              by_cases hcheck : doConCheck env_c.c cn (vs.length + 1) = true
              · obtain ⟨v', hv'⟩ :=
                  Flapjack.SemanticPrimitivesProps.doConCheck_buildConv
                    env_c.c cn (v :: vs) (vs.length + 1) hcheck
                simp [hcheck, hv', smallReturn] at h
              · simp only [hcheck] at h
                have hEq : (.eabort a : EStepResult σ) =
                    .eabort .typeError := by
                  simpa using h.symm
                have ha : a = .typeError := by injection hEq
                rw [ha]
                have hcheck' : ¬ doConCheck env_c.c cn
                    (vs.length + ([] : List AstHOL.Exp).length + 1) = true := by
                  simpa using hcheck
                have hctxt : EvaluateCtxt ck env_c s
                    (.ccon cn vs () []) v
                    (s, .err (.abort .typeError)) :=
                  EvaluateCtxt.conBad ck env_c cn [] s v vs hcheck'
                exact EvaluateCtxts.cons ck env_c s s
                  (.ccon cn vs () []) v cs (.err (.abort .typeError))
                  (s, .err (.abort .typeError)) hctxt
                  (evaluateCtxtsTypeErrorMatchable .typeError s s cs ck rfl)
          | cons e es' =>
              by_cases hcheck : doConCheck env_c.c cn
                  (vs.length + 1 + 1 + es'.length) = true
              · simp [hcheck, smallPush] at h
              · simp only [hcheck] at h
                have hEq : (.eabort a : EStepResult σ) =
                    .eabort .typeError := by
                  simpa using h.symm
                have ha : a = .typeError := by injection hEq
                rw [ha]
                have hcheck' : ¬ doConCheck env_c.c cn
                    (vs.length + (e :: es').length + 1) = true := by
                  intro hc
                  apply hcheck
                  have hlen : vs.length + 1 + 1 + es'.length =
                      vs.length + (e :: es').length + 1 := by
                    simp only [List.length_cons]
                    omega
                  rwa [hlen]
                have hctxt : EvaluateCtxt ck env_c s
                    (.ccon cn vs () (e :: es')) v
                    (s, .err (.abort .typeError)) :=
                  EvaluateCtxt.conBad ck env_c cn (e :: es') s v vs hcheck'
                exact EvaluateCtxts.cons ck env_c s s
                  (.ccon cn vs () (e :: es')) v cs
                  (.err (.abort .typeError)) (s, .err (.abort .typeError))
                  hctxt (evaluateCtxtsTypeErrorMatchable .typeError
                    s s cs ck rfl)
      | ctannot _ t => simp [smallContinue, smallReturn] at h
      | clannot _ l => simp [smallContinue, smallReturn] at h

private theorem evaluateStateExpAbort {σ : Type} (ck : Bool)
    (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp) (a : Abort)
    (hbig : BigStepEvaluate ck env s e (s, .err (.abort a)))
    (c : List SmallCtxt) :
    EvaluateState ck (env, s, .exp e, c) (s, .err (.abort a)) := by
  have hst : { s with clock := s.clock } = s := by
    cases s
    rfl
  have hctxts := evaluateCtxtsTypeErrorMatchable a s s c ck rfl
  exact EvaluateState.exp ck env s s s.clock e c (.err (.abort a))
    (s, .err (.abort a)) (by simpa [hst] using hbig) hctxts

/-- HOL `one_step_backward_type_error` (`bigSmallEquivScript.sml:1041-1131`).
    Proof-length note: HOL's proof is 83 lines; this port is 675 lines with
    the private helpers counted (220 own lines and 455 helper lines, about
    8.1x), because each small-step abort case and continuation frame is
    expanded explicitly into its big-step constructor. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "one_step_backward_type_error" 1041]
theorem oneStepBackwardTypeError {σ : Type} :
    ∀ (env : SemEnv Value) (s : State σ) (e : ExpValExn)
      (c : List SmallCtxt) (a : Abort) (ck : Bool),
      smallEStep (env, toSmallSt s, e, c) = .eabort a →
        EvaluateState ck (env, s, e, c) (s, .err (.abort a)) := by
  intro env s e c a ck hstep
  cases e with
  | exp e0 =>
      cases e0 with
      | lit l => simp [smallEStep, smallReturn, toSmallSt] at hstep
      | raise e1 => simp [smallEStep, smallPush, toSmallSt] at hstep
      | handle e1 pes => simp [smallEStep, smallPush, toSmallSt] at hstep
      | var n =>
          simp only [smallEStep] at hstep
          cases hlook : nsLookup env.v n with
          | some v => simp [hlook, smallReturn] at hstep
          | none =>
              simp only [hlook] at hstep
              have hEq : (.eabort a : EStepResult σ) =
                  .eabort .typeError := by
                simpa using hstep.symm
              have ha : a = .typeError := by injection hEq
              rw [ha]
              have hbig : BigStepEvaluate ck env s (.var n)
                  (s, .err (.abort .typeError)) :=
                BigStepEvaluate.varNone ck env n s hlook
              exact evaluateStateExpAbort ck env s (.var n) .typeError hbig c
      | fn n body =>
          simp [smallEStep, smallReturn, toSmallSt] at hstep
      | app op es =>
          cases hrev : es.reverse with
          | cons e es' =>
              simp only [smallEStep, hrev, smallPush] at hstep
              simp at hstep
          | nil =>
              have hes : es = [] := by simpa using hrev
              subst hes
              simp only [smallEStep, List.reverse_nil] at hstep
              cases hg : getOpClass op with
              | funApp =>
                  simp only [smallApplication, hg, toSmallSt] at hstep
                  cases hdo : doOpApp ([] : List Value) with
                  | some p => simp [hdo] at hstep
                  | none =>
                      simp only [hdo] at hstep
                      have hEq : (.eabort a : EStepResult σ) =
                          .eabort .typeError := by
                        simpa using hstep.symm
                      have ha : a = .typeError := by injection hEq
                      rw [ha]
                      have hclass : BigStepOpClass op .funApp :=
                        ((getOpClassOpClass op).1).mp hg
                      have hbig : BigStepEvaluate ck env s (.app op [])
                          (s, .err (.abort .typeError)) := by
                        refine BigStepEvaluate.appFunAppNone op ck env
                          ([] : List AstHOL.Exp) ([] : List Value) s s
                          (BigStepEvaluateList.nil ck env s) ?_ hclass
                        simpa using hdo
                      exact evaluateStateExpAbort ck env s (.app op [])
                        .typeError hbig c
              | force =>
                  simp only [smallApplication, hg] at hstep
                  have hEq : (.eabort a : EStepResult σ) =
                      .eabort .typeError := by
                    simpa using hstep.symm
                  have ha : a = .typeError := by injection hEq
                  rw [ha]
                  have hclass : BigStepOpClass op .force :=
                    ((getOpClassOpClass op).2.2).mp hg
                  have hbig : BigStepEvaluate ck env s (.app op [])
                      (s, .err (.abort .typeError)) := by
                    refine BigStepEvaluate.appForceNotThunk ck env op [] []
                      s s (BigStepEvaluateList.nil ck env s) hclass ?_
                    simp [destThunk]
                  exact evaluateStateExpAbort ck env s (.app op [])
                    .typeError hbig c
              | evalOp =>
                  have hop := op_eq_eval_of_getOpClass hg
                  subst hop
                  simp [smallApplication, hg, doApp, doAppNumericCore,
                    doAppBasic] at hstep
                  have hEq : (.eabort a : EStepResult σ) =
                      .eabort .typeError := by
                    simpa using hstep.symm
                  have ha : a = .typeError := by injection hEq
                  rw [ha]
                  have hnotFun : ¬ BigStepOpClass .eval .funApp := by
                    intro hc
                    cases hc
                  have hnotForce : ¬ BigStepOpClass .eval .force := by
                    intro hc
                    cases hc
                  have hbig : BigStepEvaluate ck env s (.app .eval [])
                      (s, .err (.abort .typeError)) := by
                    refine BigStepEvaluate.appBad ck env .eval [] [] s s
                      (BigStepEvaluateList.nil ck env s) ?_ hnotFun hnotForce
                    simp [doApp, doAppNumericCore, doAppBasic]
                  exact evaluateStateExpAbort ck env s (.app .eval [])
                    .typeError hbig c
              | simple =>
                  simp only [smallApplication, hg, toSmallSt] at hstep
                  cases hdo : doApp (s.refs, s.ffi) op [] with
                  | none =>
                      simp only [hdo] at hstep
                      have hEq : (.eabort a : EStepResult σ) =
                          .eabort .typeError := by
                        simpa using hstep.symm
                      have ha : a = .typeError := by injection hEq
                      rw [ha]
                      have hclass : BigStepOpClass op .simple :=
                        ((getOpClassOpClass op).2.1).mp hg
                      have hnot := (opClass11 op).1 hclass
                      have hbig : BigStepEvaluate ck env s (.app op [])
                          (s, .err (.abort .typeError)) := by
                        refine BigStepEvaluate.appBad ck env op [] [] s s
                          (BigStepEvaluateList.nil ck env s) ?_
                          hnot.2 hnot.1
                        simpa using hdo
                      exact evaluateStateExpAbort ck env s (.app op [])
                        .typeError hbig c
                  | some p =>
                      rcases p with ⟨⟨refs', ffi'⟩, res⟩
                      cases res with
                      | val v => simp [hdo, smallReturn] at hstep
                      | err err =>
                          cases err with
                          | raise v => simp [hdo] at hstep
                          | abort a' =>
                              simp only [hdo] at hstep
                              have hEq : (.eabort a : EStepResult σ) =
                                  .eabort a' := by
                                simpa using hstep.symm
                              have ha : a = a' := by injection hEq
                              rw [ha]
                              have hclass : BigStepOpClass op .simple :=
                                ((getOpClassOpClass op).2.1).mp hg
                              have hdo' : doApp (s.refs, s.ffi) op
                                  ([] : List Value) =
                                  some ((refs', ffi'), .err (.abort a')) := hdo
                              have hstate := doApp_type_error
                                (s.refs, s.ffi) op ([] : List Value)
                                (refs', ffi') a' hdo'
                              have hrefs : refs' = s.refs := by
                                have := congrArg Prod.fst hstate
                                simpa using this
                              have hffi : ffi' = s.ffi := by
                                have := congrArg Prod.snd hstate
                                simpa using this
                              have hstateEq :
                                  ({ s with refs := refs', ffi := ffi' } :
                                    State σ) = s := by
                                rw [hrefs, hffi]
                              have hbig0 : BigStepEvaluate ck env s
                                  (.app op [])
                                  ({ s with refs := refs', ffi := ffi' },
                                    .err (.abort a')) :=
                                BigStepEvaluate.appSimple ck env op [] []
                                  (.err (.abort a')) s s refs' ffi'
                                  (BigStepEvaluateList.nil ck env s) hdo' hclass
                              have hbig : BigStepEvaluate ck env s
                                  (.app op []) (s, .err (.abort a')) := by
                                simpa [hstateEq] using hbig0
                              exact evaluateStateExpAbort ck env s (.app op [])
                                a' hbig c
      | log op e1 e2 => simp [smallEStep, smallPush, toSmallSt] at hstep
      | if_ e1 e2 e3 => simp [smallEStep, smallPush, toSmallSt] at hstep
      | mat e1 pes => simp [smallEStep, smallPush, toSmallSt] at hstep
      | let_ n e1 e2 => simp [smallEStep, smallPush, toSmallSt] at hstep
      | letrec funs body =>
          by_cases hdist : (funs.map Prod.fst).Nodup
          · simp [smallEStep, hdist, toSmallSt] at hstep
          · simp only [smallEStep, hdist] at hstep
            have hEq : (.eabort a : EStepResult σ) =
                .eabort .typeError := by
              simpa using hstep.symm
            have ha : a = .typeError := by injection hEq
            rw [ha]
            have hbig : BigStepEvaluate ck env s (.letrec funs body)
                (s, .err (.abort .typeError)) :=
              BigStepEvaluate.letrecBad ck env funs body s hdist
            exact evaluateStateExpAbort ck env s (.letrec funs body)
              .typeError hbig c
      | tannot e1 t => simp [smallEStep, smallPush, toSmallSt] at hstep
      | lannot e1 l => simp [smallEStep, smallPush, toSmallSt] at hstep
      | con cn es =>
          by_cases hcheck : doConCheck env.c cn es.length = true
          · simp only [smallEStep, hcheck, ↓reduceIte] at hstep
            cases hrev : es.reverse with
            | nil =>
                obtain ⟨v, hv⟩ :=
                  Flapjack.SemanticPrimitivesProps.doConCheck_buildConv
                    env.c cn [] es.length hcheck
                simp only [hrev] at hstep
                simp [hv, smallReturn] at hstep
            | cons e es' =>
                simp only [hrev, smallPush] at hstep
                simp at hstep
          · simp only [smallEStep, hcheck] at hstep
            have hEq : (.eabort a : EStepResult σ) =
                .eabort .typeError := by
              simpa using hstep.symm
            have ha : a = .typeError := by injection hEq
            rw [ha]
            have hbig : BigStepEvaluate ck env s (.con cn es)
                (s, .err (.abort .typeError)) :=
              BigStepEvaluate.conBadCheck ck env cn es s hcheck
            exact evaluateStateExpAbort ck env s (.con cn es)
              .typeError hbig c
  | val v =>
      have hcont : smallContinue (s.refs, s.ffi) v c = .eabort a := by
        simpa [smallEStep, toSmallSt] using hstep
      have hctxts := evaluateCtxtsValAbort s v c ck a hcont
      have hst : { s with clock := s.clock } = s := by
        cases s
        rfl
      exact EvaluateState.val ck env s s.clock v c (s, .err (.abort a))
        (by simpa [hst] using hctxts)
  | exn v =>
      cases c with
      | nil => simp [smallEStep] at hstep
      | cons frame cs =>
          rcases frame with ⟨cf, env_c⟩
          cases cf with
          | chandle _ pes => simp [smallEStep, toSmallSt] at hstep
          | _ => simp [smallEStep, toSmallSt] at hstep

/-- HOL `small_exp_to_big_exp` (`bigSmallEquivScript.sml:1132-1142`).
    Proof-length note: HOL's proof is 2 lines; this port is 27 lines (about
    13.5x), because Lean spells out the head-induction motive over the step
    state and the endpoint unpacking explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "small_exp_to_big_exp" 1132]
theorem smallExpToBigExp {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (refs : Store Value)
      (ffi : HolFfiState σ) (e : ExpValExn) (c : List SmallCtxt)
      (env' : SemEnv Value) (refs' : Store Value) (ffi' : HolFfiState σ)
      (e' : ExpValExn) (c' : List SmallCtxt),
      Relation.ReflTransGen smallEStepReln
        (env, (refs, ffi), e, c) (env', (refs', ffi'), e', c') →
        ∀ (s : State σ) (r : State σ × Result Value Value),
          EvaluateState ck
            (env', { s with refs := refs', ffi := ffi' }, e', c') r →
          EvaluateState ck
            (env, { s with refs := refs, ffi := ffi }, e, c) r := by
  intro ck env refs ffi e c env' refs' ffi' e' c' hrtc
  let P : SmallStepState σ → Prop := fun a =>
    ∀ (ck : Bool) (s : State σ) (r : State σ × Result Value Value),
      EvaluateState ck (env', { s with refs := refs', ffi := ffi' },
        e', c') r →
      EvaluateState ck (a.1,
        { s with refs := a.2.1.1, ffi := a.2.1.2 }, a.2.2.1, a.2.2.2) r
  have hP : P (env, (refs, ffi), e, c) := by
    refine Relation.ReflTransGen.head_induction_on
      (motive := fun a _ => P a) hrtc ?_ ?_
    · intro ck_b s r hEval
      simpa [P] using hEval
    · intro a cnext hstep h ih ck_b s r hEval
      rcases a with ⟨env_a, stffi_a, ev_a, cs_a⟩
      rcases stffi_a with ⟨refs_a, ffi_a⟩
      rcases cnext with ⟨env_c, stffi_c, ev_c, cs_c⟩
      rcases stffi_c with ⟨refs_c, ffi_c⟩
      have hc : EvaluateState ck_b
          (env_c, { s with refs := refs_c, ffi := ffi_c }, ev_c, cs_c) r :=
        ih ck_b s r hEval
      have hstep' : smallEStep (env_a, (refs_a, ffi_a), ev_a, cs_a) =
          .estep (env_c, (refs_c, ffi_c), ev_c, cs_c) := by
        simpa [smallEStepReln] using hstep
      exact oneStepBackward env_a s ev_a cs_a env_c ev_c cs_c ck_b r
        refs_a ffi_a refs_c ffi_c ⟨hstep', hc⟩
  intro s r hEval
  exact hP ck s r hEval

/-- HOL `evaluate_state_no_ctxt` (`bigSmallEquivScript.sml:1143-1153`).
    Proof-length note: HOL's proof is 4 lines; this port is 16 lines (about
    4.0x), because Lean spells out the clock transfer through
    bigUnclockedUnchanged and bigUnclockedIgnore. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_state_no_ctxt" 1143]
theorem evaluateStateNoCtxt {σ α : Type} :
    ∀ (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
      (r : State σ × Result Value Value) (_ck : α),
      EvaluateState false (env, s, .exp e, []) r ↔
        BigStepEvaluate false env { s with clock := r.1.clock } e r := by
  intro env s e r _ck
  rcases r with ⟨st, res⟩
  constructor
  · intro h
    cases h
    rename_i st_h clk res_h heval_big hctxts
    cases hctxts
    have hunch := bigUnclockedUnchanged.1 false env
      { s with clock := clk } e (st, res) heval_big rfl
    have hrel := bigUnclockedIgnore.1 false env
      { s with clock := clk } e (st, res) heval_big st.clock st res
      ⟨rfl, hunch.1⟩
    simpa [withClockWithClock] using hrel
  · intro h
    exact EvaluateState.exp false env s st st.clock e [] res (st, res) h
      (EvaluateCtxts.nil false st res)

/-- HOL `evaluate_state_val_no_ctxt`
    (`bigSmallEquivScript.sml:1154-1162`).
    Proof-length note: HOL's proof is 2 lines; this port is 11 lines (about
    5.5x), because both directions of the empty-context biconditional are
    written out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_state_val_no_ctxt" 1154]
theorem evaluateStateValNoCtxt {σ : Type} (env : SemEnv Value)
    (s : State σ) (e : Value) (r : State σ × Result Value Value) :
    EvaluateState false (env, s, .val e, []) r ↔
      ∃ clk : Nat, r = ({ s with clock := clk }, .val e) := by
  constructor
  · intro h
    cases h with
    | val env_h s_h clk v_h c_h bv hctxts =>
        cases hctxts
        exact ⟨clk, rfl⟩
  · intro h
    rcases h with ⟨clk, rfl⟩
    exact EvaluateState.val false env s clk e []
      ({ s with clock := clk }, .val e)
      (EvaluateCtxts.nil false ({ s with clock := clk }) (.val e))

/-- HOL `evaluate_state_val_raise_ctxt`
    (`bigSmallEquivScript.sml:1163-1172`).
    Proof-length note: HOL's proof is 3 lines; this port is 22 lines (about
    7.3x), because both directions of the craise-context biconditional and
    the two context constructors are written explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "evaluate_state_val_raise_ctxt" 1163]
theorem evaluateStateValRaiseCtxt {σ : Type} (env : SemEnv Value)
    (s : State σ) (v : Value) (env' : SemEnv Value)
    (r : State σ × Result Value Value) :
    EvaluateState false (env, s, .val v, [((.craise ()), env')]) r ↔
      ∃ clk : Nat, r = ({ s with clock := clk }, .err (.raise v)) := by
  constructor
  · intro h
    cases h with
    | val env_h s_h clk v_h c_h bv hctxts =>
        cases hctxts with
        | cons env_c s1 s2 frame value cs res bv' hctxt hrest =>
            cases hctxt
            cases hrest
            exact ⟨clk, rfl⟩
  · intro h
    rcases h with ⟨clk, rfl⟩
    let st : State σ := { s with clock := clk }
    have hctxt : EvaluateCtxt false env' st (.craise ()) v
        (st, .err (.raise v)) :=
      EvaluateCtxt.craise false env' st v
    have hrest : EvaluateCtxts false st [] (.err (.raise v))
        (st, .err (.raise v)) :=
      EvaluateCtxts.nil false st (.err (.raise v))
    exact EvaluateState.val false env s clk v
      [((.craise ()), env')] (st, .err (.raise v))
      (EvaluateCtxts.cons false env' st st (.craise ()) v [] (.err (.raise v))
        (st, .err (.raise v)) hctxt hrest)

private theorem stateClockRefsEq {σ : Type} {s s' : State σ}
    (hclock : s.clock = s'.clock)
    (htype : s.nextTypeStamp = s'.nextTypeStamp)
    (hexn : s.nextExnStamp = s'.nextExnStamp)
    (hevst : s.evalState = s'.evalState) :
    ({ { s' with refs := s.refs, ffi := s.ffi } with
        clock := s'.clock } : State σ) = s := by
  cases s
  cases s'
  simp_all

private theorem stateClockRefsEq' {σ : Type} {s s' : State σ}
    (hclock : s.clock = s'.clock)
    (htype : s.nextTypeStamp = s'.nextTypeStamp)
    (hexn : s.nextExnStamp = s'.nextExnStamp)
    (hevst : s.evalState = s'.evalState) :
    ({ { s with refs := s'.refs, ffi := s'.ffi } with
        clock := s'.clock } : State σ) = s' := by
  cases s
  cases s'
  simp_all

private theorem stateStartClockEq {σ : Type} {s s' : State σ}
    (hclock : s.clock = s'.clock) :
    ({ { s with refs := s.refs, ffi := s.ffi } with
        clock := s'.clock } : State σ) = s := by
  cases s
  simp at hclock
  simp [hclock]

private theorem stateSelfUpdate {σ : Type} (s : State σ) :
    ({ s with refs := s.refs, ffi := s.ffi } : State σ) = s := by
  cases s
  rfl

/-- HOL `small_big_exp_equiv` (`bigSmallEquivScript.sml:1178-1223`).
    Proof-length note: HOL's proof is 36 lines; this port is 84 lines with
    the private state-equality helpers counted (73 own lines and 11 helper
    lines, about 2.3x), because Lean spells out each result and abort case and
    the state-update equalities explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "small_big_exp_equiv" 1178]
theorem smallBigExpEquiv {σ : Type} :
    ∀ (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
      (s' : State σ) (r : Result Value Value),
      (smallEval env (toSmallSt s) e [] (toSmallSt s', r) ∧
        s.clock = s'.clock ∧ s.nextTypeStamp = s'.nextTypeStamp ∧
        s.nextExnStamp = s'.nextExnStamp ∧ s.evalState = s'.evalState) ↔
        BigStepEvaluate false env s e (s', r) := by
  intro env s e s' r
  constructor
  · intro h
    rcases h with ⟨hSmall, hclock, htype, hexn, hevst⟩
    cases r with
    | val v =>
        simp only [smallEval] at hSmall
        rcases hSmall with ⟨env', hrtc⟩
        let base : State σ := { s with refs := s'.refs, ffi := s'.ffi }
        have hs' : ({ base with clock := s'.clock } : State σ) = s' :=
          stateClockRefsEq' hclock htype hexn hevst
        have hEnd : EvaluateState false (env', base, .val v, [])
            (s', .val v) := by
          apply (evaluateStateValNoCtxt env' base v (s', .val v)).mpr
          exact ⟨s'.clock, by rw [hs']⟩
        have hEv := smallExpToBigExp false env s.refs s.ffi (.exp e) []
          env' s'.refs s'.ffi (.val v) [] hrtc s (s', .val v) hEnd
        have hstart := stateStartClockEq (s := s) (s' := s') hclock
        have hbig := (evaluateStateNoCtxt (α := Unit) env
          { s with refs := s.refs, ffi := s.ffi } e (s', .val v) ()).mp hEv
        simpa [hstart] using hbig
    | err err =>
        cases err with
        | raise v =>
            simp only [smallEval] at hSmall
            rcases hSmall with ⟨env', hrtc⟩
            let base : State σ := { s with refs := s'.refs, ffi := s'.ffi }
            have hs' : ({ base with clock := s'.clock } : State σ) = s' :=
              stateClockRefsEq' hclock htype hexn hevst
            have hEnd : EvaluateState false (env', base, .exn v, [])
                (s', .err (.raise v)) := by
              refine EvaluateState.exn false env' base s'.clock v []
                (s', .err (.raise v)) ?_
              rw [hs']
              exact EvaluateCtxts.nil false s' (.err (.raise v))
            have hEv := smallExpToBigExp false env s.refs s.ffi (.exp e) []
              env' s'.refs s'.ffi (.exn v) [] hrtc s (s', .err (.raise v))
              hEnd
            have hstart := stateStartClockEq (s := s) (s' := s') hclock
            have hbig := (evaluateStateNoCtxt (α := Unit) env
              { s with refs := s.refs, ffi := s.ffi } e
              (s', .err (.raise v)) ()).mp hEv
            simpa [hstart] using hbig
        | abort a =>
            simp only [smallEval] at hSmall
            rcases hSmall with ⟨env', e'', c'', hrtc, hstepAbort⟩
            have hEndStep : EvaluateState false (env', s', e'', c'')
                (s', .err (.abort a)) :=
              oneStepBackwardTypeError env' s' e'' c'' a false hstepAbort
            have hEndSelf :
                ({ s' with refs := s'.refs, ffi := s'.ffi } : State σ) = s' :=
              stateSelfUpdate s'
            have hEnd : EvaluateState false
                (env', { s' with refs := s'.refs, ffi := s'.ffi },
                  e'', c'') (s', .err (.abort a)) := by
              rw [hEndSelf]
              exact hEndStep
            have hEv := smallExpToBigExp false env s.refs s.ffi (.exp e) []
              env' s'.refs s'.ffi e'' c'' hrtc s' (s', .err (.abort a)) hEnd
            have hstart := stateClockRefsEq (s := s) (s' := s')
              hclock htype hexn hevst
            have hbig := (evaluateStateNoCtxt (α := Unit) env
              { s' with refs := s.refs, ffi := s.ffi } e
              (s', .err (.abort a)) ()).mp hEv
            simpa [hstart] using hbig
  · intro hBig
    have hsmall : smallEval env (toSmallSt s) e [] (toSmallSt s', r) := by
      have h := bigExpToSmallExp.1 false env s e (s', r) hBig rfl
      simpa [toSmallRes] using h
    have hclock := ((bigUnclocked s env e s' r 0 0).1 hBig).2
    have hno := (evaluateNoNewTypesExns (σ := σ)).1 false env s e (s', r)
      hBig
    exact ⟨hsmall, hclock, hno.1, hno.2.1, hno.2.2⟩

end Flapjack.AltSemantics
