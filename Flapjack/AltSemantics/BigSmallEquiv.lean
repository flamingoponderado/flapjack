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

end Flapjack.AltSemantics
