module

public import Flapjack.AltSemantics.BigSmallEquiv.Decs
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-!
# `bigSmallEquivScript`: timeout executions

Counterpart of the timeout lemmas of
`cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml`.
-/

namespace Flapjack.AltSemantics

open Flapjack AstHOL SemanticPrimitivesHOL NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

private theorem stateSelfRefsFfi {σ : Type} (s : State σ) :
    ({ s with refs := s.refs, ffi := s.ffi } : State σ) = s := by
  cases s
  rfl

private theorem errPairEqTimeout {σ : Type} {α β : Type}
    {s1 s2 : State σ} {err : ErrorResult Value}
    (href : (s1, (Result.err err : Result α Value)) =
      (s2, (Result.err (.abort .timeoutError) : Result α Value))) :
    (s1, (Result.err err : Result β Value)) =
      (s2, (Result.err (.abort .timeoutError) : Result β Value)) := by
  have hfst : s1 = s2 := congrArg Prod.fst href
  have hsnd : (Result.err err : Result α Value) =
      (Result.err (.abort .timeoutError) : Result α Value) :=
    congrArg Prod.snd href
  have herr : err = .abort .timeoutError := by
    injection hsnd with h1
  rw [hfst, herr]

private theorem abortEqOfErrTimeout {α : Type} {a : Abort}
    (h : (Result.err (ErrorResult.abort a) : Result Value α) =
      Result.err (.abort .timeoutError)) : a = .timeoutError := by
  injection h with h1
  injection h1 with h2

private theorem bigEvaluateTimeoutStateEq {σ : Type} (env : SemEnv Value)
    (s1 s2 : State σ) (e : AstHOL.Exp)
    (h : BigStepEvaluate true env s1 e (s2, .err (.abort .timeoutError))) :
    ({ s1 with clock := s2.clock, refs := s2.refs, ffi := s2.ffi } :
      State σ) = s2 := by
  obtain ⟨ht, hx, he⟩ := (evaluateNoNewTypesExns (σ := σ)).1 true env s1 e
    (s2, .err (.abort .timeoutError)) h
  cases s1
  cases s2
  simp_all

private theorem smallEvalOfClockedNonTimeout {σ : Type} (env : SemEnv Value)
    (s : State σ) (e : AstHOL.Exp) (s' : State σ) (r : Result Value Value)
    (h : BigStepEvaluate true env s e (s', r))
    (hne : r ≠ .err (.abort .timeoutError)) :
    smallEval env (toSmallSt s) e [] (toSmallSt s', r) := by
  have hfalse := bigClockedToUnclocked env s e s' r ⟨h, hne⟩
  have hs := (bigExpToSmallExp (σ := σ)).1 false env s e
    ({ s' with clock := s.clock }, r) hfalse rfl
  simpa [toSmallRes, toSmallSt] using hs

private theorem smallEvalListOfClockedVal {σ : Type} (env : SemEnv Value)
    (s : State σ) (es : List AstHOL.Exp) (s' : State σ)
    (vs : List Value)
    (h : BigStepEvaluateList true env s es (s', .val vs)) :
    SmallEvalList env (toSmallSt s) es (toSmallSt s', .val vs) := by
  have hne : (.val vs : Result (List Value) Value) ≠
      .err (.abort .timeoutError) := by simp
  have hfalse := bigClockedToUnclockedList env s es (s', .val vs) ⟨h, hne⟩
  have hs := (bigExpToSmallExp (σ := σ)).2.1 false env s es
    ({ s' with clock := s.clock }, .val vs) hfalse rfl
  simpa [toSmallRes, toSmallSt] using hs

private theorem prefixChildFrame {σ : Type} (env : SemEnv Value)
    (s : State σ) (s' : State σ) (outer child : AstHOL.Exp)
    (frame : SmallCtxt)
    (hstep : smallEStepReln (env, toSmallSt s, .exp outer, [])
      (env, toSmallSt s, .exp child, [frame]))
    (hchild : ∃ (env' : SemEnv Value) (ev : ExpValExn)
        (cs : List SmallCtxt),
      Relation.ReflTransGen smallEStepReln
        (env, toSmallSt s, .exp child, [])
        (env', toSmallSt s', ev, cs)) :
    ∃ (env' : SemEnv Value) (ev : ExpValExn) (cs : List SmallCtxt),
      Relation.ReflTransGen smallEStepReln
        (env, toSmallSt s, .exp outer, [])
        (env', toSmallSt s', ev, cs) := by
  rcases hchild with ⟨env', ev, cs, hrtc⟩
  have hlift := eStepAddCtxt (toSmallSt s) env (.exp child) []
    (toSmallSt s') env' ev cs [frame] hrtc
  have hfull := Relation.ReflTransGen.head hstep hlift
  exact ⟨env', ev, cs ++ [frame], hfull⟩

private theorem prefixSmallEvalThenNext {σ : Type} (env : SemEnv Value)
    (s s2 : State σ) (outer child next : AstHOL.Exp)
    (frame : SmallCtxt) (env2 : SemEnv Value) (v : Value)
    (hstep0 : smallEStepReln (env, toSmallSt s, .exp outer, [])
      (env, toSmallSt s, .exp child, [frame]))
    (hsmall : smallEval env (toSmallSt s) child [] (toSmallSt s2, .val v))
    (hstep1 : ∀ (envE : SemEnv Value),
      smallEStepReln (envE, toSmallSt s2, .val v, [frame])
        (env2, toSmallSt s2, .exp next, [])) :
    Relation.ReflTransGen smallEStepReln
      (env, toSmallSt s, .exp outer, [])
      (env2, toSmallSt s2, .exp next, []) := by
  simp only [smallEval] at hsmall
  rcases hsmall with ⟨envE, hrtcE⟩
  have hlift := eStepAddCtxt (toSmallSt s) env (.exp child) []
    (toSmallSt s2) envE (.val v) [] [frame] hrtcE
  have htail := hstep1 envE
  have hrtc1 := Relation.ReflTransGen.tail hlift htail
  exact Relation.ReflTransGen.head hstep0 hrtc1

private theorem appFunAppPrefix {σ : Type} (op : Op) (env : SemEnv Value)
    (s1 s2 : State σ) (es : List AstHOL.Exp) (vs : List Value)
    (env' : SemEnv Value) (e : AstHOL.Exp)
    (hclass : BigStepOpClass op .funApp)
    (happ : doOpApp vs.reverse = some (env', e))
    (hsmall : SmallEvalList env (toSmallSt s1) es.reverse
      (toSmallSt s2, .val vs)) :
    Relation.ReflTransGen smallEStepReln
      (env, toSmallSt s1, .exp (.app op es), [])
      (env', toSmallSt s2, .exp e, []) := by
  have hget : getOpClass op = .funApp :=
    ((getOpClassOpClass op).1).mpr hclass
  rcases smallEvalListAppValRTC env (toSmallSt s1) op es
      (toSmallSt s2) vs hsmall with
    ⟨envA, evA, cA, hpre, hstep⟩
  have hstepApp : smallApplication op env (toSmallSt s2) vs.reverse [] =
      .estep (env', toSmallSt s2, .exp e, []) := by
    simp [smallApplication, hget, happ]
  have hstep' : smallEStep (envA, toSmallSt s2, evA, cA) =
      .estep (env', toSmallSt s2, .exp e, []) := by
    rw [hstep, hstepApp]
  exact Relation.ReflTransGen.tail hpre hstep'

private theorem forceNotEvaluatedPrefix {σ : Type} (op : Op)
    (env : SemEnv Value) (s1 s2 : State σ) (es : List AstHOL.Exp)
    (vs : List Value) (f : Value)
    (hclass : BigStepOpClass op .force)
    (hthunk : destThunk vs.reverse s2.refs = .isThunk .notEvaluated f)
    (hsmall : SmallEvalList env (toSmallSt s1) es.reverse
      (toSmallSt s2, .val vs)) :
    ∃ (n : Nat),
      Relation.ReflTransGen smallEStepReln
        (env, toSmallSt s1, .exp (.app op es), [])
        (env, toSmallSt s2, .val f,
          [((.capp .opapp [.conv none []] () [], env)),
            ((.cforce n, env))]) := by
  have hget : getOpClass op = .force :=
    ((getOpClassOpClass op).2.2).mpr hclass
  rcases smallEvalListAppValRTC env (toSmallSt s1) op es
      (toSmallSt s2) vs hsmall with
    ⟨envA, evA, cA, hpre, hstep⟩
  rcases smallApplication_force_notEvaluated op env (toSmallSt s2)
      vs.reverse f hget hthunk with ⟨n, _hshape, happApp⟩
  have hstep' : smallEStep (envA, toSmallSt s2, evA, cA) =
      .estep (env, toSmallSt s2, .val f,
        [((.capp .opapp [.conv none []] () [], env)),
          ((.cforce n, env))]) := by
    rw [hstep, happApp]
  exact ⟨n, Relation.ReflTransGen.tail hpre hstep'⟩

private theorem eStepToMatchCmatAny {α : Type} :
    ∀ (env : SemEnv Value) (s : Store Value × HolFfiState α)
      (v : Value) (pes : List (Pat × AstHOL.Exp))
      (s' : Store Value × HolFfiState α) (errV : Value),
      EStepToMatch env s v pes s' →
      ∀ (env'' : SemEnv Value),
        ∃ (ev : ExpValExn) (env' : SemEnv Value)
          (cs : List SmallCtxt),
          Relation.ReflTransGen smallEStepReln
            (env'', s, .val v, [(.cmat () pes errV, env)])
            (env', s', ev, cs) := by
  intro env s v pes s' errV h
  induction h with
  | stepMatch hdistinct hpmatch hrtc =>
      rename_i env' e env'' st' ev cs p pes'
      intro env2
      have hstep : smallEStepReln
          (env2, s, .val v, [(.cmat () ((p, e) :: pes') errV, env)])
          ({ env with v := nsAppend (alistToNs env') env.v },
            s, .exp e, []) := by
        simp [smallEStepReln, smallEStep, smallContinue, hdistinct, hpmatch]
      exact ⟨ev, env'', cs,
        Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep) hrtc⟩
  | stepNoMatch hdistinct hpmatch hmatch ih =>
      rename_i e p pes' st'
      intro env2
      have hstep : smallEStepReln
          (env2, s, .val v, [(.cmat () ((p, e) :: pes') errV, env)])
          (env, s, .val v, [(.cmat () pes' errV, env)]) := by
        simp [smallEStepReln, smallEStep, smallContinue, hdistinct, hpmatch]
      rcases ih env with ⟨ev, env', cs, hrtc⟩
      exact ⟨ev, env', cs,
        Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep) hrtc⟩

private theorem bigExpToSmallExpTimeoutExpr {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
      (r : State σ × Result Value Value),
      BigStepEvaluate ck env s e r →
        ∀ (s' : State σ),
          r = (s', .err (.abort .timeoutError)) ∧ ck = true →
          ∃ (env' : SemEnv Value) (ev : ExpValExn) (cs : List SmallCtxt),
            Relation.ReflTransGen smallEStepReln
              (env, toSmallSt s, .exp e, [])
              (env', toSmallSt s', ev, cs) := by
  intro ck env s e r h
  apply BigStepEvaluate.rec
    (motive_1 := fun ck env s e r _ =>
      ∀ (s' : State σ), r = (s', .err (.abort .timeoutError)) ∧ ck = true →
        ∃ (env' : SemEnv Value) (ev : ExpValExn) (cs : List SmallCtxt),
          Relation.ReflTransGen smallEStepReln
            (env, toSmallSt s, .exp e, [])
            (env', toSmallSt s', ev, cs))
    (motive_2 := fun ck env s es r _ =>
      ∀ (s' : State σ), r = (s', .err (.abort .timeoutError)) ∧ ck = true →
        ∃ (left : List AstHOL.Exp) (mid : AstHOL.Exp)
          (right : List AstHOL.Exp)
          (sl : Store Value × HolFfiState σ) (vs : List Value)
          (env' : SemEnv Value) (ev : ExpValExn) (cs : List SmallCtxt),
          es = left ++ [mid] ++ right ∧
          SmallEvalList env (toSmallSt s) left (sl, .val vs) ∧
          Relation.ReflTransGen smallEStepReln
            (env, sl, .exp mid, []) (env', toSmallSt s', ev, cs))
    (motive_3 := fun ck env s v pes err_v r _ =>
      ∀ (s' : State σ), r = (s', .err (.abort .timeoutError)) ∧ ck = true →
        EStepToMatch env (toSmallSt s) v pes (toSmallSt s'))
  case t => exact h
  case lit =>
      intro ck env l st s' hprem
      cases hprem.1
  case raiseRval =>
      intro ck env e s1 s2 v heval ih s' hprem
      cases hprem.1
  case raiseRerr =>
      intro ck env e s1 s2 err heval ih s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have ihE := ih s' ⟨hr, rfl⟩
      let frame : SmallCtxt := ((.craise ()), env)
      have hstep : smallEStepReln
          (env, toSmallSt s1, .exp (.raise e), [])
          (env, toSmallSt s1, .exp e, [frame]) := by
        simp [smallEStepReln, smallEStep, smallPush, frame]
      exact prefixChildFrame env s1 s' (.raise e) e frame hstep ihE
  case handleRval =>
      intro ck env e pes s1 s2 v heval ih s' hprem
      cases hprem.1
  case handleMatch =>
      intro ck env e pes v s1 s2 bv heval hmatch hcan ih_eval ih_match
        s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hsmallE := smallEvalOfClockedNonTimeout env s1 e s2
        (.err (.raise v)) heval (by simp)
      simp only [smallEval] at hsmallE
      rcases hsmallE with ⟨envE, hrtcE⟩
      let chandleFrame : SmallCtxt := ((.chandle () pes), env)
      let cmatCheckFrame : SmallCtxt := ((.cmatCheck () pes v), env)
      let cmatFrame : SmallCtxt := ((.cmat () pes v), env)
      have hstep0 : smallEStepReln
          (env, toSmallSt s1, .exp (.handle e pes), [])
          (env, toSmallSt s1, .exp e, [chandleFrame]) := by
        simp [smallEStepReln, smallEStep, smallPush, chandleFrame]
      have hlift := eStepAddCtxt (toSmallSt s1) env (.exp e) []
        (toSmallSt s2) envE (.exn v) [] [chandleFrame] hrtcE
      have hrtc1 := Relation.ReflTransGen.head hstep0 hlift
      have hstepExn : smallEStepReln
          (envE, toSmallSt s2, .exn v, [chandleFrame])
          (envE, toSmallSt s2, .val v, [cmatCheckFrame]) := by
        simp [smallEStepReln, smallEStep, chandleFrame, cmatCheckFrame]
      have hrtc2 := Relation.ReflTransGen.tail hrtc1 hstepExn
      have hstepCheck : smallEStepReln
          (envE, toSmallSt s2, .val v, [cmatCheckFrame])
          (env, toSmallSt s2, .val v, [cmatFrame]) := by
        simp [smallEStepReln, smallEStep, smallContinue, cmatCheckFrame,
          cmatFrame, toSmallSt, hcan]
      have hrtc3 := Relation.ReflTransGen.tail hrtc2 hstepCheck
      have ihm := ih_match s' ⟨hr, rfl⟩
      have hcmat := eStepToMatchCmat env (toSmallSt s2) v pes
        (toSmallSt s') ihm env
      rcases hcmat with ⟨ev, env', cs, hrtcM⟩
      exact ⟨env', ev, cs, hrtc3.trans hrtcM⟩
  case handleAbort =>
      intro ck env e pes s1 s2 a heval ih s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have ihE := ih s' ⟨hr, rfl⟩
      let frame : SmallCtxt := ((.chandle () pes), env)
      have hstep : smallEStepReln
          (env, toSmallSt s1, .exp (.handle e pes), [])
          (env, toSmallSt s1, .exp e, [frame]) := by
        simp [smallEStepReln, smallEStep, smallPush, frame]
      exact prefixChildFrame env s1 s' (.handle e pes) e frame hstep ihE
  case handleNoMatch =>
      intro ck env e pes v s1 s2 heval hcan ih s' hprem
      cases hprem.1
  case conNone =>
      intro ck env cn es vs s0 s1 v hcheck hconv hlist ih s' hprem
      cases hprem.1
  case conBadCheck =>
      intro ck env cn es s hcheck s' hprem
      cases hprem.1
  case conErr =>
      intro ck env cn es err s0 s1 hcheck hlist ih_list s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hrL := errPairEqTimeout (α := Value) (β := List Value) hr
      have ihL := ih_list s' ⟨hrL, rfl⟩
      rcases ihL with
        ⟨left, mid, right, sl, vs, env', ev, cs, hes, hleft, hrtcMid⟩
      cases left with
      | nil =>
          simp only [List.nil_append] at hes
          cases hleft
          let frame : SmallCtxt := ((.ccon cn [] () right), env)
          have hstep0 : smallEStepReln
              (env, toSmallSt s0, .exp (.con cn es), [])
              (env, toSmallSt s0, .exp mid, [frame]) := by
            simp [smallEStepReln, smallEStep, hcheck, hes, smallPush, frame]
          have hlift := eStepAddCtxt (toSmallSt s0) env (.exp mid) []
            (toSmallSt s') env' ev cs [frame] hrtcMid
          exact ⟨env', ev, cs ++ [frame],
            Relation.ReflTransGen.head hstep0 hlift⟩
      | cons hd tl =>
          simp only [List.cons_append] at hes
          have hlen : es.length = tl.length + right.length + 2 := by
            rw [← List.length_reverse, hes]
            simp [List.length_append]
            omega
          have hcond : doConCheck env.c cn
              (tl.length + right.length + ([] : List Value).length + 2) =
                true := by
            simpa [hlen] using hcheck
          have hstep0 : smallEStepReln
              (env, toSmallSt s0, .exp (.con cn es), [])
              (env, toSmallSt s0, .exp hd,
                [((.ccon cn [] () (tl ++ [mid] ++ right)), env)]) := by
            simp [smallEStepReln, smallEStep, hcheck, hes, smallPush]
          have hmid := eStepToCon tl mid right env (toSmallSt s0) hd sl
            vs cn [] ⟨hleft, hcond⟩
          have hmid' : Relation.ReflTransGen smallEStepReln
              (env, toSmallSt s0, .exp hd,
                [((.ccon cn [] () (tl ++ [mid] ++ right)), env)])
              (env, sl, .exp mid,
                [((.ccon cn vs.reverse () right), env)]) := by
            simpa only [List.append_nil] using hmid
          let frame : SmallCtxt := ((.ccon cn vs.reverse () right), env)
          have hlift := eStepAddCtxt sl env (.exp mid) []
            (toSmallSt s') env' ev cs [frame] hrtcMid
          have hfull := Relation.ReflTransGen.head hstep0
            (hmid'.trans hlift)
          exact ⟨env', ev, cs ++ [frame], hfull⟩
  case varSome =>
      intro ck env n v s hlookup s' hprem
      cases hprem.1
  case varNone =>
      intro ck env n s hlookup s' hprem
      cases hprem.1
  case fn =>
      intro ck env n body s s' hprem
      cases hprem.1
  case letrecOk =>
      intro ck env funs body bv s hdistinct heval ih s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hnext := ih s' ⟨hr, rfl⟩
      rcases hnext with ⟨env2, ev2, cs2, hrtc2⟩
      have hstep : smallEStepReln
          (env, toSmallSt s, .exp (.letrec funs body), [])
          ({ env with v := buildRecEnv funs env env.v },
            toSmallSt s, .exp body, []) := by
        simp [smallEStepReln, smallEStep, hdistinct]
      exact ⟨env2, ev2, cs2,
        Relation.ReflTransGen.head hstep hrtc2⟩
  case letrecBad =>
      intro ck env funs body s hdistinct s' hprem
      cases hprem.1
  case tannot =>
      intro ck env e t s bv heval ih s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have ihE := ih s' ⟨hr, rfl⟩
      let frame : SmallCtxt := ((.ctannot () t), env)
      have hstep : smallEStepReln
          (env, toSmallSt s, .exp (.tannot e t), [])
          (env, toSmallSt s, .exp e, [frame]) := by
        simp [smallEStepReln, smallEStep, smallPush, frame]
      exact prefixChildFrame env s s' (.tannot e t) e frame hstep ihE
  case lannot =>
      intro ck env e l s bv heval ih s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have ihE := ih s' ⟨hr, rfl⟩
      let frame : SmallCtxt := ((.clannot () l), env)
      have hstep : smallEStepReln
          (env, toSmallSt s, .exp (.lannot e l), [])
          (env, toSmallSt s, .exp e, [frame]) := by
        simp [smallEStepReln, smallEStep, smallPush, frame]
      exact prefixChildFrame env s s' (.lannot e l) e frame hstep ihE
  case nil =>
      intro ck env s s' hprem
      cases hprem.1
  case consVal =>
      intro ck env e es v vs s1 s2 s3 he hlist ihE ihL s' hprem
      cases hprem.1
  case consErr =>
      intro ck env e es err s1 s2 he ih s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hrE := errPairEqTimeout (α := List Value) (β := Value) hr
      have ihE := ih s' ⟨hrE, rfl⟩
      rcases ihE with ⟨env', ev, cs, hrtc⟩
      refine ⟨[], e, es, toSmallSt s1, [], env', ev, cs, ?_, ?_, ?_⟩
      · simp
      · exact SmallEvalList.nil env (toSmallSt s1)
      · simpa using hrtc
  case consTailErr =>
      intro ck env e es v err s1 s2 s3 he hlist ihE ihL s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hsmallE := smallEvalOfClockedNonTimeout env s1 e s2
        (.val v) he (by simp)
      simp only [smallEval] at hsmallE
      rcases hsmallE with ⟨envE, hrtcE⟩
      have ihL' := ihL s' ⟨hr, rfl⟩
      rcases ihL' with
        ⟨left, mid, right, sl, vs, env', ev, cs, hes, hleft, hrtcMid⟩
      refine ⟨e :: left, mid, right, sl, v :: vs, env', ev, cs,
        ?_, ?_, ?_⟩
      · rw [hes]
        simp
      · exact SmallEvalList.consVal hrtcE hleft
      · exact hrtcMid
  case appFunApp =>
      intro op ck env es vs env' e bv s1 s2 hlist happ hclock hclass
        heval ihList ihEval s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hsmall := smallEvalListOfClockedVal env s1 es.reverse s2 vs
        hlist
      have hpre := appFunAppPrefix op env s1 s2 es vs env' e
        hclass happ hsmall
      have hih' : ∃ (env'' : SemEnv Value) (ev : ExpValExn)
          (cs : List SmallCtxt),
          Relation.ReflTransGen smallEStepReln
            (env', toSmallSt s2, .exp e, [])
            (env'', toSmallSt s', ev, cs) := by
        simpa [toSmallSt] using ihEval s' ⟨hr, rfl⟩
      rcases hih' with ⟨env2, ev2, cs2, hrtc2⟩
      exact ⟨env2, ev2, cs2, hpre.trans hrtc2⟩
  case appFunAppTimeout =>
      intro op ck env es vs env' e s1 s2 hlist happ hclock hclass
        hckTrue ihList s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hs : s2 = s' := congrArg Prod.fst hr
      subst s'
      have hsmall := smallEvalListOfClockedVal env s1 es.reverse s2 vs
        hlist
      rcases smallEvalListAppValRTC env (toSmallSt s1) op es
          (toSmallSt s2) vs hsmall with
        ⟨envA, evA, cA, hpre, hstep⟩
      exact ⟨envA, evA, cA, hpre⟩
  case appFunAppNone =>
      intro op ck env es vs s1 s2 hlist happ hclass ihList s' hprem
      cases hprem.1
  case appSimple =>
      intro ck env op es vs res s1 s2 refs' ffi' hlist happ hclass
        ihList s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hres : res = (.err (.abort .timeoutError) :
          Result Value Value) := congrArg Prod.snd hr
      cases res with
      | val v => cases hres
      | err err =>
          cases err with
          | raise v => cases hres
          | abort a =>
              have ha : a = .timeoutError :=
                abortEqOfErrTimeout (α := Value) hres
              have hdo : doApp (s2.refs, s2.ffi) op vs.reverse =
                  some ((refs', ffi'), .err (.abort a)) := by
                simpa using happ
              exact absurd ha (doApp_not_timeout (s2.refs, s2.ffi) op
                vs.reverse (refs', ffi') a hdo)
  case appForceBadRef =>
      intro ck env op es vs s1 s2 hlist hclass hthunk ihList s' hprem
      cases hprem.1
  case appForceNotThunk =>
      intro ck env op es vs s1 s2 hlist hclass hthunk ihList s' hprem
      cases hprem.1
  case appForceNoApp =>
      intro ck env op es vs s1 s2 f hlist hclass hthunk happ ihList
        s' hprem
      cases hprem.1
  case appForceEvaluated =>
      intro ck env op es vs v s1 s2 hlist hclass hthunk ihList s' hprem
      cases hprem.1
  case appForceTimeout =>
      intro ck env op es vs s1 s2 f env_e hlist hclass hthunk happ
        hckTrue hclock ihList s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hs : s2 = s' := congrArg Prod.fst hr
      subst s'
      have hsmall := smallEvalListOfClockedVal env s1 es.reverse s2 vs
        hlist
      rcases smallEvalListAppValRTC env (toSmallSt s1) op es
          (toSmallSt s2) vs hsmall with
        ⟨envA, evA, cA, hpre, hstep⟩
      exact ⟨envA, evA, cA, hpre⟩
  case appForceErr =>
      intro ck env op es vs s1 s2 f env' e s3 err hlist hclass hthunk
        happ hclock heval ihList ihEval s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hsmall := smallEvalListOfClockedVal env s1 es.reverse s2 vs
        hlist
      rcases forceNotEvaluatedPrefix op env s1 s2 es vs f hclass hthunk
          hsmall with ⟨n, hrtcVal⟩
      let cappFrame : SmallCtxt :=
        ((.capp .opapp [.conv none []] () [], env))
      let cforceFrame : SmallCtxt := ((.cforce n, env))
      have hrtcVal' : Relation.ReflTransGen smallEStepReln
          (env, toSmallSt s1, .exp (.app op es), [])
          (env, toSmallSt s2, .val f, [cappFrame, cforceFrame]) := by
        simpa [cappFrame, cforceFrame] using hrtcVal
      have hstepCont : smallEStepReln
          (env, toSmallSt s2, .val f, [cappFrame, cforceFrame])
          (env', toSmallSt s2, .exp e, [cforceFrame]) := by
        simp [smallEStepReln, smallEStep, smallContinue, smallApplication,
          getOpClass, cappFrame, cforceFrame, happ]
      have hprefix := Relation.ReflTransGen.tail hrtcVal' hstepCont
      have hih' : ∃ (env'' : SemEnv Value) (ev : ExpValExn)
          (cs : List SmallCtxt),
          Relation.ReflTransGen smallEStepReln
            (env', toSmallSt s2, .exp e, [])
            (env'', toSmallSt s', ev, cs) := by
        simpa [toSmallSt] using ihEval s' ⟨hr, rfl⟩
      rcases hih' with ⟨env2, ev2, cs2, hrtc2⟩
      have hlift := eStepAddCtxt (toSmallSt s2) env' (.exp e) []
        (toSmallSt s') env2 ev2 cs2 [cforceFrame] hrtc2
      exact ⟨env2, ev2, cs2 ++ [cforceFrame], hprefix.trans hlift⟩
  case appForceUpdateNone =>
      intro ck env op es vs s1 s2 f env' e s3 vs2 hlist hclass hthunk
        happ hclock heval hupdate ihList ihEval s' hprem
      cases hprem.1
  case appForceUpdateSome =>
      intro ck env op es vs s1 s2 f env' e s3 vs2 refs hlist hclass
        hthunk happ hclock heval hupdate ihList ihEval s' hprem
      cases hprem.1
  case appBad =>
      intro ck env op es vs s1 s2 hlist happ hclass1 hclass2 ihList
        s' hprem
      cases hprem.1
  case appErr =>
      intro ck env op es err s1 s2 hlist ihList s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hrL := errPairEqTimeout (α := Value) (β := List Value) hr
      have ihL := ihList s' ⟨hrL, rfl⟩
      rcases ihL with
        ⟨left, mid, right, sl, vs, env', ev, cs, hes, hleft, hrtcMid⟩
      cases left with
      | nil =>
          simp only [List.nil_append] at hes
          cases hleft
          let frame : SmallCtxt := ((.capp op [] () right), env)
          have hstep0 : smallEStepReln
              (env, toSmallSt s1, .exp (.app op es), [])
              (env, toSmallSt s1, .exp mid, [frame]) := by
            simp [smallEStepReln, smallEStep, hes, smallPush, frame]
          have hlift := eStepAddCtxt (toSmallSt s1) env (.exp mid) []
            (toSmallSt s') env' ev cs [frame] hrtcMid
          exact ⟨env', ev, cs ++ [frame],
            Relation.ReflTransGen.head hstep0 hlift⟩
      | cons hd tl =>
          simp only [List.cons_append] at hes
          have hstep0 : smallEStepReln
              (env, toSmallSt s1, .exp (.app op es), [])
              (env, toSmallSt s1, .exp hd,
                [((.capp op [] () (tl ++ [mid] ++ right)), env)]) := by
            simp [smallEStepReln, smallEStep, hes, smallPush]
          have hmid := eStepToAppMid tl mid right env (toSmallSt s1) hd
            sl vs op [] hleft
          have hmid' : Relation.ReflTransGen smallEStepReln
              (env, toSmallSt s1, .exp hd,
                [((.capp op [] () (tl ++ [mid] ++ right)), env)])
              (env, sl, .exp mid,
                [((.capp op vs.reverse () right), env)]) := by
            simpa only [List.append_nil] using hmid
          let frame : SmallCtxt := ((.capp op vs.reverse () right), env)
          have hlift := eStepAddCtxt sl env (.exp mid) []
            (toSmallSt s') env' ev cs [frame] hrtcMid
          have hfull := Relation.ReflTransGen.head hstep0
            (hmid'.trans hlift)
          exact ⟨env', ev, cs ++ [frame], hfull⟩
  case logExp =>
      intro ck env op e1 e2 v e' bv s1 s2 he1 hlog he2 ih_he1 ih_he2
        s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hsmallE := smallEvalOfClockedNonTimeout env s1 e1 s2
        (.val v) he1 (by simp)
      let frame : SmallCtxt := ((.clog op () e2), env)
      have hstep0 : smallEStepReln
          (env, toSmallSt s1, .exp (.log op e1 e2), [])
          (env, toSmallSt s1, .exp e1, [frame]) := by
        simp [smallEStepReln, smallEStep, smallPush, frame]
      have hstep1 : ∀ (envE : SemEnv Value),
          smallEStepReln (envE, toSmallSt s2, .val v, [frame])
            (env, toSmallSt s2, .exp e', []) := by
        intro envE
        simp [smallEStepReln, smallEStep, smallContinue, frame, hlog]
      have hpre := prefixSmallEvalThenNext env s1 s2
        (.log op e1 e2) e1 e' frame env v hstep0 hsmallE hstep1
      have hnext := ih_he2 s' ⟨hr, rfl⟩
      rcases hnext with ⟨env2, ev2, cs2, hrtc2⟩
      exact ⟨env2, ev2, cs2, hpre.trans hrtc2⟩
  case logVal =>
      intro ck env op e1 e2 v bv s1 s2 he1 hlog ih s' hprem
      cases hprem.1
  case logNone =>
      intro ck env op e1 e2 v s1 s2 he1 hlog ih s' hprem
      cases hprem.1
  case logErr =>
      intro ck env op e1 e2 err s0 s1 he1 ih s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have ihE := ih s' ⟨hr, rfl⟩
      let frame : SmallCtxt := ((.clog op () e2), env)
      have hstep : smallEStepReln
          (env, toSmallSt s0, .exp (.log op e1 e2), [])
          (env, toSmallSt s0, .exp e1, [frame]) := by
        simp [smallEStepReln, smallEStep, smallPush, frame]
      exact prefixChildFrame env s0 s' (.log op e1 e2) e1 frame hstep ihE
  case ifExp =>
      intro ck env e1 e2 e3 v e' bv s1 s2 he1 hif he2 ih_he1 ih_he2
        s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hsmallE := smallEvalOfClockedNonTimeout env s1 e1 s2
        (.val v) he1 (by simp)
      let frame : SmallCtxt := ((.cif () e2 e3), env)
      have hstep0 : smallEStepReln
          (env, toSmallSt s1, .exp (.if_ e1 e2 e3), [])
          (env, toSmallSt s1, .exp e1, [frame]) := by
        simp [smallEStepReln, smallEStep, smallPush, frame]
      have hstep1 : ∀ (envE : SemEnv Value),
          smallEStepReln (envE, toSmallSt s2, .val v, [frame])
            (env, toSmallSt s2, .exp e', []) := by
        intro envE
        simp [smallEStepReln, smallEStep, smallContinue, frame, hif]
      have hpre := prefixSmallEvalThenNext env s1 s2
        (.if_ e1 e2 e3) e1 e' frame env v hstep0 hsmallE hstep1
      have hnext := ih_he2 s' ⟨hr, rfl⟩
      rcases hnext with ⟨env2, ev2, cs2, hrtc2⟩
      exact ⟨env2, ev2, cs2, hpre.trans hrtc2⟩
  case ifNone =>
      intro ck env e1 e2 e3 v s1 s2 he1 hif ih s' hprem
      cases hprem.1
  case ifErr =>
      intro ck env e1 e2 e3 err s0 s1 he1 ih s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have ihE := ih s' ⟨hr, rfl⟩
      let frame : SmallCtxt := ((.cif () e2 e3), env)
      have hstep : smallEStepReln
          (env, toSmallSt s0, .exp (.if_ e1 e2 e3), [])
          (env, toSmallSt s0, .exp e1, [frame]) := by
        simp [smallEStepReln, smallEStep, smallPush, frame]
      exact prefixChildFrame env s0 s' (.if_ e1 e2 e3) e1 frame hstep ihE
  case matMatch =>
      intro ck env e pes v bv s1 s2 heval hmatch hcan ih_eval ih_match
        s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hsmallE := smallEvalOfClockedNonTimeout env s1 e s2
        (.val v) heval (by simp)
      simp only [smallEval] at hsmallE
      rcases hsmallE with ⟨envE, hrtcE⟩
      let checkFrame : SmallCtxt := ((.cmatCheck () pes bindExnV), env)
      let cmatFrame : SmallCtxt := ((.cmat () pes bindExnV), env)
      have hstep0 : smallEStepReln
          (env, toSmallSt s1, .exp (.mat e pes), [])
          (env, toSmallSt s1, .exp e, [checkFrame]) := by
        simp [smallEStepReln, smallEStep, smallPush, checkFrame]
      have hlift := eStepAddCtxt (toSmallSt s1) env (.exp e) []
        (toSmallSt s2) envE (.val v) [] [checkFrame] hrtcE
      have hrtc1 := Relation.ReflTransGen.head hstep0 hlift
      have hstepCheck : smallEStepReln
          (envE, toSmallSt s2, .val v, [checkFrame])
          (env, toSmallSt s2, .val v, [cmatFrame]) := by
        simp [smallEStepReln, smallEStep, smallContinue, checkFrame,
          cmatFrame, toSmallSt, hcan]
      have hrtc2 := Relation.ReflTransGen.tail hrtc1 hstepCheck
      have ihm := ih_match s' ⟨hr, rfl⟩
      have hcmat := eStepToMatchCmatAny env (toSmallSt s2) v pes
        (toSmallSt s') bindExnV ihm env
      rcases hcmat with ⟨ev, env', cs, hrtcM⟩
      exact ⟨env', ev, cs, hrtc2.trans hrtcM⟩
  case matErr =>
      intro ck env e pes err s0 s1 heval ih s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have ihE := ih s' ⟨hr, rfl⟩
      let frame : SmallCtxt := ((.cmatCheck () pes bindExnV), env)
      have hstep : smallEStepReln
          (env, toSmallSt s0, .exp (.mat e pes), [])
          (env, toSmallSt s0, .exp e, [frame]) := by
        simp [smallEStepReln, smallEStep, smallPush, frame]
      exact prefixChildFrame env s0 s' (.mat e pes) e frame hstep ihE
  case matNoMatch =>
      intro ck env e pes v s1 s2 heval hcan ih s' hprem
      cases hprem.1
  case letExp =>
      intro ck env n e1 e2 v bv s1 s2 he1 he2 ih_he1 ih_he2 s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hsmallE := smallEvalOfClockedNonTimeout env s1 e1 s2
        (.val v) he1 (by simp)
      let frame : SmallCtxt := ((.clet n () e2), env)
      let env2 : SemEnv Value := { env with v := nsOptBind n v env.v }
      have hstep0 : smallEStepReln
          (env, toSmallSt s1, .exp (.let_ n e1 e2), [])
          (env, toSmallSt s1, .exp e1, [frame]) := by
        simp [smallEStepReln, smallEStep, smallPush, frame]
      have hstep1 : ∀ (envE : SemEnv Value),
          smallEStepReln (envE, toSmallSt s2, .val v, [frame])
            (env2, toSmallSt s2, .exp e2, []) := by
        intro envE
        simp [smallEStepReln, smallEStep, smallContinue, frame, env2]
      have hpre := prefixSmallEvalThenNext env s1 s2
        (.let_ n e1 e2) e1 e2 frame env2 v hstep0 hsmallE hstep1
      have hnext := ih_he2 s' ⟨hr, rfl⟩
      rcases hnext with ⟨env3, ev3, cs3, hrtc3⟩
      exact ⟨env3, ev3, cs3, hpre.trans hrtc3⟩
  case letErr =>
      intro ck env n e1 e2 err s0 s1 he1 ih s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have ihE := ih s' ⟨hr, rfl⟩
      let frame : SmallCtxt := ((.clet n () e2), env)
      have hstep : smallEStepReln
          (env, toSmallSt s0, .exp (.let_ n e1 e2), [])
          (env, toSmallSt s0, .exp e1, [frame]) := by
        simp [smallEStepReln, smallEStep, smallPush, frame]
      exact prefixChildFrame env s0 s' (.let_ n e1 e2) e1 frame hstep ihE
  case nil =>
      intro ck env v err_v s s' hprem
      cases hprem.1
  case consMatch =>
      intro ck env env' v p pes e bv err_v s hdistinct hmatch heval
        ih s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have ihE := ih s' ⟨hr, rfl⟩
      rcases ihE with ⟨env'', ev, cs, hrtc⟩
      exact EStepToMatch.stepMatch hdistinct hmatch hrtc
  case consNoMatch =>
      intro ck env v p e pes bv s err_v hdistinct hmatch hrest ih
        s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have ihM := ih s' ⟨hr, rfl⟩
      exact EStepToMatch.stepNoMatch hdistinct hmatch ihM
  case consTypeError =>
      intro ck env v p e pes s err_v hmatch s' hprem
      cases hprem.1
  case consBadBindings =>
      intro ck env v p e pes s err_v hnot s' hprem
      cases hprem.1

private theorem bigExpToSmallExpTimeoutList {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
      (es : List AstHOL.Exp) (r : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r →
        ∀ (s' : State σ),
          r = (s', .err (.abort .timeoutError)) ∧ ck = true →
          ∃ (left : List AstHOL.Exp) (mid : AstHOL.Exp)
            (right : List AstHOL.Exp)
            (sl : Store Value × HolFfiState σ) (vs : List Value)
            (env' : SemEnv Value) (ev : ExpValExn) (cs : List SmallCtxt),
            es = left ++ [mid] ++ right ∧
            SmallEvalList env (toSmallSt s) left (sl, .val vs) ∧
            Relation.ReflTransGen smallEStepReln
              (env, sl, .exp mid, []) (env', toSmallSt s', ev, cs) := by
  intro ck env s es r h
  apply BigStepEvaluateList.rec
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun ck env s es r _ =>
      ∀ (s' : State σ),
        r = (s', .err (.abort .timeoutError)) ∧ ck = true →
        ∃ (left : List AstHOL.Exp) (mid : AstHOL.Exp)
          (right : List AstHOL.Exp)
          (sl : Store Value × HolFfiState σ) (vs : List Value)
          (env' : SemEnv Value) (ev : ExpValExn) (cs : List SmallCtxt),
          es = left ++ [mid] ++ right ∧
          SmallEvalList env (toSmallSt s) left (sl, .val vs) ∧
          Relation.ReflTransGen smallEStepReln
            (env, sl, .exp mid, []) (env', toSmallSt s', ev, cs))
    (motive_3 := fun _ _ _ _ _ _ _ _ => True)
  case t => exact h
  case nil =>
      intro ck env st s' hprem
      cases hprem.1
  case consVal =>
      intro ck env e es v vs s1 s2 s3 he hlist ihE ihL s' hprem
      cases hprem.1
  case consErr =>
      intro ck env e es err s1 s2 he ih s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hrE := errPairEqTimeout (α := List Value) (β := Value) hr
      have ihE := bigExpToSmallExpTimeoutExpr true env s1 e
        (s2, .err err) he s' ⟨hrE, rfl⟩
      rcases ihE with ⟨env', ev, cs, hrtc⟩
      refine ⟨[], e, es, toSmallSt s1, [], env', ev, cs, ?_, ?_, ?_⟩
      · simp
      · exact SmallEvalList.nil env (toSmallSt s1)
      · simpa using hrtc
  case consTailErr =>
      intro ck env e es v err s1 s2 s3 he hlist ihE ihL s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hsmallE := smallEvalOfClockedNonTimeout env s1 e s2
        (.val v) he (by simp)
      simp only [smallEval] at hsmallE
      rcases hsmallE with ⟨envE, hrtcE⟩
      have ihL' := ihL s' ⟨hr, rfl⟩
      rcases ihL' with
        ⟨left, mid, right, sl, vs, env', ev, cs, hes, hleft, hrtcMid⟩
      refine ⟨e :: left, mid, right, sl, v :: vs, env', ev, cs,
        ?_, ?_, ?_⟩
      · rw [hes]
        simp
      · exact SmallEvalList.consVal hrtcE hleft
      · exact hrtcMid
  all_goals
    intros
    trivial

private theorem bigExpToSmallExpTimeoutMatch {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r →
        ∀ (s' : State σ),
          r = (s', .err (.abort .timeoutError)) ∧ ck = true →
          EStepToMatch env (toSmallSt s) v pes (toSmallSt s') := by
  intro ck env s v pes err_v r h
  apply BigStepEvaluateMatch.rec
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun ck env s v pes err_v r _ =>
      ∀ (s' : State σ),
        r = (s', .err (.abort .timeoutError)) ∧ ck = true →
        EStepToMatch env (toSmallSt s) v pes (toSmallSt s'))
  case t => exact h
  case nil =>
      intros
      trivial
  case nil =>
      intro ck env v err_v st s' hprem
      cases hprem.1
  case consMatch =>
      intro ck env env' v p pes e bv err_v s hdistinct hmatch heval
        ih s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have ihE := bigExpToSmallExpTimeoutExpr true
        { env with v := nsAppend (alistToNs env') env.v } s e bv heval
        s' ⟨hr, rfl⟩
      rcases ihE with ⟨env'', ev, cs, hrtc⟩
      exact EStepToMatch.stepMatch hdistinct hmatch hrtc
  case consNoMatch =>
      intro ck env v p e pes bv s err_v hdistinct hmatch hrest ih
        s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      exact EStepToMatch.stepNoMatch hdistinct hmatch
        (ih s' ⟨hr, rfl⟩)
  case consTypeError =>
      intro ck env v p e pes s err_v hmatch s' hprem
      cases hprem.1
  case consBadBindings =>
      intro ck env v p e pes s err_v hnot s' hprem
      cases hprem.1
  all_goals
    intros
    trivial

/-- HOL `big_exp_to_small_exp_timeout_lemma`
    (`bigSmallEquivScript.sml:1707-1930`).
    Proof-length note: HOL's proof is 206 lines; this port is 748 lines with
    the private helpers counted (7 own lines and 741 helper lines, about 3.6x),
    because the mutual induction and each constructor's timeout decomposition
    are written out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "big_exp_to_small_exp_timeout_lemma" 1707]
theorem bigExpToSmallExpTimeoutLemma {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
        (r : State σ × Result Value Value),
      BigStepEvaluate ck env s e r →
        ∀ (s' : State σ),
          r = (s', .err (.abort .timeoutError)) ∧ ck = true →
          ∃ (env' : SemEnv Value) (ev : ExpValExn) (cs : List SmallCtxt),
            Relation.ReflTransGen smallEStepReln
              (env, toSmallSt s, .exp e, [])
              (env', toSmallSt s', ev, cs)) ∧
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
        (es : List AstHOL.Exp) (r : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r →
        ∀ (s' : State σ),
          r = (s', .err (.abort .timeoutError)) ∧ ck = true →
          ∃ (left : List AstHOL.Exp) (mid : AstHOL.Exp)
            (right : List AstHOL.Exp)
            (sl : Store Value × HolFfiState σ) (vs : List Value)
            (env' : SemEnv Value) (ev : ExpValExn) (cs : List SmallCtxt),
            es = left ++ [mid] ++ right ∧
            SmallEvalList env (toSmallSt s) left (sl, .val vs) ∧
            Relation.ReflTransGen smallEStepReln
              (env, sl, .exp mid, []) (env', toSmallSt s', ev, cs)) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r →
        ∀ (s' : State σ),
          r = (s', .err (.abort .timeoutError)) ∧ ck = true →
          EStepToMatch env (toSmallSt s) v pes (toSmallSt s') := by
  refine ⟨?_, ?_, ?_⟩
  · intro ck env s e r h
    exact bigExpToSmallExpTimeoutExpr ck env s e r h
  · intro ck env s es r h
    exact bigExpToSmallExpTimeoutList ck env s es r h
  · intro ck env s v pes err_v r h
    exact bigExpToSmallExpTimeoutMatch ck env s v pes err_v r h

/-- HOL `big_exp_to_small_exp_timeout`
    (`bigSmallEquivScript.sml:1932-1941`). The HOL theorem is derived from the
    lemma by a rewrite, so no proof-length ratio applies. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "big_exp_to_small_exp_timeout" 1932]
theorem bigExpToSmallExpTimeout {σ : Type} :
    ∀ (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
      (s' : State σ),
      BigStepEvaluate true env s e (s', .err (.abort .timeoutError)) →
        ∃ (env' : SemEnv Value) (ev : ExpValExn) (cs : List SmallCtxt),
          Relation.ReflTransGen smallEStepReln
            (env, toSmallSt s, .exp e, [])
            (env', toSmallSt s', ev, cs) := by
  intro env s e s' h
  exact (bigExpToSmallExpTimeoutLemma (σ := σ)).1 true env s e
    (s', .err (.abort .timeoutError)) h s' ⟨rfl, rfl⟩


private theorem smallEvalDecOfClockedTrue {σ : Type} (env : SemEnv Value)
    (s : State σ) (d : Dec) (s' : State σ)
    (r : Result (SemEnv Value) Value) (c : Nat)
    (h : BigStepEvaluateDec true env s d (s', r))
    (hne : r ≠ .err (.abort .timeoutError)) :
    smallEvalDec env ({ s with clock := c }, .decl d, [])
      ({ s' with clock := c }, r) := by
  have hfalse := (evaluateDecsClockedToUnclockedLemma (σ := σ)).1 true env s d
    (s', r) h ⟨rfl, hne⟩ c
  exact (bigDecToSmallDec (σ := σ)).1 false env { s with clock := c } d
    ({ s' with clock := c }, r) hfalse (by simp)

private theorem smallEvalDecsOfClockedTrue {σ : Type} (env : SemEnv Value)
    (s : State σ) (ds : List Dec) (s' : State σ)
    (r : Result (SemEnv Value) Value) (c : Nat)
    (h : BigStepEvaluateDecs true env s ds (s', r))
    (hne : r ≠ .err (.abort .timeoutError)) :
    SmallEvalDecs env ({ s with clock := c }) ds
      ({ s' with clock := c }, r) := by
  have hfalse := (evaluateDecsClockedToUnclockedLemma (σ := σ)).2 true env s ds
    (s', r) h ⟨rfl, hne⟩ c
  exact (bigDecToSmallDec (σ := σ)).2 false env { s with clock := c } ds
    ({ s' with clock := c }, r) hfalse (by simp)

private theorem combineDecResultEqTimeout (env : SemEnv Value)
    (r : Result (SemEnv Value) Value)
    (h : combineDecResult env r = .err (.abort .timeoutError)) :
    r = .err (.abort .timeoutError) := by
  cases r with
  | val _ => simp [combineDecResult] at h
  | err e => simpa [combineDecResult] using h

private theorem bigDecToSmallDecTimeoutDec {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (d : Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env s d r →
        ∀ (s' : State σ),
          r = (s', .err (.abort .timeoutError)) ∧ ck = true →
          ∃ (dev : DeclEval) (dcs : DeclCtxt),
            Relation.ReflTransGen (smallDeclStepReln env)
              ({ s with clock := s'.clock }, .decl d, [])
              (s', dev, dcs) := by
  intro ck env s d r h
  apply BigStepEvaluateDec.rec
    (motive_1 := fun env st d res (_ : BigStepEvaluateDec ck env st d res) =>
      ∀ (s' : State σ),
        res = (s', .err (.abort .timeoutError)) ∧ ck = true →
        ∃ (dev : DeclEval) (dcs : DeclCtxt),
          Relation.ReflTransGen (smallDeclStepReln env)
            ({ st with clock := s'.clock }, .decl d, [])
            (s', dev, dcs))
    (motive_2 := fun env st ds res (_ : BigStepEvaluateDecs ck env st ds res) =>
      ∀ (s' : State σ),
        res = (s', .err (.abort .timeoutError)) ∧ ck = true →
        ∃ (left : List Dec) (mid : Dec) (right : List Dec)
          (sl : State σ) (envl : SemEnv Value) (dev : DeclEval)
          (dcs : DeclCtxt),
          ds = left ++ [mid] ++ right ∧
          SmallEvalDecs env { st with clock := s'.clock } left
            ({ sl with clock := s'.clock }, .val envl) ∧
          Relation.ReflTransGen (smallDeclStepReln (extendDecEnv envl env))
            ({ sl with clock := s'.clock }, .decl mid, []) (s', dev, dcs))
  case t => exact h
  case dletMatch =>
      intro env p e v env' s1 s2 locs heval hdistinct hevery hmatch
        s' hprem
      cases hprem.1
  case dletNoMatch =>
      intro env p e v s1 s2 locs heval hdistinct hevery hmatch s' hprem
      cases hprem.1
  case dletTypeError =>
      intro env p e v s1 s2 locs heval hdistinct hevery hmatch s' hprem
      cases hprem.1
  case dletBadBindings =>
      intro env p e s locs hbad s' hprem
      cases hprem.1
  case dletErr =>
      intro env p e err s0 s1 locs heval hdistinct hevery s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hs : s1 = s' := congrArg Prod.fst hr
      have hsnd : (.err err : Result (SemEnv Value) Value) =
          .err (.abort .timeoutError) := congrArg Prod.snd hr
      have herr : err = .abort .timeoutError := by
        injection hsnd with h1
      rw [hs, herr] at heval
      have hrtcE := bigExpToSmallExpTimeout env s0 e s' heval
      rcases hrtcE with ⟨env', ev, cs, hrtcE⟩
      let st0 : State σ := { s0 with clock := s'.clock }
      have hstep0 : smallDeclStepReln env
          (st0, .decl (.dlet locs p e), [])
          (st0, .expVal env (.exp e) [] locs p, []) := by
        simp [smallDeclStepReln, smallDeclStep, hdistinct, hevery,
          collapseEnv, st0]
      have hdecl := eStepRelnDeclStepReln env (toSmallSt s0) (.exp e) []
        env' (toSmallSt s') ev cs env st0 locs p [] hrtcE
      have hdec' : Relation.ReflTransGen (smallDeclStepReln env)
          ({ st0 with refs := st0.refs, ffi := st0.ffi },
            .expVal env (.exp e) [] locs p, [])
          ({ st0 with refs := s'.refs, ffi := s'.ffi },
            .expVal env' ev cs locs p, []) := by
        simpa [toSmallSt] using hdecl
      rw [stateSelfRefsFfi st0] at hdec'
      have hstate : ({ st0 with refs := s'.refs, ffi := s'.ffi } :
          State σ) = s' := by
        have hst := bigEvaluateTimeoutStateEq env s0 s' e heval
        simpa [st0] using hst
      rw [hstate] at hdec'
      refine ⟨.expVal env' ev cs locs p, [], ?_⟩
      exact Relation.ReflTransGen.head hstep0 hdec'
  case dletrecOk =>
      intro env funs s locs hdistinct hevery s' hprem
      cases hprem.1
  case dletrecBad =>
      intro env funs s locs hbad s' hprem
      cases hprem.1
  case dtypeOk =>
      intro env tds s locs hcheck s' hprem
      cases hprem.1
  case dtypeBad =>
      intro env tds s locs hcheck s' hprem
      cases hprem.1
  case denvSome =>
      intro env st x es' n hdecl s' hprem
      cases hprem.1
  case denvNone =>
      intro env st n hdecl s' hprem
      cases hprem.1
  case dtabbrev =>
      intro env tvs tn t s locs s' hprem
      cases hprem.1
  case dexn =>
      intro env cn ts s locs s' hprem
      cases hprem.1
  case dmodVal =>
      intro s1 s2 env ds mn newEnv hdecs ih s' hprem
      cases hprem.1
  case dmodErr =>
      intro s1 s2 env ds mn err hdecs ih s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have ihL := ih s' ⟨hr, rfl⟩
      rcases ihL with
        ⟨left, mid, right, sl, envl, dev, dcs, hes, hleft, hrtcMid⟩
      let st0 : State σ := { s1 with clock := s'.clock }
      have hstep0 : smallDeclStepReln env
          (st0, .decl (.dmod mn ds), [])
          (st0, .env emptyDecEnv, [.cdmod mn emptyDecEnv ds]) := by
        simp [smallDeclStepReln, smallDeclStep, st0]
      have henv : env =
          extendDecEnv (extendDecEnv emptyDecEnv emptyDecEnv) env := by
        simp [extendDecEnvEmptyDecEnv]
      have hpre := declStepToDmod left mid right env st0
        ({ sl with clock := s'.clock }) envl emptyDecEnv emptyDecEnv env mn
        ⟨by simpa [st0] using hleft, henv⟩
      have hpre' : Relation.ReflTransGen (smallDeclStepReln env)
          (st0, .env emptyDecEnv, [.cdmod mn emptyDecEnv ds])
          ({ sl with clock := s'.clock }, .decl mid,
            [.cdmod mn envl right]) := by
        simpa [hes, extendDecEnvEmptyDecEnv] using hpre
      let extra : DeclCtxt := [.cdmod mn envl right]
      have hcol : collapseEnv env extra = extendDecEnv envl env := by
        simp [extra, collapseEnv]
      have hrtcMid' : Relation.ReflTransGen
          (smallDeclStepReln (collapseEnv env extra))
          ({ sl with clock := s'.clock }, .decl mid, []) (s', dev, dcs) := by
        simpa [hcol] using hrtcMid
      have hrtcWeak := rtcDeclStepRelnCtxtWeaken env extra
        ({ sl with clock := s'.clock }) (.decl mid) [] s' dev dcs hrtcMid'
      exact ⟨dev, dcs ++ extra,
        Relation.ReflTransGen.head hstep0 (hpre'.trans hrtcWeak)⟩
  case dlocalOk =>
      intro s1 s2 env lds ds newEnv r hlds hds ihlds ihds s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have ihL := ihds s' ⟨hr, rfl⟩
      rcases ihL with
        ⟨left, mid, right, sl, envl, dev, dcs, hes, hleftTail, hrtcMid⟩
      let st0 : State σ := { s1 with clock := s'.clock }
      let st2 : State σ := { s2 with clock := s'.clock }
      let slc : State σ := { sl with clock := s'.clock }
      have hstep0 : smallDeclStepReln env
          (st0, .decl (.dlocal lds ds), [])
          (st0, .env emptyDecEnv, [.cdlocalL emptyDecEnv lds ds]) := by
        simp [smallDeclStepReln, smallDeclStep, st0]
      have hsmallLds : SmallEvalDecs env st0 lds (st2, .val newEnv) := by
        simpa [st0, st2] using smallEvalDecsOfClockedTrue env s1 lds s2
          (.val newEnv) s'.clock hlds (by simp)
      have henv0 : env =
          extendDecEnv (extendDecEnv emptyDecEnv emptyDecEnv) env := by
        simp [extendDecEnvEmptyDecEnv]
      have hrtcL := smallEvalDecsRvalDlocalLemma1 env st0 lds st2 newEnv
        emptyDecEnv emptyDecEnv env ds ⟨hsmallLds, henv0⟩
      have hrtcL' : Relation.ReflTransGen (smallDeclStepReln env)
          (st0, .env emptyDecEnv, [.cdlocalL emptyDecEnv lds ds])
          (st2, .env emptyDecEnv, [.cdlocalG newEnv emptyDecEnv ds]) := by
        simpa [extendDecEnvEmptyDecEnv] using hrtcL
      have henvTail : extendDecEnv newEnv env =
          extendDecEnv (extendDecEnv (extendDecEnv emptyDecEnv emptyDecEnv)
            newEnv) env := by
        simp [extendDecEnvEmptyDecEnv]
      have hrtcGlobal := declStepToDlocalGlobal left mid right
        (extendDecEnv newEnv env) st2 slc envl emptyDecEnv emptyDecEnv
        newEnv env ⟨hleftTail, henvTail⟩
      have hrtcGlobal' : Relation.ReflTransGen (smallDeclStepReln env)
          (st2, .env emptyDecEnv, [.cdlocalG newEnv emptyDecEnv ds])
          (slc, .decl mid, [.cdlocalG newEnv envl right]) := by
        have hg := hrtcGlobal
        simpa [hes, extendDecEnvEmptyDecEnv] using hg
      let extra : DeclCtxt := [.cdlocalG newEnv envl right]
      have hcol : collapseEnv env extra =
          extendDecEnv envl (extendDecEnv newEnv env) := by
        rw [show collapseEnv env extra =
            extendDecEnv (extendDecEnv envl newEnv) env by
          simp [extra, collapseEnv]]
        exact (Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc
          envl newEnv env).symm
      have hrtcMid' : Relation.ReflTransGen
          (smallDeclStepReln (collapseEnv env extra))
          (slc, .decl mid, []) (s', dev, dcs) := by
        simpa [hcol] using hrtcMid
      have hrtcWeak := rtcDeclStepRelnCtxtWeaken env extra
        slc (.decl mid) [] s' dev dcs hrtcMid'
      have hfull := Relation.ReflTransGen.head hstep0
        (((hrtcL'.trans hrtcGlobal').trans hrtcWeak))
      exact ⟨dev, dcs ++ extra, hfull⟩
  case dlocalErr =>
      intro s1 s2 env lds ds err hlds ihlds s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have ihL := ihlds s' ⟨hr, rfl⟩
      rcases ihL with
        ⟨left, mid, right, sl, envl, dev, dcs, hes, hleft, hrtcMid⟩
      let st0 : State σ := { s1 with clock := s'.clock }
      let slc : State σ := { sl with clock := s'.clock }
      have hstep0 : smallDeclStepReln env
          (st0, .decl (.dlocal lds ds), [])
          (st0, .env emptyDecEnv, [.cdlocalL emptyDecEnv lds ds]) := by
        simp [smallDeclStepReln, smallDeclStep, st0]
      have henv : env =
          extendDecEnv (extendDecEnv emptyDecEnv emptyDecEnv) env := by
        simp [extendDecEnvEmptyDecEnv]
      have hpre := declStepToDlocalLocal left mid right env st0 slc envl
        emptyDecEnv emptyDecEnv env ds ⟨by simpa [st0] using hleft, henv⟩
      have hpre' : Relation.ReflTransGen (smallDeclStepReln env)
          (st0, .env emptyDecEnv, [.cdlocalL emptyDecEnv lds ds])
          (slc, .decl mid, [.cdlocalL envl right ds]) := by
        have hp := hpre
        simpa [hes, extendDecEnvEmptyDecEnv] using hp
      let extra : DeclCtxt := [.cdlocalL envl right ds]
      have hcol : collapseEnv env extra = extendDecEnv envl env := by
        simp [extra, collapseEnv]
      have hrtcMid' : Relation.ReflTransGen
          (smallDeclStepReln (collapseEnv env extra))
          (slc, .decl mid, []) (s', dev, dcs) := by
        simpa [hcol] using hrtcMid
      have hrtcWeak := rtcDeclStepRelnCtxtWeaken env extra
        slc (.decl mid) [] s' dev dcs hrtcMid'
      exact ⟨dev, dcs ++ extra,
        Relation.ReflTransGen.head hstep0 (hpre'.trans hrtcWeak)⟩
  case nil =>
      intro env st s' hprem
      cases hprem.1
  case consErr =>
      intro s1 s2 env d ds err hdec ih s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have ihD := ih s' ⟨hr, rfl⟩
      rcases ihD with ⟨dev, dcs, hrtc⟩
      refine ⟨[], d, ds, s1, emptyDecEnv, dev, dcs, ?_, ?_, ?_⟩
      · simp
      · exact SmallEvalDecs.nil env { s1 with clock := s'.clock }
      · simpa [extendDecEnvEmptyDecEnv] using hrtc
  case consVal =>
      intro s1 s2 s3 env d ds newEnv r hdec hdecs ihdec ihdecs s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hs3 : s3 = s' := congrArg Prod.fst hr
      have hcomb : combineDecResult newEnv r =
          .err (.abort .timeoutError) := congrArg Prod.snd hr
      have hrRes : r = .err (.abort .timeoutError) :=
        combineDecResultEqTimeout newEnv r hcomb
      have hr3 : (s3, r) = (s', .err (.abort .timeoutError)) := by
        rw [hs3, hrRes]
      have ihL := ihdecs s' ⟨hr3, rfl⟩
      rcases ihL with
        ⟨left, mid, right, sl, envl, dev, dcs, hes, hleftTail, hrtcMid⟩
      have hdecSmall := smallEvalDecOfClockedTrue env s1 d s2
        (.val newEnv) s'.clock hdec (by simp)
      have hleftFull : SmallEvalDecs env { s1 with clock := s'.clock }
          (d :: left) ({ sl with clock := s'.clock },
            .val (extendDecEnv envl newEnv)) :=
        SmallEvalDecs.consVal hdecSmall hleftTail
      have hrtcMid' : Relation.ReflTransGen
          (smallDeclStepReln (extendDecEnv (extendDecEnv envl newEnv) env))
          ({ sl with clock := s'.clock }, .decl mid, []) (s', dev, dcs) := by
        simpa only [Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc
          envl newEnv env] using hrtcMid
      refine ⟨d :: left, mid, right, sl, extendDecEnv envl newEnv,
        dev, dcs, ?_, ?_, ?_⟩
      · rw [hes]
        simp
      · exact hleftFull
      · exact hrtcMid'

private theorem bigDecToSmallDecTimeoutDecs {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (ds : List Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env s ds r →
        ∀ (s' : State σ),
          r = (s', .err (.abort .timeoutError)) ∧ ck = true →
          ∃ (left : List Dec) (mid : Dec) (right : List Dec)
            (sl : State σ) (envl : SemEnv Value) (dev : DeclEval)
            (dcs : DeclCtxt),
            ds = left ++ [mid] ++ right ∧
            SmallEvalDecs env { s with clock := s'.clock } left
              ({ sl with clock := s'.clock }, .val envl) ∧
            Relation.ReflTransGen
              (smallDeclStepReln (extendDecEnv envl env))
              ({ sl with clock := s'.clock }, .decl mid, []) (s', dev, dcs) := by
  intro ck env s ds r h
  apply BigStepEvaluateDecs.rec
    (motive_1 := fun env st d res (_ : BigStepEvaluateDec ck env st d res) =>
      True)
    (motive_2 := fun env st ds res (_ : BigStepEvaluateDecs ck env st ds res) =>
      ∀ (s' : State σ),
        res = (s', .err (.abort .timeoutError)) ∧ ck = true →
        ∃ (left : List Dec) (mid : Dec) (right : List Dec)
          (sl : State σ) (envl : SemEnv Value) (dev : DeclEval)
          (dcs : DeclCtxt),
          ds = left ++ [mid] ++ right ∧
          SmallEvalDecs env { st with clock := s'.clock } left
            ({ sl with clock := s'.clock }, .val envl) ∧
          Relation.ReflTransGen (smallDeclStepReln (extendDecEnv envl env))
            ({ sl with clock := s'.clock }, .decl mid, []) (s', dev, dcs))
  case t => exact h
  case nil =>
      intro env st s' hprem
      cases hprem.1
  case consErr =>
      intro s1 s2 env d ds err hdec ih s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have ihD := bigDecToSmallDecTimeoutDec true env s1 d
        (s2, .err err) hdec s' ⟨hr, rfl⟩
      rcases ihD with ⟨dev, dcs, hrtc⟩
      refine ⟨[], d, ds, s1, emptyDecEnv, dev, dcs, ?_, ?_, ?_⟩
      · simp
      · exact SmallEvalDecs.nil env { s1 with clock := s'.clock }
      · simpa [extendDecEnvEmptyDecEnv] using hrtc
  case consVal =>
      intro s1 s2 s3 env d ds newEnv r hdec hdecs ihdec ihdecs s' hprem
      obtain ⟨hr, hck⟩ := hprem
      subst ck
      have hs3 : s3 = s' := congrArg Prod.fst hr
      have hcomb : combineDecResult newEnv r =
          .err (.abort .timeoutError) := congrArg Prod.snd hr
      have hrRes : r = .err (.abort .timeoutError) :=
        combineDecResultEqTimeout newEnv r hcomb
      have hr3 : (s3, r) = (s', .err (.abort .timeoutError)) := by
        rw [hs3, hrRes]
      have ihL := ihdecs s' ⟨hr3, rfl⟩
      rcases ihL with
        ⟨left, mid, right, sl, envl, dev, dcs, hes, hleftTail, hrtcMid⟩
      have hdecSmall := smallEvalDecOfClockedTrue env s1 d s2
        (.val newEnv) s'.clock hdec (by simp)
      have hleftFull : SmallEvalDecs env { s1 with clock := s'.clock }
          (d :: left) ({ sl with clock := s'.clock },
            .val (extendDecEnv envl newEnv)) :=
        SmallEvalDecs.consVal hdecSmall hleftTail
      have hrtcMid' : Relation.ReflTransGen
          (smallDeclStepReln (extendDecEnv (extendDecEnv envl newEnv) env))
          ({ sl with clock := s'.clock }, .decl mid, []) (s', dev, dcs) := by
        simpa only [Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc
          envl newEnv env] using hrtcMid
      refine ⟨d :: left, mid, right, sl, extendDecEnv envl newEnv,
        dev, dcs, ?_, ?_, ?_⟩
      · rw [hes]
        simp
      · exact hleftFull
      · exact hrtcMid'
  all_goals
    intros
    trivial

/-- HOL `big_dec_to_small_dec_timeout_lemma`
    (`bigSmallEquivScript.sml:1943-2039`).
    Proof-length note: HOL's proof is 79 lines; this port is 349 lines with the
    private helpers counted (5 own lines and 344 helper lines, about 4.4x),
    because the mutual declaration induction, each declaration constructor,
    and the list cases are written out explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "big_dec_to_small_dec_timeout_lemma" 1943]
theorem bigDecToSmallDecTimeoutLemma {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (d : Dec)
        (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env s d r →
        ∀ (s' : State σ),
          r = (s', .err (.abort .timeoutError)) ∧ ck = true →
          ∃ (dev : DeclEval) (dcs : DeclCtxt),
            Relation.ReflTransGen (smallDeclStepReln env)
              ({ s with clock := s'.clock }, .decl d, [])
              (s', dev, dcs)) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (ds : List Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env s ds r →
        ∀ (s' : State σ),
          r = (s', .err (.abort .timeoutError)) ∧ ck = true →
          ∃ (left : List Dec) (mid : Dec) (right : List Dec)
            (sl : State σ) (envl : SemEnv Value) (dev : DeclEval)
            (dcs : DeclCtxt),
            ds = left ++ [mid] ++ right ∧
            SmallEvalDecs env { s with clock := s'.clock } left
              ({ sl with clock := s'.clock }, .val envl) ∧
            Relation.ReflTransGen
              (smallDeclStepReln (extendDecEnv envl env))
              ({ sl with clock := s'.clock }, .decl mid, []) (s', dev, dcs) := by
  refine ⟨?_, ?_⟩
  · intro ck env s d r h
    exact bigDecToSmallDecTimeoutDec ck env s d r h
  · intro ck env s ds r h
    exact bigDecToSmallDecTimeoutDecs ck env s ds r h

/-- HOL `big_dec_to_small_dec_timeout`
    (`bigSmallEquivScript.sml:2041-2049`). The HOL theorem is derived from the
    lemma by a rewrite, so no proof-length ratio applies. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "big_dec_to_small_dec_timeout" 2041]
theorem bigDecToSmallDecTimeout {σ : Type} :
    ∀ (env : SemEnv Value) (s : State σ) (d : Dec) (s' : State σ),
      BigStepEvaluateDec true env s d (s', .err (.abort .timeoutError)) →
        ∃ (dev : DeclEval) (dcs : DeclCtxt),
          Relation.ReflTransGen (smallDeclStepReln env)
            ({ s with clock := s'.clock }, .decl d, []) (s', dev, dcs) := by
  intro env s d s' h
  exact (bigDecToSmallDecTimeoutLemma (σ := σ)).1 true env s d
    (s', .err (.abort .timeoutError)) h s' ⟨rfl, rfl⟩

/-- HOL `big_decs_to_small_decs_timeout`
    (`bigSmallEquivScript.sml:2051-2066`).
    Proof-length note: HOL's proof is 8 lines; this port is 44 lines (about
    5.5x), because Lean spells out the local-context opening steps, the context
    weakening, and the state clock equalities explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "big_decs_to_small_decs_timeout" 2051]
theorem bigDecsToSmallDecsTimeout {σ : Type} :
    ∀ (env : SemEnv Value) (s : State σ) (ds : List Dec) (s' : State σ),
      BigStepEvaluateDecs true env s ds (s', .err (.abort .timeoutError)) →
        ∃ (dev : DeclEval) (dcs : DeclCtxt),
          Relation.ReflTransGen (smallDeclStepReln env)
            ({ s with clock := s'.clock }, .decl (.dlocal [] ds), [])
            (s', dev, dcs) := by
  intro env s ds s' h
  have hL := (bigDecToSmallDecTimeoutLemma (σ := σ)).2 true env s ds
    (s', .err (.abort .timeoutError)) h s' ⟨rfl, rfl⟩
  rcases hL with
    ⟨left, mid, right, sl, envl, dev, dcs, hes, hleft, hrtcMid⟩
  let st0 : State σ := { s with clock := s'.clock }
  let slc : State σ := { sl with clock := s'.clock }
  have hstep1 : smallDeclStepReln env
      (st0, .decl (.dlocal [] ds), [])
      (st0, .env emptyDecEnv, [.cdlocalL emptyDecEnv [] ds]) := by
    simp [smallDeclStepReln, smallDeclStep, st0]
  have hstep2 : smallDeclStepReln env
      (st0, .env emptyDecEnv, [.cdlocalL emptyDecEnv [] ds])
      (st0, .env emptyDecEnv, [.cdlocalG emptyDecEnv emptyDecEnv ds]) := by
    simp [smallDeclStepReln, smallDeclStep, smallDeclContinue,
      extendDecEnvEmptyDecEnv]
  have hrtcGlobal := declStepToDlocalGlobal left mid right env st0 slc
    envl emptyDecEnv emptyDecEnv emptyDecEnv env
    ⟨by
      have hh : SmallEvalDecs env st0 left (slc, .val envl) := by
        simpa [st0, slc] using hleft
      exact hh, by simp [extendDecEnvEmptyDecEnv]⟩
  have hrtcGlobal' : Relation.ReflTransGen (smallDeclStepReln env)
      (st0, .env emptyDecEnv,
        [.cdlocalG emptyDecEnv emptyDecEnv (left ++ [mid] ++ right)])
      (slc, .decl mid, [.cdlocalG emptyDecEnv envl right]) := by
    simpa [extendDecEnvEmptyDecEnv] using hrtcGlobal
  let extra : DeclCtxt := [.cdlocalG emptyDecEnv envl right]
  have hcol : collapseEnv env extra = extendDecEnv envl env := by
    simp [extra, collapseEnv, extendDecEnvEmptyDecEnv]
  have hrtcMid' : Relation.ReflTransGen
      (smallDeclStepReln (collapseEnv env extra))
      (slc, .decl mid, []) (s', dev, dcs) := by
    simpa [hcol] using hrtcMid
  have hrtcWeak := rtcDeclStepRelnCtxtWeaken env extra
    slc (.decl mid) [] s' dev dcs hrtcMid'
  have hrtcToMid : Relation.ReflTransGen (smallDeclStepReln env)
      (st0, .env emptyDecEnv, [.cdlocalG emptyDecEnv emptyDecEnv ds])
      (slc, .decl mid, [.cdlocalG emptyDecEnv envl right]) := by
    have hg := hrtcGlobal'
    simpa [hes] using hg
  have hprefix := Relation.ReflTransGen.head hstep1
    (Relation.ReflTransGen.head hstep2 (hrtcToMid.trans hrtcWeak))
  exact ⟨dev, dcs ++ extra, hprefix⟩

end Flapjack.AltSemantics
