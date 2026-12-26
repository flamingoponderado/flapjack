module

public import Flapjack.AltSemantics.BigStepProps
public import Flapjack.SemanticPrimitivesHOL.ApplyProps
public import Flapjack.AstHOL.GeneratedSize
public import Flapjack.Misc.Pair
import Flapjack.SemanticPrimitivesProps.Declarations
import Flapjack.AltSemantics.Determ
import Flapjack.EvaluateHOL.Measure
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-!
# `bigClockScript`: clocked big-step semantics properties

Counterpart of `cakeml/semantics/alt_semantics/proofs/bigClockScript.sml`.
The routine-constructor `close_cases`/`grind` pattern closes only the direct
cases here and cannot synthesize the intermediate clock witnesses, so the
explicit case macros are retained.
-/

namespace Flapjack.AltSemantics

open Flapjack AstHOL SemanticPrimitivesHOL NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

private theorem bigStepEvaluateUnclockedUnchanged {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
      (r1 : State σ × Result Value Value),
      BigStepEvaluate ck env s e r1 →
        ck = false →
          r1.2 ≠ .err (.abort .timeoutError) ∧ s.clock = r1.1.clock := by
  intro ck env s e r1 h
  apply BigStepEvaluate.rec
    (motive_1 := fun ck env s e r1 _ =>
      ck = false →
        r1.2 ≠ .err (.abort .timeoutError) ∧ s.clock = r1.1.clock)
    (motive_2 := fun ck env s es r1 _ =>
      ck = false →
        r1.2 ≠ .err (.abort .timeoutError) ∧ s.clock = r1.1.clock)
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ck = false →
        r1.2 ≠ .err (.abort .timeoutError) ∧ s.clock = r1.1.clock)
  all_goals
    intros
    try grind [doApp_not_timeout]
  case t => exact h

private theorem bigStepEvaluateListUnclockedUnchanged {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
      (es : List AstHOL.Exp) (r1 : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r1 →
        ck = false →
          r1.2 ≠ .err (.abort .timeoutError) ∧ s.clock = r1.1.clock := by
  intro ck env s es r1 h
  apply BigStepEvaluateList.rec
    (motive_1 := fun ck env s e r1 _ =>
      ck = false →
        r1.2 ≠ .err (.abort .timeoutError) ∧ s.clock = r1.1.clock)
    (motive_2 := fun ck env s es r1 _ =>
      ck = false →
        r1.2 ≠ .err (.abort .timeoutError) ∧ s.clock = r1.1.clock)
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ck = false →
        r1.2 ≠ .err (.abort .timeoutError) ∧ s.clock = r1.1.clock)
  all_goals
    intros
    try grind [doApp_not_timeout]
  case t => exact h

private theorem bigStepEvaluateMatchUnclockedUnchanged {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r1 : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r1 →
        ck = false →
          r1.2 ≠ .err (.abort .timeoutError) ∧ s.clock = r1.1.clock := by
  intro ck env s v pes err_v r1 h
  apply BigStepEvaluateMatch.rec
    (motive_1 := fun ck env s e r1 _ =>
      ck = false →
        r1.2 ≠ .err (.abort .timeoutError) ∧ s.clock = r1.1.clock)
    (motive_2 := fun ck env s es r1 _ =>
      ck = false →
        r1.2 ≠ .err (.abort .timeoutError) ∧ s.clock = r1.1.clock)
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ck = false →
        r1.2 ≠ .err (.abort .timeoutError) ∧ s.clock = r1.1.clock)
  all_goals
    intros
    try grind [doApp_not_timeout]
  case t => exact h

/-- HOL `big_unclocked_unchanged` (`bigClockScript.sml:19-37`, `[local]`).
    Proof-length note: HOL's proof is 3 lines; this port is about 16x that with
    the three private `bigStepEvaluateUnclockedUnchanged`,
    `bigStepEvaluateListUnclockedUnchanged` and
    `bigStepEvaluateMatchUnclockedUnchanged` helpers counted (3 own lines),
    because each mutual relation's constructor cases are discharged separately. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "big_unclocked_unchanged" 19]
theorem bigUnclockedUnchanged {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
        (r1 : State σ × Result Value Value),
      BigStepEvaluate ck env s e r1 →
        ck = false →
          r1.2 ≠ .err (.abort .timeoutError) ∧ s.clock = r1.1.clock) ∧
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
        (es : List AstHOL.Exp) (r1 : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r1 →
        ck = false →
          r1.2 ≠ .err (.abort .timeoutError) ∧ s.clock = r1.1.clock) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r1 : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r1 →
        ck = false →
          r1.2 ≠ .err (.abort .timeoutError) ∧ s.clock = r1.1.clock :=
  ⟨bigStepEvaluateUnclockedUnchanged,
    bigStepEvaluateListUnclockedUnchanged,
    bigStepEvaluateMatchUnclockedUnchanged⟩

/-- HOL `lemma` (`bigClockScript.sml:44-49`, `[local]`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "lemma" 44]
theorem stateUpdateClockRefsFfi {σ τ : Type} (s : State σ) (c : Nat)
    (r : Store Value) (io : HolFfiState τ) :
    ({ clock := ({ s with clock := c } : State σ).clock,
        refs := r, ffi := io,
        nextTypeStamp := ({ s with clock := c } : State σ).nextTypeStamp,
        nextExnStamp := ({ s with clock := c } : State σ).nextExnStamp,
        evalState := ({ s with clock := c } : State σ).evalState } : State τ) =
      { clock := c, refs := r, ffi := io,
        nextTypeStamp := s.nextTypeStamp, nextExnStamp := s.nextExnStamp,
        evalState := s.evalState } := by
  rfl

/-- HOL `with_clock_refs` (`bigClockScript.sml:51-55`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "with_clock_refs" 51]
theorem withClockRefs {σ : Type} (ck : Nat) (s : State σ) :
    ({ s with clock := ck } : State σ).refs = s.refs := by
  rfl

local macro "bigClockIgnoreCases" : tactic => `(tactic| (
  case lit =>
    intro ck env l s count hne
    exact BigStepEvaluate.lit false env l { s with clock := count }
  case raiseRval =>
    intro ck env e s1 s2 v h ih count hne
    exact BigStepEvaluate.raiseRval false env e { s1 with clock := count }
      { s2 with clock := count } v (ih count (by simp))
  case raiseRerr =>
    intro ck env e s1 s2 err h ih count hne
    exact BigStepEvaluate.raiseRerr false env e { s1 with clock := count }
      { s2 with clock := count } err (ih count hne)
  case handleRval =>
    intro ck env e pes s1 s2 v h ih count hne
    exact BigStepEvaluate.handleRval false env e pes { s1 with clock := count }
      { s2 with clock := count } v (ih count (by simp))
  case handleMatch =>
    intro ck env e pes v s1 s2 bv heval hmatch hcan heval_ih hmatch_ih count hne
    exact BigStepEvaluate.handleMatch false env e pes v
      { s1 with clock := count } { s2 with clock := count }
      ({ bv.1 with clock := count }, bv.2)
      (heval_ih count (by simp)) (hmatch_ih count hne) hcan
  case handleAbort =>
    intro ck env e pes s1 s2 a h ih count hne
    exact BigStepEvaluate.handleAbort false env e pes { s1 with clock := count }
      { s2 with clock := count } a (ih count hne)
  case handleNoMatch =>
    intro ck env e pes v s1 s2 heval hcan ih count hne
    exact BigStepEvaluate.handleNoMatch false env e pes v
      { s1 with clock := count } { s2 with clock := count }
      (ih count (by simp)) hcan
  case conNone =>
    intro ck env cn es vs s s' v hcheck hconv hlist ih count hne
    exact BigStepEvaluate.conNone false env cn es vs { s with clock := count }
      { s' with clock := count } v hcheck hconv (ih count (by simp))
  case conBadCheck =>
    intro ck env cn es s hcheck count hne
    exact BigStepEvaluate.conBadCheck false env cn es { s with clock := count }
      hcheck
  case conErr =>
    intro ck env cn es err s s' hcheck hlist ih count hne
    exact BigStepEvaluate.conErr false env cn es err { s with clock := count }
      { s' with clock := count } hcheck
      (ih count (by simpa [Result.err.injEq] using hne))
  case varSome =>
    intro ck env n v s h count hne
    exact BigStepEvaluate.varSome false env n v { s with clock := count } h
  case varNone =>
    intro ck env n s h count hne
    exact BigStepEvaluate.varNone false env n { s with clock := count } h
  case fn =>
    intro ck env n e s count hne
    exact BigStepEvaluate.fn false env n e { s with clock := count }
  case appFunApp =>
    intro op ck env es vs env' e bv s1 s2 hlist happ hclock hclass heval
      hlist_ih heval_ih count hne
    have hhe : BigStepEvaluate false env' { s2 with clock := count } e
        ({ bv.1 with clock := count }, bv.2) := by
      have hh := heval_ih count hne
      cases ck
      all_goals simpa using hh
    exact BigStepEvaluate.appFunApp op false env es vs env' e
      ({ bv.1 with clock := count }, bv.2) { s1 with clock := count }
      { s2 with clock := count } (hlist_ih count (by simp)) happ (by simp)
      hclass hhe
  case appFunAppTimeout =>
    intro op ck env es vs env' e s1 s2 hlist happ hclock hclass hck hlist_ih
      count hne
    exact absurd rfl hne
  case appFunAppNone =>
    intro op ck env es vs s1 s2 hlist happ hclass hlist_ih count hne
    exact BigStepEvaluate.appFunAppNone op false env es vs
      { s1 with clock := count } { s2 with clock := count }
      (hlist_ih count (by simp)) happ hclass
  case appSimple =>
    intro ck env op es vs res s1 s2 refs' ffi' hlist happ hclass hlist_ih
      count hne
    simpa [State.mk] using
      (BigStepEvaluate.appSimple false env op es vs res
        { s1 with clock := count } { s2 with clock := count } refs' ffi'
        (hlist_ih count (by simp)) happ hclass)
  case appForceBadRef =>
    intro ck env op es vs s1 s2 hlist hclass hthunk hlist_ih count hne
    exact BigStepEvaluate.appForceBadRef false env op es vs
      { s1 with clock := count } { s2 with clock := count }
      (hlist_ih count (by simp)) hclass hthunk
  case appForceNotThunk =>
    intro ck env op es vs s1 s2 hlist hclass hthunk hlist_ih count hne
    exact BigStepEvaluate.appForceNotThunk false env op es vs
      { s1 with clock := count } { s2 with clock := count }
      (hlist_ih count (by simp)) hclass hthunk
  case appForceNoApp =>
    intro ck env op es vs s1 s2 f hlist hclass hthunk happ hlist_ih count hne
    exact BigStepEvaluate.appForceNoApp false env op es vs
      { s1 with clock := count } { s2 with clock := count } f
      (hlist_ih count (by simp)) hclass hthunk happ
  case appForceEvaluated =>
    intro ck env op es vs v s1 s2 hlist hclass hthunk hlist_ih count hne
    exact BigStepEvaluate.appForceEvaluated false env op es vs v
      { s1 with clock := count } { s2 with clock := count }
      (hlist_ih count (by simp)) hclass hthunk
  case appForceTimeout =>
    intro ck env op es vs s1 s2 f env_e hlist hclass hthunk happ hck hclock
      hlist_ih count hne
    exact absurd rfl hne
  case appForceErr =>
    intro ck env op es vs s1 s2 f env' e s3 err hlist hclass hthunk happ
      hclock heval hlist_ih heval_ih count hne
    have hhe : BigStepEvaluate false env' { s2 with clock := count } e
        ({ s3 with clock := count }, .err err) := by
      have hh := heval_ih count hne
      cases ck
      all_goals simpa using hh
    exact BigStepEvaluate.appForceErr false env op es vs
      { s1 with clock := count } { s2 with clock := count } f env' e
      { s3 with clock := count } err (hlist_ih count (by simp)) hclass hthunk
      happ (by simp) hhe
  case appForceUpdateNone =>
    intro ck env op es vs s1 s2 f env' e s3 vs2 hlist hclass hthunk happ
      hclock heval hupdate hlist_ih heval_ih count hne
    have hhe : BigStepEvaluate false env' { s2 with clock := count } e
        ({ s3 with clock := count }, .val vs2) := by
      have hh := heval_ih count (by simp)
      cases ck
      all_goals simpa using hh
    exact BigStepEvaluate.appForceUpdateNone false env op es vs
      { s1 with clock := count } { s2 with clock := count } f env' e
      { s3 with clock := count } vs2 (hlist_ih count (by simp)) hclass hthunk
      happ (by simp) hhe hupdate
  case appForceUpdateSome =>
    intro ck env op es vs s1 s2 f env' e s3 vs2 refs hlist hclass hthunk
      happ hclock heval hupdate hlist_ih heval_ih count hne
    have hhe : BigStepEvaluate false env' { s2 with clock := count } e
        ({ s3 with clock := count }, .val vs2) := by
      have hh := heval_ih count (by simp)
      cases ck
      all_goals simpa using hh
    simpa [State.mk] using
      (BigStepEvaluate.appForceUpdateSome false env op es vs
        { s1 with clock := count } { s2 with clock := count } f env' e
        { s3 with clock := count } vs2 refs (hlist_ih count (by simp)) hclass
        hthunk happ (by simp) hhe hupdate)
  case appBad =>
    intro ck env op es vs s1 s2 hlist happ hclass1 hclass2 hlist_ih count hne
    exact BigStepEvaluate.appBad false env op es vs
      { s1 with clock := count } { s2 with clock := count }
      (hlist_ih count (by simp)) happ hclass1 hclass2
  case appErr =>
    intro ck env op es err s1 s2 hlist hlist_ih count hne
    exact BigStepEvaluate.appErr false env op es err
      { s1 with clock := count } { s2 with clock := count }
      (hlist_ih count (by simpa [Result.err.injEq] using hne))
  case logExp =>
    intro ck env op e1 e2 v e' bv s1 s2 he1 hlog he2
      he1_ih he2_ih count hne
    exact BigStepEvaluate.logExp false env op e1 e2 v e'
      ({ bv.1 with clock := count }, bv.2)
      { s1 with clock := count } { s2 with clock := count }
      (he1_ih count (by simp)) hlog (he2_ih count hne)
  case logVal =>
    intro ck env op e1 e2 v bv s1 s2 he1 hlog he1_ih count hne
    exact BigStepEvaluate.logVal false env op e1 e2 v bv
      { s1 with clock := count } { s2 with clock := count }
      (he1_ih count (by simp)) hlog
  case logNone =>
    intro ck env op e1 e2 v s1 s2 he1 hlog he1_ih count hne
    exact BigStepEvaluate.logNone false env op e1 e2 v
      { s1 with clock := count } { s2 with clock := count }
      (he1_ih count (by simp)) hlog
  case logErr =>
    intro ck env op e1 e2 err s s' he1 he1_ih count hne
    exact BigStepEvaluate.logErr false env op e1 e2 err
      { s with clock := count } { s' with clock := count }
      (he1_ih count hne)
  case ifExp =>
    intro ck env e1 e2 e3 v e' bv s1 s2 he1 hif he2 he1_ih he2_ih count hne
    exact BigStepEvaluate.ifExp false env e1 e2 e3 v e'
      ({ bv.1 with clock := count }, bv.2)
      { s1 with clock := count } { s2 with clock := count }
      (he1_ih count (by simp)) hif (he2_ih count hne)
  case ifNone =>
    intro ck env e1 e2 e3 v s1 s2 he1 hif he1_ih count hne
    exact BigStepEvaluate.ifNone false env e1 e2 e3 v
      { s1 with clock := count } { s2 with clock := count }
      (he1_ih count (by simp)) hif
  case ifErr =>
    intro ck env e1 e2 e3 err s s' he1 he1_ih count hne
    exact BigStepEvaluate.ifErr false env e1 e2 e3 err
      { s with clock := count } { s' with clock := count }
      (he1_ih count hne)
  case matMatch =>
    intro ck env e pes v bv s1 s2 heval hmatch hcan heval_ih hmatch_ih count hne
    exact BigStepEvaluate.matMatch false env e pes v
      ({ bv.1 with clock := count }, bv.2)
      { s1 with clock := count } { s2 with clock := count }
      (heval_ih count (by simp)) (hmatch_ih count hne) hcan
  case matErr =>
    intro ck env e pes err s s' heval heval_ih count hne
    exact BigStepEvaluate.matErr false env e pes err
      { s with clock := count } { s' with clock := count }
      (heval_ih count hne)
  case matNoMatch =>
    intro ck env e pes v s1 s2 heval hcan heval_ih count hne
    exact BigStepEvaluate.matNoMatch false env e pes v
      { s1 with clock := count } { s2 with clock := count }
      (heval_ih count (by simp)) hcan
  case letExp =>
    intro ck env n e1 e2 v bv s1 s2 he1 he2 he1_ih he2_ih count hne
    exact BigStepEvaluate.letExp false env n e1 e2 v
      ({ bv.1 with clock := count }, bv.2)
      { s1 with clock := count } { s2 with clock := count }
      (he1_ih count (by simp)) (he2_ih count hne)
  case letErr =>
    intro ck env n e1 e2 err s s' he1 he1_ih count hne
    exact BigStepEvaluate.letErr false env n e1 e2 err
      { s with clock := count } { s' with clock := count }
      (he1_ih count hne)
  case letrecOk =>
    intro ck env funs e bv s hdistinct heval heval_ih count hne
    exact BigStepEvaluate.letrecOk false env funs e
      ({ bv.1 with clock := count }, bv.2)
      { s with clock := count } hdistinct (heval_ih count hne)
  case letrecBad =>
    intro ck env funs e s hdistinct count hne
    exact BigStepEvaluate.letrecBad false env funs e
      { s with clock := count } hdistinct
  case tannot =>
    intro ck env e t s bv heval heval_ih count hne
    exact BigStepEvaluate.tannot false env e t { s with clock := count }
      ({ bv.1 with clock := count }, bv.2) (heval_ih count hne)
  case lannot =>
    intro ck env e l s bv heval heval_ih count hne
    exact BigStepEvaluate.lannot false env e l { s with clock := count }
      ({ bv.1 with clock := count }, bv.2) (heval_ih count hne)
  case nil =>
    intro ck env s count hne
    exact BigStepEvaluateList.nil false env { s with clock := count }
  case consVal =>
    intro ck env e es v vs s1 s2 s3 he hlist he_ih hlist_ih count hne
    exact BigStepEvaluateList.consVal false env e es v vs
      { s1 with clock := count } { s2 with clock := count }
      { s3 with clock := count } (he_ih count (by simp))
      (hlist_ih count (by simp))
  case consErr =>
    intro ck env e es err s s' he he_ih count hne
    exact BigStepEvaluateList.consErr false env e es err
      { s with clock := count } { s' with clock := count }
      (he_ih count (by simpa [Result.err.injEq] using hne))
  case consTailErr =>
    intro ck env e es v err s1 s2 s3 he hlist he_ih hlist_ih count hne
    exact BigStepEvaluateList.consTailErr false env e es v err
      { s1 with clock := count } { s2 with clock := count }
      { s3 with clock := count } (he_ih count (by simp))
      (hlist_ih count (by simpa [Result.err.injEq] using hne))
  case nil =>
    intro ck env v err_v s count hne
    exact BigStepEvaluateMatch.nil false env v err_v { s with clock := count }
  case consMatch =>
    intro ck env env' v p pes e bv err_v s hdistinct hmatch heval heval_ih
      count hne
    exact BigStepEvaluateMatch.consMatch false env env' v p pes e
      ({ bv.1 with clock := count }, bv.2) err_v { s with clock := count }
      hdistinct hmatch (heval_ih count hne)
  case consNoMatch =>
    intro ck env v p e pes bv s err_v hdistinct hmatch hrest hrest_ih count hne
    exact BigStepEvaluateMatch.consNoMatch false env v p e pes
      ({ bv.1 with clock := count }, bv.2) { s with clock := count } err_v
      hdistinct hmatch (hrest_ih count hne)
  case consTypeError =>
    intro ck env v p e pes s err_v hmatch count hne
    exact BigStepEvaluateMatch.consTypeError false env v p e pes
      { s with clock := count } err_v hmatch
  case consBadBindings =>
    intro ck env v p e pes s err_v hdistinct count hne
    exact BigStepEvaluateMatch.consBadBindings false env v p e pes
      { s with clock := count } err_v hdistinct
))

private theorem bigStepEvaluateIgnoreClock {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
      (r1 : State σ × Result Value Value),
      BigStepEvaluate ck env s e r1 →
      ∀ count, r1.2 ≠ .err (.abort .timeoutError) →
        BigStepEvaluate false env { s with clock := count } e
          ({ r1.1 with clock := count }, r1.2) := by
  intro ck env s e r1 h
  apply BigStepEvaluate.rec
    (motive_1 := fun ck env s e r1 _ =>
      ∀ count, r1.2 ≠ .err (.abort .timeoutError) →
        BigStepEvaluate false env { s with clock := count } e
          ({ r1.1 with clock := count }, r1.2))
    (motive_2 := fun ck env s es r1 _ =>
      ∀ count, r1.2 ≠ .err (.abort .timeoutError) →
        BigStepEvaluateList false env { s with clock := count } es
          ({ r1.1 with clock := count }, r1.2))
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ∀ count, r1.2 ≠ .err (.abort .timeoutError) →
        BigStepEvaluateMatch false env { s with clock := count } v pes err_v
          ({ r1.1 with clock := count }, r1.2))
  bigClockIgnoreCases
  case a => exact ck
  case t => exact h

private theorem bigStepEvaluateListIgnoreClock {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
      (es : List AstHOL.Exp) (r1 : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r1 →
      ∀ count, r1.2 ≠ .err (.abort .timeoutError) →
        BigStepEvaluateList false env { s with clock := count } es
          ({ r1.1 with clock := count }, r1.2) := by
  intro ck env s es r1 h
  apply BigStepEvaluateList.rec
    (motive_1 := fun ck env s e r1 _ =>
      ∀ count, r1.2 ≠ .err (.abort .timeoutError) →
        BigStepEvaluate false env { s with clock := count } e
          ({ r1.1 with clock := count }, r1.2))
    (motive_2 := fun ck env s es r1 _ =>
      ∀ count, r1.2 ≠ .err (.abort .timeoutError) →
        BigStepEvaluateList false env { s with clock := count } es
          ({ r1.1 with clock := count }, r1.2))
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ∀ count, r1.2 ≠ .err (.abort .timeoutError) →
        BigStepEvaluateMatch false env { s with clock := count } v pes err_v
          ({ r1.1 with clock := count }, r1.2))
  bigClockIgnoreCases
  case a => exact ck
  case t => exact h

private theorem bigStepEvaluateMatchIgnoreClock {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r1 : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r1 →
      ∀ count, r1.2 ≠ .err (.abort .timeoutError) →
        BigStepEvaluateMatch false env { s with clock := count } v pes err_v
          ({ r1.1 with clock := count }, r1.2) := by
  intro ck env s v pes err_v r1 h
  apply BigStepEvaluateMatch.rec
    (motive_1 := fun ck env s e r1 _ =>
      ∀ count, r1.2 ≠ .err (.abort .timeoutError) →
        BigStepEvaluate false env { s with clock := count } e
          ({ r1.1 with clock := count }, r1.2))
    (motive_2 := fun ck env s es r1 _ =>
      ∀ count, r1.2 ≠ .err (.abort .timeoutError) →
        BigStepEvaluateList false env { s with clock := count } es
          ({ r1.1 with clock := count }, r1.2))
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ∀ count, r1.2 ≠ .err (.abort .timeoutError) →
        BigStepEvaluateMatch false env { s with clock := count } v pes err_v
          ({ r1.1 with clock := count }, r1.2))
  bigClockIgnoreCases
  case a => exact ck
  case t => exact h

/-- HOL `big_unclocked_ignore` (`bigClockScript.sml:57-164`).
    Proof-length note: HOL's proof is 84 lines; this port is about 4x that with
    the three private ignore helpers and the shared file-local macro
    `bigClockIgnoreCases` counted (14 own lines), because every big-step
    relation constructor is listed in the macro. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "big_unclocked_ignore" 57]
theorem bigUnclockedIgnore {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
        (r1 : State σ × Result Value Value),
      BigStepEvaluate ck env s e r1 →
        ∀ (count : Nat) (st' : State σ) (r : Result Value Value),
          r1 = (st', r) ∧ r ≠ .err (.abort .timeoutError) →
            BigStepEvaluate false env { s with clock := count } e
              ({ st' with clock := count }, r)) ∧
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
        (es : List AstHOL.Exp) (r1 : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r1 →
        ∀ (count : Nat) (st' : State σ) (r : Result (List Value) Value),
          r1 = (st', r) ∧ r ≠ .err (.abort .timeoutError) →
            BigStepEvaluateList false env { s with clock := count } es
              ({ st' with clock := count }, r)) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r1 : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r1 →
        ∀ (count : Nat) (st' : State σ) (r : Result Value Value),
          r1 = (st', r) ∧ r ≠ .err (.abort .timeoutError) →
            BigStepEvaluateMatch false env { s with clock := count } v pes err_v
              ({ st' with clock := count }, r) := by
  constructor
  · intro ck env s e r1 h count st' r hr
    obtain ⟨hreq, hne⟩ := hr
    cases hreq
    exact bigStepEvaluateIgnoreClock ck env s e (st', r) h count hne
  constructor
  · intro ck env s es r1 h count st' r hr
    obtain ⟨hreq, hne⟩ := hr
    cases hreq
    exact bigStepEvaluateListIgnoreClock ck env s es (st', r) h count hne
  · intro ck env s v pes err_v r1 h count st' r hr
    obtain ⟨hreq, hne⟩ := hr
    cases hreq
    exact bigStepEvaluateMatchIgnoreClock ck env s v pes err_v (st', r) h count hne

/-- HOL `with_clock_with_clock` (`bigClockScript.sml:166-170`, `[local]`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "with_clock_with_clock" 166]
theorem withClockWithClock {σ : Type} (s : State σ) (a b : Nat) :
    ({ { s with clock := a } with clock := b } : State σ) =
      { s with clock := b } := by
  rfl

/-- HOL `big_unclocked` (`bigClockScript.sml:172-184`).
    Proof-length note: HOL's proof is 2 lines; this port is about 5.5x that
    (11 own lines), because Lean applies the clock-unchanged and clock-ignoring
    results with explicit double-clock rewrites. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "big_unclocked" 172]
theorem bigUnclocked {σ : Type} :
    ∀ (s : State σ) (env : SemEnv Value) (e : AstHOL.Exp)
      (s' : State σ) (r : Result Value Value) (count1 count2 : Nat),
      (BigStepEvaluate false env s e (s', r) →
        r ≠ .err (.abort .timeoutError) ∧ s.clock = s'.clock) ∧
      (BigStepEvaluate false env { s with clock := count1 } e
          ({ s' with clock := count1 }, r) →
        BigStepEvaluate false env { s with clock := count2 } e
          ({ s' with clock := count2 }, r)) := by
  intro s env e s' r count1 count2
  constructor
  · intro h
    exact (bigUnclockedUnchanged.1 false env s e (s', r) h rfl)
  · intro h
    have hne := (bigUnclockedUnchanged.1 false env { s with clock := count1 } e
      ({ s' with clock := count1 }, r) h rfl).1
    have hrel := bigUnclockedIgnore.1 false env { s with clock := count1 } e
      ({ s' with clock := count1 }, r) h count2 ({ s' with clock := count1 }) r
      ⟨rfl, hne⟩
    simpa [withClockWithClock] using hrel

local macro "bigClockAddCases" : tactic => `(tactic| (
  case lit =>
    intro ck env l s hckT extra hne
    exact BigStepEvaluate.lit true env l { s with clock := s.clock + extra }
  case raiseRval =>
    intro ck env e s1 s2 v h ih hckT extra hne
    exact BigStepEvaluate.raiseRval true env e
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra } v
      (ih hckT extra (by simp))
  case raiseRerr =>
    intro ck env e s1 s2 err h ih hckT extra hne
    exact BigStepEvaluate.raiseRerr true env e
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra } err (ih hckT extra hne)
  case handleRval =>
    intro ck env e pes s1 s2 v h ih hckT extra hne
    exact BigStepEvaluate.handleRval true env e pes
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra } v
      (ih hckT extra (by simp))
  case handleMatch =>
    intro ck env e pes v s1 s2 bv heval hmatch hcan heval_ih hmatch_ih
      hckT extra hne
    exact BigStepEvaluate.handleMatch true env e pes v
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      ({ bv.1 with clock := bv.1.clock + extra }, bv.2)
      (heval_ih hckT extra (by simp)) (hmatch_ih hckT extra hne) hcan
  case handleAbort =>
    intro ck env e pes s1 s2 a h ih hckT extra hne
    exact BigStepEvaluate.handleAbort true env e pes
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra } a (ih hckT extra hne)
  case handleNoMatch =>
    intro ck env e pes v s1 s2 heval hcan ih hckT extra hne
    exact BigStepEvaluate.handleNoMatch true env e pes v
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      (ih hckT extra (by simp)) hcan
  case conNone =>
    intro ck env cn es vs s s' v hcheck hconv hlist ih hckT extra hne
    exact BigStepEvaluate.conNone true env cn es vs
      { s with clock := s.clock + extra }
      { s' with clock := s'.clock + extra } v hcheck hconv
      (ih hckT extra (by simp))
  case conBadCheck =>
    intro ck env cn es s hcheck hckT extra hne
    exact BigStepEvaluate.conBadCheck true env cn es
      { s with clock := s.clock + extra } hcheck
  case conErr =>
    intro ck env cn es err s s' hcheck hlist ih hckT extra hne
    exact BigStepEvaluate.conErr true env cn es err
      { s with clock := s.clock + extra }
      { s' with clock := s'.clock + extra } hcheck
      (ih hckT extra (by simpa [Result.err.injEq] using hne))
  case varSome =>
    intro ck env n v s h hckT extra hne
    exact BigStepEvaluate.varSome true env n v
      { s with clock := s.clock + extra } h
  case varNone =>
    intro ck env n s h hckT extra hne
    exact BigStepEvaluate.varNone true env n
      { s with clock := s.clock + extra } h
  case fn =>
    intro ck env n e s hckT extra hne
    exact BigStepEvaluate.fn true env n e
      { s with clock := s.clock + extra }
  case appFunApp =>
    intro op ck env es vs env' e bv s1 s2 hlist happ hclock hclass heval
      hlist_ih heval_ih hckT extra hne
    have hpos : 0 < s2.clock := Nat.pos_of_ne_zero (hclock hckT)
    have hhe : BigStepEvaluate true env'
        { s2 with clock := (s2.clock + extra) - 1 } e
        ({ bv.1 with clock := bv.1.clock + extra }, bv.2) := by
      have hh := heval_ih hckT extra hne
      have hclockEq : (s2.clock - 1) + extra = (s2.clock + extra) - 1 := by
        omega
      simpa [hckT, hclockEq] using hh
    have hclockT : true →
        ({ s2 with clock := s2.clock + extra }).clock ≠ 0 := by
      intro _
      simp only [State.clock]
      omega
    exact BigStepEvaluate.appFunApp op true env es vs env' e
      ({ bv.1 with clock := bv.1.clock + extra }, bv.2)
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      (hlist_ih hckT extra (by simp)) happ hclockT hclass hhe
  case appFunAppTimeout =>
    intro op ck env es vs env' e s1 s2 hlist happ hclock hclass hckc
      hlist_ih hckT extra hne
    exact absurd rfl hne
  case appFunAppNone =>
    intro op ck env es vs s1 s2 hlist happ hclass hlist_ih hckT extra hne
    exact BigStepEvaluate.appFunAppNone op true env es vs
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      (hlist_ih hckT extra (by simp)) happ hclass
  case appSimple =>
    intro ck env op es vs res s1 s2 refs' ffi' hlist happ hclass hlist_ih
      hckT extra hne
    simpa [State.mk] using
      (BigStepEvaluate.appSimple true env op es vs res
        { s1 with clock := s1.clock + extra }
        { s2 with clock := s2.clock + extra } refs' ffi'
        (hlist_ih hckT extra (by simp)) happ hclass)
  case appForceBadRef =>
    intro ck env op es vs s1 s2 hlist hclass hthunk hlist_ih hckT extra hne
    exact BigStepEvaluate.appForceBadRef true env op es vs
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      (hlist_ih hckT extra (by simp)) hclass hthunk
  case appForceNotThunk =>
    intro ck env op es vs s1 s2 hlist hclass hthunk hlist_ih hckT extra hne
    exact BigStepEvaluate.appForceNotThunk true env op es vs
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      (hlist_ih hckT extra (by simp)) hclass hthunk
  case appForceNoApp =>
    intro ck env op es vs s1 s2 f hlist hclass hthunk happ hlist_ih
      hckT extra hne
    exact BigStepEvaluate.appForceNoApp true env op es vs
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra } f
      (hlist_ih hckT extra (by simp)) hclass hthunk happ
  case appForceEvaluated =>
    intro ck env op es vs v s1 s2 hlist hclass hthunk hlist_ih hckT extra hne
    exact BigStepEvaluate.appForceEvaluated true env op es vs v
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      (hlist_ih hckT extra (by simp)) hclass hthunk
  case appForceTimeout =>
    intro ck env op es vs s1 s2 f env_e hlist hclass hthunk happ hckc hclock
      hlist_ih hckT extra hne
    exact absurd rfl hne
  case appForceErr =>
    intro ck env op es vs s1 s2 f env' e s3 err hlist hclass hthunk happ
      hclock heval hlist_ih heval_ih hckT extra hne
    have hpos : 0 < s2.clock := Nat.pos_of_ne_zero (hclock hckT)
    have hhe : BigStepEvaluate true env'
        { s2 with clock := (s2.clock + extra) - 1 } e
        ({ s3 with clock := s3.clock + extra }, .err err) := by
      have hh := heval_ih hckT extra hne
      have hclockEq : (s2.clock - 1) + extra = (s2.clock + extra) - 1 := by
        omega
      simpa [hckT, hclockEq] using hh
    have hclockT : true →
        ({ s2 with clock := s2.clock + extra }).clock ≠ 0 := by
      intro _
      simp only [State.clock]
      omega
    exact BigStepEvaluate.appForceErr true env op es vs
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra } f env' e
      { s3 with clock := s3.clock + extra } err
      (hlist_ih hckT extra (by simp)) hclass hthunk happ hclockT hhe
  case appForceUpdateNone =>
    intro ck env op es vs s1 s2 f env' e s3 vs2 hlist hclass hthunk happ
      hclock heval hupdate hlist_ih heval_ih hckT extra hne
    have hpos : 0 < s2.clock := Nat.pos_of_ne_zero (hclock hckT)
    have hhe : BigStepEvaluate true env'
        { s2 with clock := (s2.clock + extra) - 1 } e
        ({ s3 with clock := s3.clock + extra }, .val vs2) := by
      have hh := heval_ih hckT extra (by simp)
      have hclockEq : (s2.clock - 1) + extra = (s2.clock + extra) - 1 := by
        omega
      simpa [hckT, hclockEq] using hh
    have hclockT : true →
        ({ s2 with clock := s2.clock + extra }).clock ≠ 0 := by
      intro _
      simp only [State.clock]
      omega
    exact BigStepEvaluate.appForceUpdateNone true env op es vs
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra } f env' e
      { s3 with clock := s3.clock + extra } vs2
      (hlist_ih hckT extra (by simp)) hclass hthunk happ hclockT hhe hupdate
  case appForceUpdateSome =>
    intro ck env op es vs s1 s2 f env' e s3 vs2 refs hlist hclass hthunk
      happ hclock heval hupdate hlist_ih heval_ih hckT extra hne
    have hpos : 0 < s2.clock := Nat.pos_of_ne_zero (hclock hckT)
    have hhe : BigStepEvaluate true env'
        { s2 with clock := (s2.clock + extra) - 1 } e
        ({ s3 with clock := s3.clock + extra }, .val vs2) := by
      have hh := heval_ih hckT extra (by simp)
      have hclockEq : (s2.clock - 1) + extra = (s2.clock + extra) - 1 := by
        omega
      simpa [hckT, hclockEq] using hh
    have hclockT : true →
        ({ s2 with clock := s2.clock + extra }).clock ≠ 0 := by
      intro _
      simp only [State.clock]
      omega
    simpa [State.mk] using
      (BigStepEvaluate.appForceUpdateSome true env op es vs
        { s1 with clock := s1.clock + extra }
        { s2 with clock := s2.clock + extra } f env' e
        { s3 with clock := s3.clock + extra } vs2 refs
        (hlist_ih hckT extra (by simp)) hclass hthunk happ hclockT hhe hupdate)
  case appBad =>
    intro ck env op es vs s1 s2 hlist happ hclass1 hclass2 hlist_ih
      hckT extra hne
    exact BigStepEvaluate.appBad true env op es vs
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      (hlist_ih hckT extra (by simp)) happ hclass1 hclass2
  case appErr =>
    intro ck env op es err s1 s2 hlist hlist_ih hckT extra hne
    exact BigStepEvaluate.appErr true env op es err
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      (hlist_ih hckT extra (by simpa [Result.err.injEq] using hne))
  case logExp =>
    intro ck env op e1 e2 v e' bv s1 s2 he1 hlog he2
      he1_ih he2_ih hckT extra hne
    exact BigStepEvaluate.logExp true env op e1 e2 v e'
      ({ bv.1 with clock := bv.1.clock + extra }, bv.2)
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      (he1_ih hckT extra (by simp)) hlog (he2_ih hckT extra hne)
  case logVal =>
    intro ck env op e1 e2 v bv s1 s2 he1 hlog he1_ih hckT extra hne
    exact BigStepEvaluate.logVal true env op e1 e2 v bv
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      (he1_ih hckT extra (by simp)) hlog
  case logNone =>
    intro ck env op e1 e2 v s1 s2 he1 hlog he1_ih hckT extra hne
    exact BigStepEvaluate.logNone true env op e1 e2 v
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      (he1_ih hckT extra (by simp)) hlog
  case logErr =>
    intro ck env op e1 e2 err s s' he1 he1_ih hckT extra hne
    exact BigStepEvaluate.logErr true env op e1 e2 err
      { s with clock := s.clock + extra }
      { s' with clock := s'.clock + extra }
      (he1_ih hckT extra hne)
  case ifExp =>
    intro ck env e1 e2 e3 v e' bv s1 s2 he1 hif he2
      he1_ih he2_ih hckT extra hne
    exact BigStepEvaluate.ifExp true env e1 e2 e3 v e'
      ({ bv.1 with clock := bv.1.clock + extra }, bv.2)
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      (he1_ih hckT extra (by simp)) hif (he2_ih hckT extra hne)
  case ifNone =>
    intro ck env e1 e2 e3 v s1 s2 he1 hif he1_ih hckT extra hne
    exact BigStepEvaluate.ifNone true env e1 e2 e3 v
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      (he1_ih hckT extra (by simp)) hif
  case ifErr =>
    intro ck env e1 e2 e3 err s s' he1 he1_ih hckT extra hne
    exact BigStepEvaluate.ifErr true env e1 e2 e3 err
      { s with clock := s.clock + extra }
      { s' with clock := s'.clock + extra }
      (he1_ih hckT extra hne)
  case matMatch =>
    intro ck env e pes v bv s1 s2 heval hmatch hcan
      heval_ih hmatch_ih hckT extra hne
    exact BigStepEvaluate.matMatch true env e pes v
      ({ bv.1 with clock := bv.1.clock + extra }, bv.2)
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      (heval_ih hckT extra (by simp)) (hmatch_ih hckT extra hne) hcan
  case matErr =>
    intro ck env e pes err s s' heval heval_ih hckT extra hne
    exact BigStepEvaluate.matErr true env e pes err
      { s with clock := s.clock + extra }
      { s' with clock := s'.clock + extra }
      (heval_ih hckT extra hne)
  case matNoMatch =>
    intro ck env e pes v s1 s2 heval hcan heval_ih hckT extra hne
    exact BigStepEvaluate.matNoMatch true env e pes v
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      (heval_ih hckT extra (by simp)) hcan
  case letExp =>
    intro ck env n e1 e2 v bv s1 s2 he1 he2 he1_ih he2_ih hckT extra hne
    exact BigStepEvaluate.letExp true env n e1 e2 v
      ({ bv.1 with clock := bv.1.clock + extra }, bv.2)
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      (he1_ih hckT extra (by simp)) (he2_ih hckT extra hne)
  case letErr =>
    intro ck env n e1 e2 err s s' he1 he1_ih hckT extra hne
    exact BigStepEvaluate.letErr true env n e1 e2 err
      { s with clock := s.clock + extra }
      { s' with clock := s'.clock + extra }
      (he1_ih hckT extra hne)
  case letrecOk =>
    intro ck env funs e bv s hdistinct heval heval_ih hckT extra hne
    exact BigStepEvaluate.letrecOk true env funs e
      ({ bv.1 with clock := bv.1.clock + extra }, bv.2)
      { s with clock := s.clock + extra } hdistinct
      (heval_ih hckT extra hne)
  case letrecBad =>
    intro ck env funs e s hdistinct hckT extra hne
    exact BigStepEvaluate.letrecBad true env funs e
      { s with clock := s.clock + extra } hdistinct
  case tannot =>
    intro ck env e t s bv heval heval_ih hckT extra hne
    exact BigStepEvaluate.tannot true env e t
      { s with clock := s.clock + extra }
      ({ bv.1 with clock := bv.1.clock + extra }, bv.2)
      (heval_ih hckT extra hne)
  case lannot =>
    intro ck env e l s bv heval heval_ih hckT extra hne
    exact BigStepEvaluate.lannot true env e l
      { s with clock := s.clock + extra }
      ({ bv.1 with clock := bv.1.clock + extra }, bv.2)
      (heval_ih hckT extra hne)
  case nil =>
    intro ck env s hckT extra hne
    exact BigStepEvaluateList.nil true env { s with clock := s.clock + extra }
  case consVal =>
    intro ck env e es v vs s1 s2 s3 he hlist he_ih hlist_ih hckT extra hne
    exact BigStepEvaluateList.consVal true env e es v vs
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      { s3 with clock := s3.clock + extra }
      (he_ih hckT extra (by simp)) (hlist_ih hckT extra (by simp))
  case consErr =>
    intro ck env e es err s s' he he_ih hckT extra hne
    exact BigStepEvaluateList.consErr true env e es err
      { s with clock := s.clock + extra }
      { s' with clock := s'.clock + extra }
      (he_ih hckT extra (by simpa [Result.err.injEq] using hne))
  case consTailErr =>
    intro ck env e es v err s1 s2 s3 he hlist he_ih hlist_ih hckT extra hne
    exact BigStepEvaluateList.consTailErr true env e es v err
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      { s3 with clock := s3.clock + extra }
      (he_ih hckT extra (by simp)) (hlist_ih hckT extra hne)
  case nil =>
    intro ck env v err_v s hckT extra hne
    exact BigStepEvaluateMatch.nil true env v err_v
      { s with clock := s.clock + extra }
  case consMatch =>
    intro ck env env' v p pes e bv err_v s hdistinct hmatch heval heval_ih
      hckT extra hne
    exact BigStepEvaluateMatch.consMatch true env env' v p pes e
      ({ bv.1 with clock := bv.1.clock + extra }, bv.2) err_v
      { s with clock := s.clock + extra } hdistinct hmatch
      (heval_ih hckT extra hne)
  case consNoMatch =>
    intro ck env v p e pes bv s err_v hdistinct hmatch hrest hrest_ih
      hckT extra hne
    exact BigStepEvaluateMatch.consNoMatch true env v p e pes
      ({ bv.1 with clock := bv.1.clock + extra }, bv.2)
      { s with clock := s.clock + extra } err_v hdistinct hmatch
      (hrest_ih hckT extra hne)
  case consTypeError =>
    intro ck env v p e pes s err_v hmatch hckT extra hne
    exact BigStepEvaluateMatch.consTypeError true env v p e pes
      { s with clock := s.clock + extra } err_v hmatch
  case consBadBindings =>
    intro ck env v p e pes s err_v hdistinct hckT extra hne
    exact BigStepEvaluateMatch.consBadBindings true env v p e pes
      { s with clock := s.clock + extra } err_v hdistinct
))

private theorem bigStepEvaluateAddToCounter {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
      (r1 : State σ × Result Value Value),
      BigStepEvaluate ck env s e r1 →
      ck = true →
        ∀ extra, r1.2 ≠ .err (.abort .timeoutError) →
          BigStepEvaluate true env { s with clock := s.clock + extra } e
            ({ r1.1 with clock := r1.1.clock + extra }, r1.2) := by
  intro ck env s e r1 h
  apply BigStepEvaluate.rec
    (motive_1 := fun ck env s e r1 _ =>
      ck = true →
        ∀ extra, r1.2 ≠ .err (.abort .timeoutError) →
          BigStepEvaluate true env { s with clock := s.clock + extra } e
            ({ r1.1 with clock := r1.1.clock + extra }, r1.2))
    (motive_2 := fun ck env s es r1 _ =>
      ck = true →
        ∀ extra, r1.2 ≠ .err (.abort .timeoutError) →
          BigStepEvaluateList true env { s with clock := s.clock + extra } es
            ({ r1.1 with clock := r1.1.clock + extra }, r1.2))
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ck = true →
        ∀ extra, r1.2 ≠ .err (.abort .timeoutError) →
          BigStepEvaluateMatch true env { s with clock := s.clock + extra }
            v pes err_v ({ r1.1 with clock := r1.1.clock + extra }, r1.2))
  bigClockAddCases
  case t => exact h

private theorem bigStepEvaluateListAddToCounter {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
      (es : List AstHOL.Exp) (r1 : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r1 →
      ck = true →
        ∀ extra, r1.2 ≠ .err (.abort .timeoutError) →
          BigStepEvaluateList true env { s with clock := s.clock + extra } es
            ({ r1.1 with clock := r1.1.clock + extra }, r1.2) := by
  intro ck env s es r1 h
  apply BigStepEvaluateList.rec
    (motive_1 := fun ck env s e r1 _ =>
      ck = true →
        ∀ extra, r1.2 ≠ .err (.abort .timeoutError) →
          BigStepEvaluate true env { s with clock := s.clock + extra } e
            ({ r1.1 with clock := r1.1.clock + extra }, r1.2))
    (motive_2 := fun ck env s es r1 _ =>
      ck = true →
        ∀ extra, r1.2 ≠ .err (.abort .timeoutError) →
          BigStepEvaluateList true env { s with clock := s.clock + extra } es
            ({ r1.1 with clock := r1.1.clock + extra }, r1.2))
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ck = true →
        ∀ extra, r1.2 ≠ .err (.abort .timeoutError) →
          BigStepEvaluateMatch true env { s with clock := s.clock + extra }
            v pes err_v ({ r1.1 with clock := r1.1.clock + extra }, r1.2))
  bigClockAddCases
  case t => exact h

private theorem bigStepEvaluateMatchAddToCounter {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r1 : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r1 →
      ck = true →
        ∀ extra, r1.2 ≠ .err (.abort .timeoutError) →
          BigStepEvaluateMatch true env { s with clock := s.clock + extra }
            v pes err_v ({ r1.1 with clock := r1.1.clock + extra }, r1.2) := by
  intro ck env s v pes err_v r1 h
  apply BigStepEvaluateMatch.rec
    (motive_1 := fun ck env s e r1 _ =>
      ck = true →
        ∀ extra, r1.2 ≠ .err (.abort .timeoutError) →
          BigStepEvaluate true env { s with clock := s.clock + extra } e
            ({ r1.1 with clock := r1.1.clock + extra }, r1.2))
    (motive_2 := fun ck env s es r1 _ =>
      ck = true →
        ∀ extra, r1.2 ≠ .err (.abort .timeoutError) →
          BigStepEvaluateList true env { s with clock := s.clock + extra } es
            ({ r1.1 with clock := r1.1.clock + extra }, r1.2))
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ck = true →
        ∀ extra, r1.2 ≠ .err (.abort .timeoutError) →
          BigStepEvaluateMatch true env { s with clock := s.clock + extra }
            v pes err_v ({ r1.1 with clock := r1.1.clock + extra }, r1.2))
  bigClockAddCases
  case t => exact h

/-- HOL `add_to_counter` (`bigClockScript.sml:186-246`).
    Proof-length note: HOL's proof is 37 lines; this port is about 11.7x that
    with the three private add-to-counter helpers and the shared file-local
    macro `bigClockAddCases` counted (15 own lines), because every big-step
    relation constructor and the clock-decrement arithmetic are explicit. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "add_to_counter" 186]
theorem addToCounter {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
        (r1 : State σ × Result Value Value),
      BigStepEvaluate ck env s e r1 →
        ∀ (s' : State σ) (r' : Result Value Value) (extra : Nat),
          (r1 = (s', r')) ∧ r' ≠ .err (.abort .timeoutError) ∧ ck = true →
            BigStepEvaluate true env { s with clock := s.clock + extra } e
              ({ s' with clock := s'.clock + extra }, r')) ∧
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
        (es : List AstHOL.Exp) (r1 : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r1 →
        ∀ (s' : State σ) (r' : Result (List Value) Value) (extra : Nat),
          (r1 = (s', r')) ∧ r' ≠ .err (.abort .timeoutError) ∧ ck = true →
            BigStepEvaluateList true env { s with clock := s.clock + extra } es
              ({ s' with clock := s'.clock + extra }, r')) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r1 : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r1 →
        ∀ (s' : State σ) (r' : Result Value Value) (extra : Nat),
          (r1 = (s', r')) ∧ r' ≠ .err (.abort .timeoutError) ∧ ck = true →
            BigStepEvaluateMatch true env { s with clock := s.clock + extra }
              v pes err_v ({ s' with clock := s'.clock + extra }, r') := by
  constructor
  · intro ck env s e r1 h s' r' extra hr
    obtain ⟨hreq, hne, hck⟩ := hr
    cases hreq
    exact bigStepEvaluateAddToCounter ck env s e (s', r') h hck extra hne
  constructor
  · intro ck env s es r1 h s' r' extra hr
    obtain ⟨hreq, hne, hck⟩ := hr
    cases hreq
    exact bigStepEvaluateListAddToCounter ck env s es (s', r') h hck extra hne
  · intro ck env s v pes err_v r1 h s' r' extra hr
    obtain ⟨hreq, hne, hck⟩ := hr
    cases hreq
    exact bigStepEvaluateMatchAddToCounter ck env s v pes err_v (s', r') h hck
      extra hne

/-- HOL `with_clock_clock` (`bigClockScript.sml:248-252`, `[local]`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "with_clock_clock" 248]
theorem withClockClock {σ : Type} (s : State σ) (a : Nat) :
    ({ s with clock := a } : State σ).clock = a := by
  rfl

private theorem liftAddClock {σ : Type} (env : SemEnv Value) (s : State σ)
    (e : AstHOL.Exp) (s' : State σ) (r : Result Value Value)
    (c extra : Nat)
    (h : BigStepEvaluate true env { s with clock := c } e
      ({ s' with clock := 0 }, r))
    (hne : r ≠ .err (.abort .timeoutError)) :
    BigStepEvaluate true env { s with clock := c + extra } e
      ({ s' with clock := extra }, r) := by
  have hh := addToCounter.1 true env { s with clock := c } e
    ({ s' with clock := 0 }, r) h ({ s' with clock := 0 }) r extra
    ⟨rfl, hne, rfl⟩
  simpa using hh

private theorem liftAddClockList {σ : Type} (env : SemEnv Value) (s : State σ)
    (es : List AstHOL.Exp) (s' : State σ) (r : Result (List Value) Value)
    (c extra : Nat)
    (h : BigStepEvaluateList true env { s with clock := c } es
      ({ s' with clock := 0 }, r))
    (hne : r ≠ .err (.abort .timeoutError)) :
    BigStepEvaluateList true env { s with clock := c + extra } es
      ({ s' with clock := extra }, r) := by
  have hh := addToCounter.2.1 true env { s with clock := c } es
    ({ s' with clock := 0 }, r) h ({ s' with clock := 0 }) r extra
    ⟨rfl, hne, rfl⟩
  simpa using hh

local macro "bigClockAddClockCases" : tactic => `(tactic| (
  case lit =>
    intro ck env l s hckF
    exact ⟨0, BigStepEvaluate.lit true env l { s with clock := 0 }⟩
  case raiseRval =>
    intro ck env e s1 s2 v h ih hckF
    obtain ⟨c1, h1⟩ := ih hckF
    exact ⟨c1, BigStepEvaluate.raiseRval true env e { s1 with clock := c1 }
      { s2 with clock := 0 } v h1⟩
  case raiseRerr =>
    intro ck env e s1 s2 err h ih hckF
    obtain ⟨c1, h1⟩ := ih hckF
    exact ⟨c1, BigStepEvaluate.raiseRerr true env e { s1 with clock := c1 }
      { s2 with clock := 0 } err h1⟩
  case handleRval =>
    intro ck env e pes s1 s2 v h ih hckF
    obtain ⟨c1, h1⟩ := ih hckF
    exact ⟨c1, BigStepEvaluate.handleRval true env e pes
      { s1 with clock := c1 } { s2 with clock := 0 } v h1⟩
  case handleMatch =>
    intro ck env e pes v s1 s2 bv heval hmatch hcan heval_ih hmatch_ih hckF
    obtain ⟨c1, h1⟩ := heval_ih hckF
    obtain ⟨c2, h2⟩ := hmatch_ih hckF
    have h1' := liftAddClock env s1 e s2 (.err (.raise v)) c1 c2 h1 (by simp)
    exact ⟨c1 + c2, BigStepEvaluate.handleMatch true env e pes v
      { s1 with clock := c1 + c2 } { s2 with clock := c2 }
      ({ bv.1 with clock := 0 }, bv.2) h1' h2 hcan⟩
  case handleAbort =>
    intro ck env e pes s1 s2 a h ih hckF
    obtain ⟨c1, h1⟩ := ih hckF
    exact ⟨c1, BigStepEvaluate.handleAbort true env e pes
      { s1 with clock := c1 } { s2 with clock := 0 } a h1⟩
  case handleNoMatch =>
    intro ck env e pes v s1 s2 heval hcan ih hckF
    obtain ⟨c1, h1⟩ := ih hckF
    exact ⟨c1, BigStepEvaluate.handleNoMatch true env e pes v
      { s1 with clock := c1 } { s2 with clock := 0 } h1 hcan⟩
  case conNone =>
    intro ck env cn es vs s s' v hcheck hconv hlist ih hckF
    obtain ⟨c1, h1⟩ := ih hckF
    exact ⟨c1, BigStepEvaluate.conNone true env cn es vs
      { s with clock := c1 } { s' with clock := 0 } v hcheck hconv h1⟩
  case conBadCheck =>
    intro ck env cn es s hcheck hckF
    exact ⟨0, BigStepEvaluate.conBadCheck true env cn es
      { s with clock := 0 } hcheck⟩
  case conErr =>
    intro ck env cn es err s s' hcheck hlist ih hckF
    obtain ⟨c1, h1⟩ := ih hckF
    exact ⟨c1, BigStepEvaluate.conErr true env cn es err
      { s with clock := c1 } { s' with clock := 0 } hcheck h1⟩
  case varSome =>
    intro ck env n v s h hckF
    exact ⟨0, BigStepEvaluate.varSome true env n v { s with clock := 0 } h⟩
  case varNone =>
    intro ck env n s h hckF
    exact ⟨0, BigStepEvaluate.varNone true env n { s with clock := 0 } h⟩
  case fn =>
    intro ck env n e s hckF
    exact ⟨0, BigStepEvaluate.fn true env n e { s with clock := 0 }⟩
  case appFunApp =>
    intro op ck env es vs env' e bv s1 s2 hlist happ hclock hclass heval
      hlist_ih heval_ih hckF
    obtain ⟨c1, h1⟩ := hlist_ih hckF
    obtain ⟨c2, h2⟩ := heval_ih hckF
    simp only [hckF, ite_false] at h2
    have h1' := liftAddClockList env s1 es.reverse s2 (.val vs) c1 (c2 + 1)
      h1 (by simp)
    have hclockT : true →
        ({ s2 with clock := c2 + 1 }).clock ≠ 0 := by
      intro _
      simp
    exact ⟨c1 + (c2 + 1), BigStepEvaluate.appFunApp op true env es vs env' e
      ({ bv.1 with clock := 0 }, bv.2) { s1 with clock := c1 + (c2 + 1) }
      { s2 with clock := c2 + 1 } h1' happ hclockT hclass h2⟩
  case appFunAppTimeout =>
    intro
    simp_all
  case appFunAppNone =>
    intro op ck env es vs s1 s2 hlist happ hclass hlist_ih hckF
    obtain ⟨c1, h1⟩ := hlist_ih hckF
    exact ⟨c1, BigStepEvaluate.appFunAppNone op true env es vs
      { s1 with clock := c1 } { s2 with clock := 0 } h1 happ hclass⟩
  case appSimple =>
    intro ck env op es vs res s1 s2 refs' ffi' hlist happ hclass hlist_ih hckF
    obtain ⟨c1, h1⟩ := hlist_ih hckF
    refine ⟨c1, ?_⟩
    simpa [State.mk] using
      (BigStepEvaluate.appSimple true env op es vs res
        { s1 with clock := c1 } { s2 with clock := 0 } refs' ffi' h1 happ hclass)
  case appForceBadRef =>
    intro ck env op es vs s1 s2 hlist hclass hthunk hlist_ih hckF
    obtain ⟨c1, h1⟩ := hlist_ih hckF
    exact ⟨c1, BigStepEvaluate.appForceBadRef true env op es vs
      { s1 with clock := c1 } { s2 with clock := 0 } h1 hclass hthunk⟩
  case appForceNotThunk =>
    intro ck env op es vs s1 s2 hlist hclass hthunk hlist_ih hckF
    obtain ⟨c1, h1⟩ := hlist_ih hckF
    exact ⟨c1, BigStepEvaluate.appForceNotThunk true env op es vs
      { s1 with clock := c1 } { s2 with clock := 0 } h1 hclass hthunk⟩
  case appForceNoApp =>
    intro ck env op es vs s1 s2 f hlist hclass hthunk happ hlist_ih hckF
    obtain ⟨c1, h1⟩ := hlist_ih hckF
    exact ⟨c1, BigStepEvaluate.appForceNoApp true env op es vs
      { s1 with clock := c1 } { s2 with clock := 0 } f h1 hclass hthunk happ⟩
  case appForceEvaluated =>
    intro ck env op es vs v s1 s2 hlist hclass hthunk hlist_ih hckF
    obtain ⟨c1, h1⟩ := hlist_ih hckF
    exact ⟨c1, BigStepEvaluate.appForceEvaluated true env op es vs v
      { s1 with clock := c1 } { s2 with clock := 0 } h1 hclass hthunk⟩
  case appForceTimeout =>
    intro
    simp_all
  case appForceErr =>
    intro ck env op es vs s1 s2 f env' e s3 err hlist hclass hthunk happ
      hclock heval hlist_ih heval_ih hckF
    obtain ⟨c1, h1⟩ := hlist_ih hckF
    obtain ⟨c2, h2⟩ := heval_ih hckF
    simp only [hckF, ite_false] at h2
    have h1' := liftAddClockList env s1 es.reverse s2 (.val vs) c1 (c2 + 1)
      h1 (by simp)
    have hclockT : true →
        ({ s2 with clock := c2 + 1 }).clock ≠ 0 := by
      intro _
      simp
    exact ⟨c1 + (c2 + 1), BigStepEvaluate.appForceErr true env op es vs
      { s1 with clock := c1 + (c2 + 1) } { s2 with clock := c2 + 1 }
      f env' e { s3 with clock := 0 } err h1' hclass hthunk happ hclockT h2⟩
  case appForceUpdateNone =>
    intro ck env op es vs s1 s2 f env' e s3 vs2 hlist hclass hthunk happ
      hclock heval hupdate hlist_ih heval_ih hckF
    obtain ⟨c1, h1⟩ := hlist_ih hckF
    obtain ⟨c2, h2⟩ := heval_ih hckF
    simp only [hckF, ite_false] at h2
    have h1' := liftAddClockList env s1 es.reverse s2 (.val vs) c1 (c2 + 1)
      h1 (by simp)
    have hclockT : true →
        ({ s2 with clock := c2 + 1 }).clock ≠ 0 := by
      intro _
      simp
    exact ⟨c1 + (c2 + 1), BigStepEvaluate.appForceUpdateNone true env op es vs
      { s1 with clock := c1 + (c2 + 1) } { s2 with clock := c2 + 1 }
      f env' e { s3 with clock := 0 } vs2 h1' hclass hthunk happ hclockT h2
      hupdate⟩
  case appForceUpdateSome =>
    intro ck env op es vs s1 s2 f env' e s3 vs2 refs hlist hclass hthunk
      happ hclock heval hupdate hlist_ih heval_ih hckF
    obtain ⟨c1, h1⟩ := hlist_ih hckF
    obtain ⟨c2, h2⟩ := heval_ih hckF
    simp only [hckF, ite_false] at h2
    have h1' := liftAddClockList env s1 es.reverse s2 (.val vs) c1 (c2 + 1)
      h1 (by simp)
    have hclockT : true →
        ({ s2 with clock := c2 + 1 }).clock ≠ 0 := by
      intro _
      simp
    refine ⟨c1 + (c2 + 1), ?_⟩
    simpa [State.mk] using
      (BigStepEvaluate.appForceUpdateSome true env op es vs
        { s1 with clock := c1 + (c2 + 1) } { s2 with clock := c2 + 1 }
        f env' e { s3 with clock := 0 } vs2 refs h1' hclass hthunk happ
        hclockT h2 hupdate)
  case appBad =>
    intro ck env op es vs s1 s2 hlist happ hclass1 hclass2 hlist_ih hckF
    obtain ⟨c1, h1⟩ := hlist_ih hckF
    exact ⟨c1, BigStepEvaluate.appBad true env op es vs
      { s1 with clock := c1 } { s2 with clock := 0 } h1 happ hclass1 hclass2⟩
  case appErr =>
    intro ck env op es err s1 s2 hlist hlist_ih hckF
    obtain ⟨c1, h1⟩ := hlist_ih hckF
    exact ⟨c1, BigStepEvaluate.appErr true env op es err
      { s1 with clock := c1 } { s2 with clock := 0 } h1⟩
  case logExp =>
    intro ck env op e1 e2 v e' bv s1 s2 he1 hlog he2
      he1_ih he2_ih hckF
    obtain ⟨c1, h1⟩ := he1_ih hckF
    obtain ⟨c2, h2⟩ := he2_ih hckF
    have h1' := liftAddClock env s1 e1 s2 (.val v) c1 c2 h1 (by simp)
    exact ⟨c1 + c2, BigStepEvaluate.logExp true env op e1 e2 v e'
      ({ bv.1 with clock := 0 }, bv.2) { s1 with clock := c1 + c2 }
      { s2 with clock := c2 } h1' hlog h2⟩
  case logVal =>
    intro ck env op e1 e2 v bv s1 s2 he1 hlog he1_ih hckF
    obtain ⟨c1, h1⟩ := he1_ih hckF
    exact ⟨c1, BigStepEvaluate.logVal true env op e1 e2 v bv
      { s1 with clock := c1 } { s2 with clock := 0 } h1 hlog⟩
  case logNone =>
    intro ck env op e1 e2 v s1 s2 he1 hlog he1_ih hckF
    obtain ⟨c1, h1⟩ := he1_ih hckF
    exact ⟨c1, BigStepEvaluate.logNone true env op e1 e2 v
      { s1 with clock := c1 } { s2 with clock := 0 } h1 hlog⟩
  case logErr =>
    intro ck env op e1 e2 err s s' he1 he1_ih hckF
    obtain ⟨c1, h1⟩ := he1_ih hckF
    exact ⟨c1, BigStepEvaluate.logErr true env op e1 e2 err
      { s with clock := c1 } { s' with clock := 0 } h1⟩
  case ifExp =>
    intro ck env e1 e2 e3 v e' bv s1 s2 he1 hif he2
      he1_ih he2_ih hckF
    obtain ⟨c1, h1⟩ := he1_ih hckF
    obtain ⟨c2, h2⟩ := he2_ih hckF
    have h1' := liftAddClock env s1 e1 s2 (.val v) c1 c2 h1 (by simp)
    exact ⟨c1 + c2, BigStepEvaluate.ifExp true env e1 e2 e3 v e'
      ({ bv.1 with clock := 0 }, bv.2) { s1 with clock := c1 + c2 }
      { s2 with clock := c2 } h1' hif h2⟩
  case ifNone =>
    intro ck env e1 e2 e3 v s1 s2 he1 hif he1_ih hckF
    obtain ⟨c1, h1⟩ := he1_ih hckF
    exact ⟨c1, BigStepEvaluate.ifNone true env e1 e2 e3 v
      { s1 with clock := c1 } { s2 with clock := 0 } h1 hif⟩
  case ifErr =>
    intro ck env e1 e2 e3 err s s' he1 he1_ih hckF
    obtain ⟨c1, h1⟩ := he1_ih hckF
    exact ⟨c1, BigStepEvaluate.ifErr true env e1 e2 e3 err
      { s with clock := c1 } { s' with clock := 0 } h1⟩
  case matMatch =>
    intro ck env e pes v bv s1 s2 heval hmatch hcan
      heval_ih hmatch_ih hckF
    obtain ⟨c1, h1⟩ := heval_ih hckF
    obtain ⟨c2, h2⟩ := hmatch_ih hckF
    have h1' := liftAddClock env s1 e s2 (.val v) c1 c2 h1 (by simp)
    exact ⟨c1 + c2, BigStepEvaluate.matMatch true env e pes v
      ({ bv.1 with clock := 0 }, bv.2) { s1 with clock := c1 + c2 }
      { s2 with clock := c2 } h1' h2 hcan⟩
  case matErr =>
    intro ck env e pes err s s' heval heval_ih hckF
    obtain ⟨c1, h1⟩ := heval_ih hckF
    exact ⟨c1, BigStepEvaluate.matErr true env e pes err
      { s with clock := c1 } { s' with clock := 0 } h1⟩
  case matNoMatch =>
    intro ck env e pes v s1 s2 heval hcan heval_ih hckF
    obtain ⟨c1, h1⟩ := heval_ih hckF
    exact ⟨c1, BigStepEvaluate.matNoMatch true env e pes v
      { s1 with clock := c1 } { s2 with clock := 0 } h1 hcan⟩
  case letExp =>
    intro ck env n e1 e2 v bv s1 s2 he1 he2 he1_ih he2_ih hckF
    obtain ⟨c1, h1⟩ := he1_ih hckF
    obtain ⟨c2, h2⟩ := he2_ih hckF
    have h1' := liftAddClock env s1 e1 s2 (.val v) c1 c2 h1 (by simp)
    exact ⟨c1 + c2, BigStepEvaluate.letExp true env n e1 e2 v
      ({ bv.1 with clock := 0 }, bv.2) { s1 with clock := c1 + c2 }
      { s2 with clock := c2 } h1' h2⟩
  case letErr =>
    intro ck env n e1 e2 err s s' he1 he1_ih hckF
    obtain ⟨c1, h1⟩ := he1_ih hckF
    exact ⟨c1, BigStepEvaluate.letErr true env n e1 e2 err
      { s with clock := c1 } { s' with clock := 0 } h1⟩
  case letrecOk =>
    intro ck env funs e bv s hdistinct heval heval_ih hckF
    obtain ⟨c1, h1⟩ := heval_ih hckF
    exact ⟨c1, BigStepEvaluate.letrecOk true env funs e
      ({ bv.1 with clock := 0 }, bv.2) { s with clock := c1 }
      hdistinct h1⟩
  case letrecBad =>
    intro ck env funs e s hdistinct hckF
    exact ⟨0, BigStepEvaluate.letrecBad true env funs e
      { s with clock := 0 } hdistinct⟩
  case tannot =>
    intro ck env e t s bv heval heval_ih hckF
    obtain ⟨c1, h1⟩ := heval_ih hckF
    exact ⟨c1, BigStepEvaluate.tannot true env e t { s with clock := c1 }
      ({ bv.1 with clock := 0 }, bv.2) h1⟩
  case lannot =>
    intro ck env e l s bv heval heval_ih hckF
    obtain ⟨c1, h1⟩ := heval_ih hckF
    exact ⟨c1, BigStepEvaluate.lannot true env e l { s with clock := c1 }
      ({ bv.1 with clock := 0 }, bv.2) h1⟩
  case nil =>
    intro ck env s hckF
    exact ⟨0, BigStepEvaluateList.nil true env { s with clock := 0 }⟩
  case consVal =>
    intro ck env e es v vs s1 s2 s3 he hlist he_ih hlist_ih hckF
    obtain ⟨c1, h1⟩ := he_ih hckF
    obtain ⟨c2, h2⟩ := hlist_ih hckF
    have h1' := liftAddClock env s1 e s2 (.val v) c1 c2 h1 (by simp)
    exact ⟨c1 + c2, BigStepEvaluateList.consVal true env e es v vs
      { s1 with clock := c1 + c2 } { s2 with clock := c2 }
      { s3 with clock := 0 } h1' h2⟩
  case consErr =>
    intro ck env e es err s s' he he_ih hckF
    obtain ⟨c1, h1⟩ := he_ih hckF
    exact ⟨c1, BigStepEvaluateList.consErr true env e es err
      { s with clock := c1 } { s' with clock := 0 } h1⟩
  case consTailErr =>
    intro ck env e es v err s1 s2 s3 he hlist he_ih hlist_ih hckF
    obtain ⟨c1, h1⟩ := he_ih hckF
    obtain ⟨c2, h2⟩ := hlist_ih hckF
    have h1' := liftAddClock env s1 e s2 (.val v) c1 c2 h1 (by simp)
    exact ⟨c1 + c2, BigStepEvaluateList.consTailErr true env e es v err
      { s1 with clock := c1 + c2 } { s2 with clock := c2 }
      { s3 with clock := 0 } h1' h2⟩
  case nil =>
    intro ck env v err_v s hckF
    exact ⟨0, BigStepEvaluateMatch.nil true env v err_v
      { s with clock := 0 }⟩
  case consMatch =>
    intro ck env env' v p pes e bv err_v s hdistinct hmatch heval heval_ih
      hckF
    obtain ⟨c1, h1⟩ := heval_ih hckF
    exact ⟨c1, BigStepEvaluateMatch.consMatch true env env' v p pes e
      ({ bv.1 with clock := 0 }, bv.2) err_v { s with clock := c1 }
      hdistinct hmatch h1⟩
  case consNoMatch =>
    intro ck env v p e pes bv s err_v hdistinct hmatch hrest hrest_ih hckF
    obtain ⟨c1, h1⟩ := hrest_ih hckF
    exact ⟨c1, BigStepEvaluateMatch.consNoMatch true env v p e pes
      ({ bv.1 with clock := 0 }, bv.2) { s with clock := c1 } err_v
      hdistinct hmatch h1⟩
  case consTypeError =>
    intro ck env v p e pes s err_v hmatch hckF
    exact ⟨0, BigStepEvaluateMatch.consTypeError true env v p e pes
      { s with clock := 0 } err_v hmatch⟩
  case consBadBindings =>
    intro ck env v p e pes s err_v hdistinct hckF
    exact ⟨0, BigStepEvaluateMatch.consBadBindings true env v p e pes
      { s with clock := 0 } err_v hdistinct⟩
))

private theorem bigStepEvaluateAddClock {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
      (r1 : State σ × Result Value Value),
      BigStepEvaluate ck env s e r1 →
      ck = false →
        ∃ c, BigStepEvaluate true env { s with clock := c } e
          ({ r1.1 with clock := 0 }, r1.2) := by
  intro ck env s e r1 h
  apply BigStepEvaluate.rec
    (motive_1 := fun ck env s e r1 _ =>
      ck = false →
        ∃ c, BigStepEvaluate true env { s with clock := c } e
          ({ r1.1 with clock := 0 }, r1.2))
    (motive_2 := fun ck env s es r1 _ =>
      ck = false →
        ∃ c, BigStepEvaluateList true env { s with clock := c } es
          ({ r1.1 with clock := 0 }, r1.2))
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ck = false →
        ∃ c, BigStepEvaluateMatch true env { s with clock := c } v pes err_v
          ({ r1.1 with clock := 0 }, r1.2))
  bigClockAddClockCases
  case t => exact h

private theorem bigStepEvaluateListAddClock {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
      (es : List AstHOL.Exp) (r1 : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r1 →
      ck = false →
        ∃ c, BigStepEvaluateList true env { s with clock := c } es
          ({ r1.1 with clock := 0 }, r1.2) := by
  intro ck env s es r1 h
  apply BigStepEvaluateList.rec
    (motive_1 := fun ck env s e r1 _ =>
      ck = false →
        ∃ c, BigStepEvaluate true env { s with clock := c } e
          ({ r1.1 with clock := 0 }, r1.2))
    (motive_2 := fun ck env s es r1 _ =>
      ck = false →
        ∃ c, BigStepEvaluateList true env { s with clock := c } es
          ({ r1.1 with clock := 0 }, r1.2))
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ck = false →
        ∃ c, BigStepEvaluateMatch true env { s with clock := c } v pes err_v
          ({ r1.1 with clock := 0 }, r1.2))
  bigClockAddClockCases
  case t => exact h

private theorem bigStepEvaluateMatchAddClock {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r1 : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r1 →
      ck = false →
        ∃ c, BigStepEvaluateMatch true env { s with clock := c } v pes err_v
          ({ r1.1 with clock := 0 }, r1.2) := by
  intro ck env s v pes err_v r1 h
  apply BigStepEvaluateMatch.rec
    (motive_1 := fun ck env s e r1 _ =>
      ck = false →
        ∃ c, BigStepEvaluate true env { s with clock := c } e
          ({ r1.1 with clock := 0 }, r1.2))
    (motive_2 := fun ck env s es r1 _ =>
      ck = false →
        ∃ c, BigStepEvaluateList true env { s with clock := c } es
          ({ r1.1 with clock := 0 }, r1.2))
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ck = false →
        ∃ c, BigStepEvaluateMatch true env { s with clock := c } v pes err_v
          ({ r1.1 with clock := 0 }, r1.2))
  bigClockAddClockCases
  case t => exact h

/-- HOL `add_clock` (`bigClockScript.sml:254-324`, `[local]`).
    Proof-length note: HOL's proof is 50 lines; this port is about 7.5x that
    with the three private add-clock helpers and the shared file-local macro
    `bigClockAddClockCases` counted (14 own lines), because every evaluation
    branch constructs its clock witness explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "add_clock" 254]
theorem addClock {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
        (r1 : State σ × Result Value Value),
      BigStepEvaluate ck env s e r1 →
        ∀ (s' : State σ) (r' : Result Value Value),
          (r1 = (s', r')) ∧ ck = false →
            ∃ c : Nat, BigStepEvaluate true env { s with clock := c } e
              ({ s' with clock := 0 }, r')) ∧
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
        (es : List AstHOL.Exp) (r1 : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r1 →
        ∀ (s' : State σ) (r' : Result (List Value) Value),
          (r1 = (s', r')) ∧ ck = false →
            ∃ c : Nat, BigStepEvaluateList true env { s with clock := c } es
              ({ s' with clock := 0 }, r')) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r1 : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r1 →
        ∀ (s' : State σ) (r' : Result Value Value),
          (r1 = (s', r')) ∧ ck = false →
            ∃ c : Nat,
              BigStepEvaluateMatch true env { s with clock := c } v pes err_v
                ({ s' with clock := 0 }, r') := by
  constructor
  · intro ck env s e r1 h s' r' hr
    obtain ⟨hreq, hck⟩ := hr
    cases hreq
    exact bigStepEvaluateAddClock ck env s e (s', r') h hck
  constructor
  · intro ck env s es r1 h s' r' hr
    obtain ⟨hreq, hck⟩ := hr
    cases hreq
    exact bigStepEvaluateListAddClock ck env s es (s', r') h hck
  · intro ck env s v pes err_v r1 h s' r' hr
    obtain ⟨hreq, hck⟩ := hr
    cases hreq
    exact bigStepEvaluateMatchAddClock ck env s v pes err_v (s', r') h hck

private theorem bigStepEvaluateClockMonotone {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
      (r1 : State σ × Result Value Value),
      BigStepEvaluate ck env s e r1 →
      ck = true → r1.1.clock ≤ s.clock := by
  intro ck env s e r1 h
  apply BigStepEvaluate.rec
    (motive_1 := fun ck env s e r1 _ =>
      ck = true → r1.1.clock ≤ s.clock)
    (motive_2 := fun ck env s es r1 _ =>
      ck = true → r1.1.clock ≤ s.clock)
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ck = true → r1.1.clock ≤ s.clock)
  all_goals
    intros
    try grind [doApp_not_timeout]
  case t => exact h

private theorem bigStepEvaluateListClockMonotone {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
      (es : List AstHOL.Exp) (r1 : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r1 →
      ck = true → r1.1.clock ≤ s.clock := by
  intro ck env s es r1 h
  apply BigStepEvaluateList.rec
    (motive_1 := fun ck env s e r1 _ =>
      ck = true → r1.1.clock ≤ s.clock)
    (motive_2 := fun ck env s es r1 _ =>
      ck = true → r1.1.clock ≤ s.clock)
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ck = true → r1.1.clock ≤ s.clock)
  all_goals
    intros
    try grind [doApp_not_timeout]
  case t => exact h

private theorem bigStepEvaluateMatchClockMonotone {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r1 : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r1 →
      ck = true → r1.1.clock ≤ s.clock := by
  intro ck env s v pes err_v r1 h
  apply BigStepEvaluateMatch.rec
    (motive_1 := fun ck env s e r1 _ =>
      ck = true → r1.1.clock ≤ s.clock)
    (motive_2 := fun ck env s es r1 _ =>
      ck = true → r1.1.clock ≤ s.clock)
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ck = true → r1.1.clock ≤ s.clock)
  all_goals
    intros
    try grind [doApp_not_timeout]
  case t => exact h

/-- HOL `clock_monotone` (`bigClockScript.sml:326-350`, `[local]`).
    Proof-length note: HOL's proof is 4 lines; this port is about 12.5x that
    with the three private clock-monotone helpers counted (14 own lines),
    because each relation is handled by a separate recursor application. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "clock_monotone" 326]
theorem clockMonotone {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
        (r1 : State σ × Result Value Value),
      BigStepEvaluate ck env s e r1 →
        ∀ (s' : State σ) (r' : Result Value Value),
          (r1 = (s', r')) ∧ ck = true → s'.clock ≤ s.clock) ∧
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
        (es : List AstHOL.Exp) (r1 : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r1 →
        ∀ (s' : State σ) (r' : Result (List Value) Value),
          (r1 = (s', r')) ∧ ck = true → s'.clock ≤ s.clock) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r1 : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r1 →
        ∀ (s' : State σ) (r' : Result Value Value),
          (r1 = (s', r')) ∧ ck = true → s'.clock ≤ s.clock := by
  constructor
  · intro ck env s e r1 h s' r' hr
    obtain ⟨hreq, hck⟩ := hr
    cases hreq
    exact bigStepEvaluateClockMonotone ck env s e (s', r') h hck
  constructor
  · intro ck env s es r1 h s' r' hr
    obtain ⟨hreq, hck⟩ := hr
    cases hreq
    exact bigStepEvaluateListClockMonotone ck env s es (s', r') h hck
  · intro ck env s v pes err_v r1 h s' r' hr
    obtain ⟨hreq, hck⟩ := hr
    cases hreq
    exact bigStepEvaluateMatchClockMonotone ck env s v pes err_v (s', r') h hck

/-- HOL `with_same_clock` (`bigClockScript.sml:352-356`, `[local]`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "with_same_clock" 352]
theorem withSameClock {σ : Type} (s : State σ) :
    ({ s with clock := s.clock } : State σ) = s := by
  cases s
  rfl

/-- HOL `big_clocked_unclocked_equiv`
    (`bigClockScript.sml:358-367`).
    Proof-length note: HOL's proof is 2 lines; this port is about 8x that
    (16 own lines), because the two directions explicitly assemble the
    clock-change witnesses and state updates. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "big_clocked_unclocked_equiv" 358]
theorem bigClockedUnclockedEquiv {σ : Type} :
    ∀ (s : State σ) (env : SemEnv Value) (e : AstHOL.Exp)
      (s' : State σ) (r1 : Result Value Value),
      BigStepEvaluate false env s e (s', r1) ↔
        ∃ c : Nat, BigStepEvaluate true env { s with clock := c } e
            ({ s' with clock := 0 }, r1) ∧
          r1 ≠ .err (.abort .timeoutError) ∧ s.clock = s'.clock := by
  intro s env e s' r1
  constructor
  · intro h
    have hunch := bigUnclockedUnchanged.1 false env s e (s', r1) h rfl
    obtain ⟨c, hc⟩ := addClock.1 false env s e (s', r1) h s' r1 ⟨rfl, rfl⟩
    exact ⟨c, hc, hunch.1, hunch.2⟩
  · rintro ⟨c, hc, hne, hceq⟩
    have hrel := bigUnclockedIgnore.1 true env { s with clock := c } e
      ({ s' with clock := 0 }, r1) hc s.clock ({ s' with clock := 0 }) r1
      ⟨rfl, hne⟩
    have h1 : ({ { s with clock := c } with clock := s.clock } : State σ) = s := by
      rw [withClockWithClock]
    have h2 : ({ { s' with clock := 0 } with clock := s.clock } : State σ) = s' := by
      rw [withClockWithClock, hceq]
    rw [h1, h2] at hrel
    exact hrel

/-- HOL `big_clocked_unclocked_equiv_list`
    (`bigClockScript.sml:369-379`).
    Proof-length note: HOL's proof is 3 lines; this port is about 5.3x that
    (16 own lines), because the two directions explicitly assemble the
    clock-change witnesses and list-result state updates. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "big_clocked_unclocked_equiv_list" 369]
theorem bigClockedUnclockedEquivList {σ : Type} :
    ∀ (s : State σ) (env : SemEnv Value) (es : List AstHOL.Exp)
      (s' : State σ) (r1 : Result (List Value) Value),
      BigStepEvaluateList false env s es (s', r1) ↔
        ∃ c : Nat, BigStepEvaluateList true env { s with clock := c } es
            ({ s' with clock := 0 }, r1) ∧
          r1 ≠ .err (.abort .timeoutError) ∧ s.clock = s'.clock := by
  intro s env es s' r1
  constructor
  · intro h
    have hunch := bigUnclockedUnchanged.2.1 false env s es (s', r1) h rfl
    obtain ⟨c, hc⟩ := addClock.2.1 false env s es (s', r1) h s' r1 ⟨rfl, rfl⟩
    exact ⟨c, hc, hunch.1, hunch.2⟩
  · rintro ⟨c, hc, hne, hceq⟩
    have hrel := bigUnclockedIgnore.2.1 true env { s with clock := c } es
      ({ s' with clock := 0 }, r1) hc s.clock ({ s' with clock := 0 }) r1
      ⟨rfl, hne⟩
    have h1 : ({ { s with clock := c } with clock := s.clock } : State σ) = s := by
      rw [withClockWithClock]
    have h2 : ({ { s' with clock := 0 } with clock := s.clock } : State σ) = s' := by
      rw [withClockWithClock, hceq]
    rw [h1, h2] at hrel
    exact hrel


private theorem listSizeHOL_append {α : Type} (f : α → Nat) (xs ys : List α) :
    listSizeHOL f (xs ++ ys) = listSizeHOL f xs + listSizeHOL f ys := by
  induction xs with
  | nil => simp [listSizeHOL]
  | cons x xs ih =>
      simp only [List.cons_append, listSizeHOL, ih]
      omega

private theorem listSizeHOL_reverse {α : Type} (f : α → Nat) (xs : List α) :
    listSizeHOL f xs.reverse = listSizeHOL f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.reverse_cons, listSizeHOL_append, ih]
      simp only [listSizeHOL]
      omega

private theorem exp6SizeHOL_eq_listSize (l : List AstHOL.Exp) :
    exp6SizeHOL l = listSizeHOL expSizeHOL l := by
  induction l with
  | nil => rfl
  | cons h t ih =>
      simp only [exp6SizeHOL, listSizeHOL, ih]
      omega

private theorem exp6SizeHOL_reverse (l : List AstHOL.Exp) :
    exp6SizeHOL l.reverse = exp6SizeHOL l := by
  rw [exp6SizeHOL_eq_listSize, exp6SizeHOL_eq_listSize, listSizeHOL_reverse]

private theorem expSizeHOL_con_reverse (cn : Option (Ident ModN ConN))
    (l : List AstHOL.Exp) :
    expSizeHOL (.con cn l.reverse) = expSizeHOL (.con cn l) := by
  simp only [expSizeHOL, exp6SizeHOL_reverse]

private theorem expSizeHOL_app_reverse (op : Op) (l : List AstHOL.Exp) :
    expSizeHOL (.app op l.reverse) = expSizeHOL (.app op l) := by
  simp only [expSizeHOL, exp6SizeHOL_reverse]

private theorem expSizeHOL_con_head_lt (cn : Option (Ident ModN ConN))
    (h : AstHOL.Exp) (t : List AstHOL.Exp) :
    expSizeHOL h < expSizeHOL (.con cn (h :: t)) := by
  simp only [expSizeHOL, exp6SizeHOL]
  omega

private theorem expSizeHOL_con_tail_lt (cn : Option (Ident ModN ConN))
    (h : AstHOL.Exp) (t : List AstHOL.Exp) :
    expSizeHOL (.con cn t) < expSizeHOL (.con cn (h :: t)) := by
  simp only [expSizeHOL, exp6SizeHOL]
  omega

private theorem expSizeHOL_app_head_lt (op : Op) (h : AstHOL.Exp) (t : List AstHOL.Exp) :
    expSizeHOL h < expSizeHOL (.app op (h :: t)) := by
  simp only [expSizeHOL, exp6SizeHOL]
  omega

private theorem expSizeHOL_app_tail_lt (op : Op) (h : AstHOL.Exp) (t : List AstHOL.Exp) :
    expSizeHOL (.app op t) < expSizeHOL (.app op (h :: t)) := by
  simp only [expSizeHOL, exp6SizeHOL]
  omega

private theorem exp3SizeHOL_eq_listSize (l : List (Pat × AstHOL.Exp)) :
    exp3SizeHOL l = listSizeHOL (pairSizeHOL patSize expSizeHOL) l := by
  induction l with
  | nil => simp [exp3SizeHOL, listSizeHOL]
  | cons clause rest ih =>
      rcases clause with ⟨p, e⟩
      simp only [exp3SizeHOL, exp5SizeHOL, listSizeHOL, pairSizeHOL, ih]
      omega

private theorem expSizeHOL_mat_eq (e : AstHOL.Exp) (l : List (Pat × AstHOL.Exp)) :
    expSizeHOL (.mat e l) =
      expSizeHOL e + (listSizeHOL (pairSizeHOL patSize expSizeHOL) l + 1) := by
  simp only [expSizeHOL, exp3SizeHOL_eq_listSize]
  omega

private theorem expSizeHOL_handle_eq (e : AstHOL.Exp) (l : List (Pat × AstHOL.Exp)) :
    expSizeHOL (.handle e l) =
      expSizeHOL e + (listSizeHOL (pairSizeHOL patSize expSizeHOL) l + 1) := by
  simp only [expSizeHOL, exp3SizeHOL_eq_listSize]
  omega

private theorem expSizeHOL_mat_tail_lt (e' : AstHOL.Exp) (p : Pat) (e : AstHOL.Exp)
    (rest : List (Pat × AstHOL.Exp)) :
    expSizeHOL (.mat e' rest) < expSizeHOL (.mat e' ((p, e) :: rest)) := by
  simp only [expSizeHOL_mat_eq, listSizeHOL, pairSizeHOL]
  omega

private theorem expSizeHOL_mat_head_lt (e' : AstHOL.Exp) (p : Pat) (e : AstHOL.Exp)
    (rest : List (Pat × AstHOL.Exp)) :
    expSizeHOL e < expSizeHOL (.mat e' ((p, e) :: rest)) := by
  simp only [expSizeHOL_mat_eq, listSizeHOL, pairSizeHOL]
  omega

/-- HOL `wf_lem` (`bigClockScript.sml:381-387`, `[local]`).
    Proof-length note: HOL's proof is 3 lines; this port is about 4.3x that
    (13 own lines), because it constructs the well-founded Nat and expression
    measures separately and transfers the lexicographic relation. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml" "wf_lem" 381]
theorem wfLem :
    WellFounded (holLex (fun (a b : Nat) => a < b)
      (fun (a b : AstHOL.Exp) => expSizeHOL a < expSizeHOL b)) := by
  have hnat : WellFounded (fun (a b : Nat) => a < b) := Nat.lt_wfRel.wf
  have hexp : WellFounded (fun (a b : AstHOL.Exp) => expSizeHOL a < expSizeHOL b) :=
    InvImage.wf expSizeHOL hnat
  let hnatRel : WellFoundedRelation Nat := ⟨fun (a b : Nat) => a < b, hnat⟩
  let hexpRel : WellFoundedRelation AstHOL.Exp :=
    ⟨fun (a b : AstHOL.Exp) => expSizeHOL a < expSizeHOL b, hexp⟩
  have hlex : WellFounded (Prod.Lex (fun (a b : Nat) => a < b)
      (fun (a b : AstHOL.Exp) => expSizeHOL a < expSizeHOL b)) :=
    (Prod.lex hnatRel hexpRel).wf
  refine Subrelation.wf (r := Prod.Lex (fun (a b : Nat) => a < b)
      (fun (a b : AstHOL.Exp) => expSizeHOL a < expSizeHOL b)) ?_ hlex
  intro p q hpq
  exact Prod.lex_def.mpr (by simpa [holLex] using hpq)

/-- HOL `ind` (`bigClockScript.sml:389-390`, `[local]`): the derived
    well-founded induction principle over `(count, exp_size exp)`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml" "ind" 389]
theorem expInd :
    ∀ (P : Nat × AstHOL.Exp → Prop),
      (∀ (x : Nat × AstHOL.Exp),
        (∀ (y : Nat × AstHOL.Exp),
          holLex (fun (a b : Nat) => a < b)
            (fun (a b : AstHOL.Exp) => expSizeHOL a < expSizeHOL b) y x → P y) → P x) →
      ∀ (x : Nat × AstHOL.Exp), P x := by
  intro P h x
  exact WellFounded.induction wfLem x h

/-- HOL `eval_list_total` (`bigClockScript.sml:392-420`, `[local]`).
    Proof-length note: HOL's proof is 18 lines; this port is about 2.8x that
    with the private size-comparison helpers counted (51 total lines), because
    the tail bound and clock monotonicity are derived explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "eval_list_total" 392]
theorem evalListTotal {σ : Type} :
    ∀ (s : State σ) (env : SemEnv Value) (l : List AstHOL.Exp)
      (i : Option (Ident ModN ConN)) (count' : Nat),
      (∀ (p_1 : Nat) (p_2 : AstHOL.Exp),
        p_1 < count' ∨ p_1 = count' ∧
            expSizeHOL p_2 < expSizeHOL (.con i l) →
          ∀ (s' : State σ) (env' : SemEnv Value),
            ∃ (s1 : State σ) (r1 : Result Value Value),
              BigStepEvaluate true env' { s' with clock := p_1 } p_2 (s1, r1)) →
      ∃ (s2 : State σ) (r2 : Result (List Value) Value),
        BigStepEvaluateList true env { s with clock := count' } l (s2, r2) := by
  intro s env l i count'
  induction l generalizing s env count' with
  | nil =>
      intro _hprem
      exact ⟨{ s with clock := count' }, .val [],
        BigStepEvaluateList.nil true env { s with clock := count' }⟩
  | cons h t ih =>
      intro hprem
      have hhlt : expSizeHOL h < expSizeHOL (.con i (h :: t)) :=
        expSizeHOL_con_head_lt i h t
      obtain ⟨s1, r1, he⟩ := hprem count' h (Or.inr ⟨rfl, hhlt⟩) s env
      cases r1 with
      | err err =>
          exact ⟨s1, .err err,
            BigStepEvaluateList.consErr true env h t err
              { s with clock := count' } s1 he⟩
      | val v =>
          have hclk : s1.clock ≤ count' := by
            simpa using clockMonotone.1 true env { s with clock := count' } h
              (s1, .val v) he s1 (.val v) ⟨rfl, rfl⟩
          have hpremT : ∀ (p1 : Nat) (p2 : AstHOL.Exp),
              p1 < s1.clock ∨ p1 = s1.clock ∧
                  expSizeHOL p2 < expSizeHOL (.con i t) →
                ∀ (s' : State σ) (env' : SemEnv Value),
                  ∃ (s1' : State σ) (r1' : Result Value Value),
                    BigStepEvaluate true env' { s' with clock := p1 } p2
                      (s1', r1') := by
            intro p1 p2 hcond s' env'
            refine hprem p1 p2 ?_ s' env'
            rcases hcond with hlt | ⟨heq, hsz⟩
            · exact Or.inl (by omega)
            · rcases Nat.lt_or_eq_of_le hclk with hlt | hEq
              · exact Or.inl (by omega)
              · refine Or.inr ⟨by omega, ?_⟩
                have hltTail := expSizeHOL_con_tail_lt i h t
                omega
          obtain ⟨s2, r2, ht⟩ := ih s1 env s1.clock hpremT
          have ht' : BigStepEvaluateList true env s1 t (s2, r2) := ht
          cases r2 with
          | val vs =>
              exact ⟨s2, .val (v :: vs),
                BigStepEvaluateList.consVal true env h t v vs
                  { s with clock := count' } s1 s2 he ht'⟩
          | err err =>
              exact ⟨s2, .err err,
                BigStepEvaluateList.consTailErr true env h t v err
                  { s with clock := count' } s1 s2 he ht'⟩

/-- HOL `eval_list_total_app` (`bigClockScript.sml:422-449`, `[local]`).
    Proof-length note: HOL's proof is 17 lines; this port is about 3x that
    with the private size-comparison helpers counted (51 total lines), because
    the tail bound and clock monotonicity are derived explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "eval_list_total_app" 422]
theorem evalListTotalApp {σ α : Type} :
    ∀ (s : State σ) (env : SemEnv Value) (es : List AstHOL.Exp)
      (_i : α) (count' : Nat) (op : Op),
      (∀ (p_1 : Nat) (p_2 : AstHOL.Exp),
        p_1 < count' ∨ p_1 = count' ∧
            expSizeHOL p_2 < expSizeHOL (.app op es) →
          ∀ (s' : State σ) (env' : SemEnv Value),
            ∃ (s1 : State σ) (r1 : Result Value Value),
              BigStepEvaluate true env' { s' with clock := p_1 } p_2 (s1, r1)) →
      ∃ (s2 : State σ) (r2 : Result (List Value) Value),
        BigStepEvaluateList true env { s with clock := count' } es (s2, r2) := by
  intro s env es i count' op
  induction es generalizing s env count' with
  | nil =>
      intro _hprem
      exact ⟨{ s with clock := count' }, .val [],
        BigStepEvaluateList.nil true env { s with clock := count' }⟩
  | cons h t ih =>
      intro hprem
      have hhlt : expSizeHOL h < expSizeHOL (.app op (h :: t)) :=
        expSizeHOL_app_head_lt op h t
      obtain ⟨s1, r1, he⟩ := hprem count' h (Or.inr ⟨rfl, hhlt⟩) s env
      cases r1 with
      | err err =>
          exact ⟨s1, .err err,
            BigStepEvaluateList.consErr true env h t err
              { s with clock := count' } s1 he⟩
      | val v =>
          have hclk : s1.clock ≤ count' := by
            simpa using clockMonotone.1 true env { s with clock := count' } h
              (s1, .val v) he s1 (.val v) ⟨rfl, rfl⟩
          have hpremT : ∀ (p1 : Nat) (p2 : AstHOL.Exp),
              p1 < s1.clock ∨ p1 = s1.clock ∧
                  expSizeHOL p2 < expSizeHOL (.app op t) →
                ∀ (s' : State σ) (env' : SemEnv Value),
                  ∃ (s1' : State σ) (r1' : Result Value Value),
                    BigStepEvaluate true env' { s' with clock := p1 } p2
                      (s1', r1') := by
            intro p1 p2 hcond s' env'
            refine hprem p1 p2 ?_ s' env'
            rcases hcond with hlt | ⟨heq, hsz⟩
            · exact Or.inl (by omega)
            · rcases Nat.lt_or_eq_of_le hclk with hlt | hEq
              · exact Or.inl (by omega)
              · refine Or.inr ⟨by omega, ?_⟩
                have hltTail := expSizeHOL_app_tail_lt op h t
                omega
          obtain ⟨s2, r2, ht⟩ := ih s1 env s1.clock hpremT
          have ht' : BigStepEvaluateList true env s1 t (s2, r2) := ht
          cases r2 with
          | val vs =>
              exact ⟨s2, .val (v :: vs),
                BigStepEvaluateList.consVal true env h t v vs
                  { s with clock := count' } s1 s2 he ht'⟩
          | err err =>
              exact ⟨s2, .err err,
                BigStepEvaluateList.consTailErr true env h t v err
                  { s with clock := count' } s1 s2 he ht'⟩

/-- HOL `eval_match_total` (`bigClockScript.sml:451-487`, `[local]`).
    Proof-length note: HOL's proof is 25 lines; this port is about 2.4x that
    with the private match-size helpers counted (61 total lines), because the
    pattern-match result, binding disjointness, and premise bounds are split
    explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "eval_match_total" 451]
theorem evalMatchTotal {σ α : Type} :
    ∀ (s : State σ) (env : SemEnv Value) (l : List (Pat × AstHOL.Exp))
      (_i : α) (count' : Nat) (v : Value) (err_v : Value) (e' : AstHOL.Exp),
      (∀ (p_1 : Nat) (p_2 : AstHOL.Exp),
        p_1 < count' ∨ p_1 = count' ∧
            expSizeHOL p_2 < expSizeHOL (.mat e' l) →
          ∀ (s' : State σ) (env' : SemEnv Value),
            ∃ (s1 : State σ) (r1 : Result Value Value),
              BigStepEvaluate true env' { s' with clock := p_1 } p_2 (s1, r1)) ∧
      s.clock ≤ count' →
      ∃ (s2 : State σ) (r2 : Result Value Value),
        BigStepEvaluateMatch true env s v l err_v (s2, r2) := by
  intro s env l i count' v err_v e'
  induction l generalizing s env count' with
  | nil =>
      intro _h
      exact ⟨s, .err (.raise err_v),
        BigStepEvaluateMatch.nil true env v err_v s⟩
  | cons clause rest ih =>
      rcases clause with ⟨p, e⟩
      intro h
      obtain ⟨hprem, hclock⟩ := h
      by_cases hdist : (patBindings p).Nodup
      · cases hm : pmatch env.c s.refs p v [] with
        | typeError =>
            exact ⟨s, .err (.abort .typeError),
              BigStepEvaluateMatch.consTypeError true env v p e rest s err_v hm⟩
        | «match» env' =>
            have hcond : s.clock < count' ∨ s.clock = count' ∧
                expSizeHOL e < expSizeHOL (.mat e' ((p, e) :: rest)) := by
              rcases Nat.lt_or_eq_of_le hclock with hlt | hEq
              · exact Or.inl hlt
              · exact Or.inr ⟨hEq, expSizeHOL_mat_head_lt e' p e rest⟩
            obtain ⟨s1, r1, he⟩ := hprem s.clock e hcond s
              { env with v := nsAppend (alistToNs env') env.v }
            have he' : BigStepEvaluate true
                { env with v := nsAppend (alistToNs env') env.v } s e (s1, r1) := he
            exact ⟨s1, r1,
              BigStepEvaluateMatch.consMatch true env env' v p rest e
                (s1, r1) err_v s hdist hm he'⟩
        | noMatch =>
            have hrestPrem : ∀ (p1 : Nat) (p2 : AstHOL.Exp),
                p1 < count' ∨ p1 = count' ∧
                    expSizeHOL p2 < expSizeHOL (.mat e' rest) →
                  ∀ (s' : State σ) (env'' : SemEnv Value),
                    ∃ (s1' : State σ) (r1' : Result Value Value),
                      BigStepEvaluate true env'' { s' with clock := p1 } p2
                        (s1', r1') := by
              intro p1 p2 hcond s' env''
              refine hprem p1 p2 ?_ s' env''
              rcases hcond with hlt | ⟨heq, hsz⟩
              · exact Or.inl hlt
              · refine Or.inr ⟨heq, ?_⟩
                have hltTail := expSizeHOL_mat_tail_lt e' p e rest
                omega
            obtain ⟨s2, r2, hrest⟩ := ih s env count' ⟨hrestPrem, hclock⟩
            exact ⟨s2, r2,
              BigStepEvaluateMatch.consNoMatch true env v p e rest
                (s2, r2) s err_v hdist hm hrest⟩
      · exact ⟨s, .err (.abort .typeError),
          BigStepEvaluateMatch.consBadBindings true env v p e rest s err_v hdist⟩

/-- HOL `eval_handle_total` (`bigClockScript.sml:489-525`, `[local]`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "eval_handle_total" 489]
theorem evalHandleTotal {σ α : Type} :
    ∀ (env : SemEnv Value) (s : State σ) (l : List (Pat × AstHOL.Exp))
      (_i : α) (count' : Nat) (v : Value) (err_v : Value) (e' : AstHOL.Exp),
      (∀ (p_1 : Nat) (p_2 : AstHOL.Exp),
        p_1 < count' ∨ p_1 = count' ∧
            expSizeHOL p_2 <
              expSizeHOL e' +
                (listSizeHOL (pairSizeHOL patSize expSizeHOL) l + 1) →
          ∀ (s' : State σ) (env' : SemEnv Value),
            ∃ (s1 : State σ) (r1 : Result Value Value),
              BigStepEvaluate true env' { s' with clock := p_1 } p_2 (s1, r1)) ∧
      s.clock ≤ count' →
      ∃ (s2 : State σ) (r2 : Result Value Value),
        BigStepEvaluateMatch true env s v l err_v (s2, r2) := by
  intro env s l i count' v err_v e' h
  have hbound := expSizeHOL_mat_eq e' l
  refine evalMatchTotal s env l i count' v err_v e' ⟨?_, h.2⟩
  intro p1 p2 hcond s' env'
  refine h.1 p1 p2 ?_ s' env'
  rcases hcond with hlt | ⟨heq, hsz⟩
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    rw [← hbound]
    exact hsz

/-- HOL `evaluate_raise_empty_ctor`
    (`bigClockScript.sml:527-535`, `[local]`).
    Proof-length note: HOL's proof is 4 lines; this port is about 2.8x that
    (11 own lines), because the constructor-arity check and build-conversion
    witness are assembled explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "evaluate_raise_empty_ctor" 527]
theorem evaluateRaiseEmptyCtor {σ α : Type} :
    ∀ (ck : Bool) (s : State σ) (env : SemEnv Value) (_x : α)
      (cn : Option (Ident ModN ConN)),
      ∃ err : ErrorResult Value,
        BigStepEvaluate ck env s (.raise (.con cn [])) (s, .err err) := by
  intro ck s env _x cn
  by_cases hcheck : doConCheck env.c cn 0 = true
  · obtain ⟨v, hv⟩ :=
      Flapjack.SemanticPrimitivesProps.doConCheck_buildConv env.c cn [] 0 hcheck
    refine ⟨.raise v, ?_⟩
    exact BigStepEvaluate.raiseRval ck env (.con cn []) s s v
      (BigStepEvaluate.conNone ck env cn [] [] s s v hcheck hv
        (BigStepEvaluateList.nil ck env s))
  · exact ⟨.abort .typeError,
      BigStepEvaluate.raiseRerr ck env (.con cn []) s s (.abort .typeError)
        (BigStepEvaluate.conBadCheck ck env cn [] s hcheck)⟩


private theorem expSizeHOL_raise_lt (e : AstHOL.Exp) :
    expSizeHOL e < expSizeHOL (.raise e) := by
  simp only [expSizeHOL]
  omega

private theorem expSizeHOL_handle_lt (e : AstHOL.Exp) (l : List (Pat × AstHOL.Exp)) :
    expSizeHOL e < expSizeHOL (.handle e l) := by
  simp only [expSizeHOL]
  omega

private theorem expSizeHOL_mat_body_lt (e : AstHOL.Exp)
    (l : List (Pat × AstHOL.Exp)) :
    expSizeHOL e < expSizeHOL (.mat e l) := by
  simp only [expSizeHOL]
  omega

private theorem expSizeHOL_log_left_lt (op : Lop) (e1 e2 : AstHOL.Exp) :
    expSizeHOL e1 < expSizeHOL (.log op e1 e2) := by
  simp only [expSizeHOL]
  omega

private theorem expSizeHOL_log_right_lt (op : Lop) (e1 e2 : AstHOL.Exp) :
    expSizeHOL e2 < expSizeHOL (.log op e1 e2) := by
  simp only [expSizeHOL]
  omega

private theorem expSizeHOL_if_first_lt (e1 e2 e3 : AstHOL.Exp) :
    expSizeHOL e1 < expSizeHOL (.if_ e1 e2 e3) := by
  simp only [expSizeHOL]
  omega

private theorem expSizeHOL_if_second_lt (e1 e2 e3 : AstHOL.Exp) :
    expSizeHOL e2 < expSizeHOL (.if_ e1 e2 e3) := by
  simp only [expSizeHOL]
  omega

private theorem expSizeHOL_if_third_lt (e1 e2 e3 : AstHOL.Exp) :
    expSizeHOL e3 < expSizeHOL (.if_ e1 e2 e3) := by
  simp only [expSizeHOL]
  omega

private theorem expSizeHOL_let_first_lt (n : Option VarN) (e1 e2 : AstHOL.Exp) :
    expSizeHOL e1 < expSizeHOL (.let_ n e1 e2) := by
  simp only [expSizeHOL]
  omega

private theorem expSizeHOL_let_second_lt (n : Option VarN) (e1 e2 : AstHOL.Exp) :
    expSizeHOL e2 < expSizeHOL (.let_ n e1 e2) := by
  simp only [expSizeHOL]
  omega

private theorem expSizeHOL_letrec_body_lt
    (funs : List (VarN × VarN × AstHOL.Exp)) (e : AstHOL.Exp) :
    expSizeHOL e < expSizeHOL (.letrec funs e) := by
  simp only [expSizeHOL]
  omega

private theorem expSizeHOL_tannot_body_lt (e : AstHOL.Exp) (t : AstT) :
    expSizeHOL e < expSizeHOL (.tannot e t) := by
  simp only [expSizeHOL]
  omega

private theorem expSizeHOL_lannot_body_lt (e : AstHOL.Exp) (l : Locs) :
    expSizeHOL e < expSizeHOL (.lannot e l) := by
  simp only [expSizeHOL]
  omega

private theorem clockCondOfLe {σ : Type} {s : State σ} {count : Nat}
    {e' e : AstHOL.Exp} (hclk : s.clock ≤ count)
    (hsz : expSizeHOL e' < expSizeHOL e) :
    s.clock < count ∨ s.clock = count ∧ expSizeHOL e' < expSizeHOL e := by
  rcases Nat.lt_or_eq_of_le hclk with hlt | hEq
  · exact Or.inl hlt
  · exact Or.inr ⟨hEq, hsz⟩

private theorem op_of_getOpClass_funApp (op : Op)
    (h : getOpClass op = .funApp) : op = .opapp := by
  cases op with
  | thunkOp t =>
      by_cases ht : t = .forceThunk
      · simp [getOpClass, ht] at h
      · simp [getOpClass, ht] at h
  | _ => simp [getOpClass] at h ⊢

private theorem op_of_getOpClass_force (op : Op)
    (h : getOpClass op = .force) : op = .thunkOp .forceThunk := by
  cases op with
  | thunkOp t =>
      simp [getOpClass] at h ⊢
      exact h
  | _ => simp [getOpClass] at h

private theorem op_of_getOpClass_evalOp (op : Op)
    (h : getOpClass op = .evalOp) : op = .eval := by
  cases op with
  | thunkOp t =>
      by_cases ht : t = .forceThunk
      · simp [getOpClass, ht] at h
      · simp [getOpClass, ht] at h
  | _ => simp [getOpClass] at h ⊢

private theorem bigStepOpClass_simple_of_getOpClass (op : Op)
    (h : getOpClass op = .simple) : BigStepOpClass op .simple := by
  cases op with
  | thunkOp t =>
      by_cases ht : t = .forceThunk
      · simp [getOpClass, ht] at h
      · exact BigStepOpClass.thunkSimple t ht
  | opapp => simp [getOpClass] at h
  | eval => simp [getOpClass] at h
  | ffi name => exact BigStepOpClass.ffi name
  | shift w s n => exact BigStepOpClass.shift w s n
  | _ =>
      refine BigStepOpClass.simple _ ?_
      simp

private theorem bigStepOpClass_eval_not_funApp :
    ¬ BigStepOpClass .eval .funApp := by
  intro h
  cases h

private theorem bigStepOpClass_eval_not_force :
    ¬ BigStepOpClass .eval .force := by
  intro h
  cases h

private theorem doApp_eval_none {σ : Type} (state : Store Value × HolFfiState σ)
    (vs : List Value) : doApp state .eval vs = none := by
  simp [doApp, doAppNumericCore, doAppBasic]

/-- HOL `big_clocked_total_lem` (`bigClockScript.sml:537-679`, `[local]`).
    Proof-length note: HOL's proof is 138 lines; this port is about 3.5x that
    with the private size and operator-class helpers counted (486 total lines),
    because the well-founded induction and every expression constructor and
    application class are written explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "big_clocked_total_lem" 537]
theorem bigClockedTotalLem {σ : Type} :
    ∀ (count_e : Nat × AstHOL.Exp) (env : SemEnv Value) (s : State σ),
      ∃ (s' : State σ) (r : Result Value Value),
        BigStepEvaluate true env { s with clock := count_e.1 } count_e.2 (s', r) := by
  intro count_e env s
  revert env s
  refine WellFounded.induction (C := fun ce : Nat × AstHOL.Exp =>
    ∀ (env : SemEnv Value) (s : State σ),
      ∃ (s' : State σ) (r : Result Value Value),
        BigStepEvaluate true env { s with clock := ce.1 } ce.2 (s', r))
    wfLem count_e ?_
  intro ce ih env s
  rcases ce with ⟨count, e⟩
  have ihRel : ∀ (c : Nat) (e' : AstHOL.Exp),
      (c < count ∨ c = count ∧ expSizeHOL e' < expSizeHOL e) →
        ∀ (env' : SemEnv Value) (s' : State σ),
          ∃ (s1 : State σ) (r1 : Result Value Value),
            BigStepEvaluate true env' { s' with clock := c } e' (s1, r1) := by
    intro c e' hrel env' s'
    refine ih (c, e') ?_ env' s'
    simpa [holLex] using hrel
  cases e with
  | lit l =>
      exact ⟨{ s with clock := count }, .val (.litv l),
        BigStepEvaluate.lit true env l { s with clock := count }⟩
  | raise e' =>
      obtain ⟨s1, r1, he⟩ := ihRel count e'
        (Or.inr ⟨rfl, expSizeHOL_raise_lt e'⟩) env s
      cases r1 with
      | val v =>
          exact ⟨s1, .err (.raise v),
            BigStepEvaluate.raiseRval true env e' { s with clock := count } s1 v he⟩
      | err err =>
          exact ⟨s1, .err err,
            BigStepEvaluate.raiseRerr true env e' { s with clock := count } s1 err he⟩
  | handle e' pes =>
      obtain ⟨s1, r1, he⟩ := ihRel count e'
        (Or.inr ⟨rfl, expSizeHOL_handle_lt e' pes⟩) env s
      cases r1 with
      | val v =>
          exact ⟨s1, .val v,
            BigStepEvaluate.handleRval true env e' pes { s with clock := count } s1 v he⟩
      | err err =>
          cases err with
          | abort a =>
              exact ⟨s1, .err (.abort a),
                BigStepEvaluate.handleAbort true env e' pes
                  { s with clock := count } s1 a he⟩
          | raise v =>
              have hclk : s1.clock ≤ count := by
                simpa using clockMonotone.1 true env { s with clock := count } e'
                  (s1, .err (.raise v)) he s1 (.err (.raise v)) ⟨rfl, rfl⟩
              by_cases hcan : canPmatchAll env.c s1.refs (pes.map Prod.fst) v = true
              · have hprem : ∀ (p1 : Nat) (p2 : AstHOL.Exp),
                    p1 < count ∨ p1 = count ∧
                      expSizeHOL p2 < expSizeHOL e' +
                        (listSizeHOL (pairSizeHOL patSize expSizeHOL) pes + 1) →
                      ∀ (s' : State σ) (env' : SemEnv Value),
                        ∃ (s1' : State σ) (r1' : Result Value Value),
                          BigStepEvaluate true env' { s' with clock := p1 } p2
                            (s1', r1') := by
                  intro p1 p2 hcond s' env'
                  refine ihRel p1 p2 ?_ env' s'
                  rcases hcond with hlt | ⟨heq, hsz⟩
                  · exact Or.inl hlt
                  · refine Or.inr ⟨heq, ?_⟩
                    rw [expSizeHOL_handle_eq e' pes]
                    exact hsz
                obtain ⟨s2, r2, hm⟩ :=
                  evalHandleTotal env s1 pes () count v v e' ⟨hprem, hclk⟩
                exact ⟨s2, r2,
                  BigStepEvaluate.handleMatch true env e' pes v
                    { s with clock := count } s1 (s2, r2) he hm hcan⟩
              · exact ⟨s1, .err (.abort .typeError),
                  BigStepEvaluate.handleNoMatch true env e' pes v
                    { s with clock := count } s1 he hcan⟩
  | con cn es =>
      have hprem : ∀ (p1 : Nat) (p2 : AstHOL.Exp),
          p1 < count ∨ p1 = count ∧
            expSizeHOL p2 < expSizeHOL (.con cn es.reverse) →
          ∀ (s' : State σ) (env' : SemEnv Value),
            ∃ (s1 : State σ) (r1 : Result Value Value),
              BigStepEvaluate true env' { s' with clock := p1 } p2 (s1, r1) := by
        intro p1 p2 hcond s' env'
        refine ihRel p1 p2 ?_ env' s'
        rcases hcond with hlt | ⟨heq, hsz⟩
        · exact Or.inl hlt
        · rw [expSizeHOL_con_reverse cn es] at hsz
          exact Or.inr ⟨heq, hsz⟩
      obtain ⟨s2, r2, hlist⟩ := evalListTotal s env es.reverse cn count hprem
      cases r2 with
      | err err =>
          by_cases hcheck : doConCheck env.c cn es.length = true
          · exact ⟨s2, .err err,
              BigStepEvaluate.conErr true env cn es err
                { s with clock := count } s2 hcheck hlist⟩
          · exact ⟨{ s with clock := count }, .err (.abort .typeError),
              BigStepEvaluate.conBadCheck true env cn es
                { s with clock := count } hcheck⟩
      | val vs =>
          by_cases hcheck : doConCheck env.c cn es.length = true
          · obtain ⟨v, hv⟩ :=
              Flapjack.SemanticPrimitivesProps.doConCheck_buildConv
                env.c cn vs.reverse es.length hcheck
            exact ⟨s2, .val v,
              BigStepEvaluate.conNone true env cn es vs
                { s with clock := count } s2 v hcheck hv hlist⟩
          · exact ⟨{ s with clock := count }, .err (.abort .typeError),
              BigStepEvaluate.conBadCheck true env cn es
                { s with clock := count } hcheck⟩
  | var n =>
      cases hlook : nsLookup env.v n with
      | some v =>
          exact ⟨{ s with clock := count }, .val v,
            BigStepEvaluate.varSome true env n v { s with clock := count } hlook⟩
      | none =>
          exact ⟨{ s with clock := count }, .err (.abort .typeError),
            BigStepEvaluate.varNone true env n { s with clock := count } hlook⟩
  | fn n e' =>
      exact ⟨{ s with clock := count }, .val (.closure env n e'),
        BigStepEvaluate.fn true env n e' { s with clock := count }⟩
  | app op es =>
      have hprem : ∀ (p1 : Nat) (p2 : AstHOL.Exp),
          p1 < count ∨ p1 = count ∧
            expSizeHOL p2 < expSizeHOL (.app op es.reverse) →
          ∀ (s' : State σ) (env' : SemEnv Value),
            ∃ (s1 : State σ) (r1 : Result Value Value),
              BigStepEvaluate true env' { s' with clock := p1 } p2 (s1, r1) := by
        intro p1 p2 hcond s' env'
        refine ihRel p1 p2 ?_ env' s'
        rcases hcond with hlt | ⟨heq, hsz⟩
        · exact Or.inl hlt
        · rw [expSizeHOL_app_reverse op es] at hsz
          exact Or.inr ⟨heq, hsz⟩
      obtain ⟨s2, r2, hlist⟩ := evalListTotalApp s env es.reverse () count op hprem
      cases r2 with
      | err err =>
          exact ⟨s2, .err err,
            BigStepEvaluate.appErr true env op es err
              { s with clock := count } s2 hlist⟩
      | val vs =>
          have hclk : s2.clock ≤ count := by
            simpa using clockMonotone.2.1 true env { s with clock := count }
              es.reverse (s2, .val vs) hlist s2 (.val vs) ⟨rfl, rfl⟩
          have hltClock : s2.clock ≠ 0 → s2.clock - 1 < count := by
            intro hne
            have hpos : 0 < s2.clock := Nat.pos_of_ne_zero hne
            omega
          cases hclass : getOpClass op with
          | funApp =>
              have hop := op_of_getOpClass_funApp op hclass
              subst op
              cases happ : doOpApp vs.reverse with
              | none =>
                  exact ⟨s2, .err (.abort .typeError),
                    BigStepEvaluate.appFunAppNone .opapp true env es vs
                      { s with clock := count } s2 hlist happ BigStepOpClass.opapp⟩
              | some pair =>
                  rcases pair with ⟨env', e2⟩
                  by_cases hzero : s2.clock = 0
                  · exact ⟨s2, .err (.abort .timeoutError),
                      BigStepEvaluate.appFunAppTimeout .opapp true env es vs
                        env' e2 { s with clock := count } s2 hlist happ hzero
                        BigStepOpClass.opapp (by simp)⟩
                  · obtain ⟨s3, r3, he2⟩ := ihRel (s2.clock - 1) e2
                      (Or.inl (hltClock hzero)) env' s2
                    have hclockT : true → s2.clock ≠ 0 := by
                      intro _h
                      exact hzero
                    exact ⟨s3, r3,
                      BigStepEvaluate.appFunApp .opapp true env es vs env' e2
                        (s3, r3) { s with clock := count } s2 hlist happ
                        hclockT BigStepOpClass.opapp he2⟩
          | force =>
              have hop := op_of_getOpClass_force op hclass
              subst op
              cases hthunk : destThunk vs.reverse s2.refs with
              | badRef =>
                  exact ⟨s2, .err (.abort .typeError),
                    BigStepEvaluate.appForceBadRef true env (.thunkOp .forceThunk)
                      es vs { s with clock := count } s2 hlist
                      BigStepOpClass.forceThunk hthunk⟩
              | notThunk =>
                  exact ⟨s2, .err (.abort .typeError),
                    BigStepEvaluate.appForceNotThunk true env (.thunkOp .forceThunk)
                      es vs { s with clock := count } s2 hlist
                      BigStepOpClass.forceThunk hthunk⟩
              | isThunk mode value =>
                  cases mode with
                  | evaluated =>
                      exact ⟨s2, .val value,
                        BigStepEvaluate.appForceEvaluated true env
                          (.thunkOp .forceThunk) es vs value
                          { s with clock := count } s2 hlist
                          BigStepOpClass.forceThunk hthunk⟩
                  | notEvaluated =>
                      cases happ : doOpApp [value, .conv none []] with
                      | none =>
                          exact ⟨s2, .err (.abort .typeError),
                            BigStepEvaluate.appForceNoApp true env
                              (.thunkOp .forceThunk) es vs
                              { s with clock := count } s2 value hlist
                              BigStepOpClass.forceThunk hthunk happ⟩
                      | some pair =>
                          rcases pair with ⟨env', e2⟩
                          by_cases hzero : s2.clock = 0
                          · exact ⟨s2, .err (.abort .timeoutError),
                              BigStepEvaluate.appForceTimeout true env
                                (.thunkOp .forceThunk) es vs
                                { s with clock := count } s2 value (env', e2)
                                hlist BigStepOpClass.forceThunk hthunk happ
                                (by simp) hzero⟩
                          · obtain ⟨s3, r3, he2⟩ := ihRel (s2.clock - 1) e2
                              (Or.inl (hltClock hzero)) env' s2
                            have hclockT : true → s2.clock ≠ 0 := by
                              intro _h
                              exact hzero
                            cases r3 with
                            | err err =>
                                exact ⟨s3, .err err,
                                  BigStepEvaluate.appForceErr true env
                                    (.thunkOp .forceThunk) es vs
                                    { s with clock := count } s2 value env' e2
                                    s3 err hlist BigStepOpClass.forceThunk hthunk
                                    happ hclockT he2⟩
                            | val vs2 =>
                                cases hupd :
                                    updateThunk vs.reverse s3.refs [vs2] with
                                | none =>
                                    exact ⟨s3, .err (.abort .typeError),
                                      BigStepEvaluate.appForceUpdateNone true env
                                        (.thunkOp .forceThunk) es vs
                                        { s with clock := count } s2 value env' e2
                                        s3 vs2 hlist BigStepOpClass.forceThunk
                                        hthunk happ hclockT he2 hupd⟩
                                | some refs =>
                                    exact ⟨{ s3 with refs := refs }, .val vs2,
                                      BigStepEvaluate.appForceUpdateSome true env
                                        (.thunkOp .forceThunk) es vs
                                        { s with clock := count } s2 value env' e2
                                        s3 vs2 refs hlist BigStepOpClass.forceThunk
                                        hthunk happ hclockT he2 hupd⟩
          | evalOp =>
              have hop := op_of_getOpClass_evalOp op hclass
              subst op
              have hnone : doApp (s2.refs, s2.ffi) .eval vs.reverse = none :=
                doApp_eval_none _ _
              exact ⟨s2, .err (.abort .typeError),
                BigStepEvaluate.appBad true env .eval es vs
                  { s with clock := count } s2 hlist hnone
                  bigStepOpClass_eval_not_funApp bigStepOpClass_eval_not_force⟩
          | simple =>
              have hsimple := bigStepOpClass_simple_of_getOpClass op hclass
              have hnot := (opClass11 op).1 hsimple
              cases hdo : doApp (s2.refs, s2.ffi) op vs.reverse with
              | none =>
                  exact ⟨s2, .err (.abort .typeError),
                    BigStepEvaluate.appBad true env op es vs
                      { s with clock := count } s2 hlist hdo hnot.2 hnot.1⟩
              | some result =>
                  rcases result with ⟨⟨refs', ffi'⟩, res⟩
                  exact ⟨{ s2 with refs := refs', ffi := ffi' }, res,
                    BigStepEvaluate.appSimple true env op es vs res
                      { s with clock := count } s2 refs' ffi' hlist hdo hsimple⟩
  | log lop e1 e2 =>
      obtain ⟨s1, r1, he1⟩ := ihRel count e1
        (Or.inr ⟨rfl, expSizeHOL_log_left_lt lop e1 e2⟩) env s
      cases r1 with
      | err err =>
          exact ⟨s1, .err err,
            BigStepEvaluate.logErr true env lop e1 e2 err
              { s with clock := count } s1 he1⟩
      | val v =>
          cases hlog : doLog lop v e2 with
          | none =>
              exact ⟨s1, .err (.abort .typeError),
                BigStepEvaluate.logNone true env lop e1 e2 v
                  { s with clock := count } s1 he1 hlog⟩
          | some ov =>
              cases ov with
              | val bv =>
                  exact ⟨s1, .val bv,
                    BigStepEvaluate.logVal true env lop e1 e2 v bv
                      { s with clock := count } s1 he1 hlog⟩
              | exp e' =>
                  have heq : e' = e2 :=
                    Flapjack.EvaluateHOL.doLog_selected lop v e2 e' hlog
                  subst e'
                  have hclk : s1.clock ≤ count := by
                    simpa using clockMonotone.1 true env { s with clock := count }
                      e1 (s1, .val v) he1 s1 (.val v) ⟨rfl, rfl⟩
                  obtain ⟨s2, r2, he2⟩ := ihRel s1.clock e2
                    (clockCondOfLe hclk (expSizeHOL_log_right_lt lop e1 e2))
                    env s1
                  exact ⟨s2, r2,
                    BigStepEvaluate.logExp true env lop e1 e2 v e2
                      (s2, r2) { s with clock := count } s1 he1 hlog he2⟩
  | if_ e1 e2 e3 =>
      obtain ⟨s1, r1, he1⟩ := ihRel count e1
        (Or.inr ⟨rfl, expSizeHOL_if_first_lt e1 e2 e3⟩) env s
      cases r1 with
      | err err =>
          exact ⟨s1, .err err,
            BigStepEvaluate.ifErr true env e1 e2 e3 err
              { s with clock := count } s1 he1⟩
      | val v =>
          cases hif : doIf v e2 e3 with
          | none =>
              exact ⟨s1, .err (.abort .typeError),
                BigStepEvaluate.ifNone true env e1 e2 e3 v
                  { s with clock := count } s1 he1 hif⟩
          | some chosen =>
              have hsel := Flapjack.EvaluateHOL.doIf_selected v e2 e3 chosen hif
              have hclk : s1.clock ≤ count := by
                simpa using clockMonotone.1 true env { s with clock := count }
                  e1 (s1, .val v) he1 s1 (.val v) ⟨rfl, rfl⟩
              rcases hsel with hchosen | hchosen
              · subst chosen
                obtain ⟨s2, r2, he2⟩ := ihRel s1.clock e2
                  (clockCondOfLe hclk (expSizeHOL_if_second_lt e1 e2 e3))
                  env s1
                exact ⟨s2, r2,
                  BigStepEvaluate.ifExp true env e1 e2 e3 v e2
                    (s2, r2) { s with clock := count } s1 he1 hif he2⟩
              · subst chosen
                obtain ⟨s2, r2, he2⟩ := ihRel s1.clock e3
                  (clockCondOfLe hclk (expSizeHOL_if_third_lt e1 e2 e3))
                  env s1
                exact ⟨s2, r2,
                  BigStepEvaluate.ifExp true env e1 e2 e3 v e3
                    (s2, r2) { s with clock := count } s1 he1 hif he2⟩
  | mat e1 pes =>
      obtain ⟨s1, r1, he1⟩ := ihRel count e1
        (Or.inr ⟨rfl, expSizeHOL_mat_body_lt e1 pes⟩) env s
      cases r1 with
      | err err =>
          exact ⟨s1, .err err,
            BigStepEvaluate.matErr true env e1 pes err
              { s with clock := count } s1 he1⟩
      | val v =>
          have hclk : s1.clock ≤ count := by
            simpa using clockMonotone.1 true env { s with clock := count }
              e1 (s1, .val v) he1 s1 (.val v) ⟨rfl, rfl⟩
          by_cases hcan : canPmatchAll env.c s1.refs (pes.map Prod.fst) v = true
          · have hprem : ∀ (p1 : Nat) (p2 : AstHOL.Exp),
                p1 < count ∨ p1 = count ∧
                  expSizeHOL p2 < expSizeHOL (.mat e1 pes) →
                ∀ (s' : State σ) (env' : SemEnv Value),
                  ∃ (s1' : State σ) (r1' : Result Value Value),
                    BigStepEvaluate true env' { s' with clock := p1 } p2
                      (s1', r1') := by
              intro p1 p2 hcond s' env'
              exact ihRel p1 p2 hcond env' s'
            obtain ⟨s2, r2, hm⟩ :=
              evalMatchTotal s1 env pes () count v bindExnV e1 ⟨hprem, hclk⟩
            exact ⟨s2, r2,
              BigStepEvaluate.matMatch true env e1 pes v
                (s2, r2) { s with clock := count } s1 he1 hm hcan⟩
          · exact ⟨s1, .err (.abort .typeError),
              BigStepEvaluate.matNoMatch true env e1 pes v
                { s with clock := count } s1 he1 hcan⟩
  | let_ n e1 e2 =>
      obtain ⟨s1, r1, he1⟩ := ihRel count e1
        (Or.inr ⟨rfl, expSizeHOL_let_first_lt n e1 e2⟩) env s
      cases r1 with
      | err err =>
          exact ⟨s1, .err err,
            BigStepEvaluate.letErr true env n e1 e2 err
              { s with clock := count } s1 he1⟩
      | val v =>
          have hclk : s1.clock ≤ count := by
            simpa using clockMonotone.1 true env { s with clock := count }
              e1 (s1, .val v) he1 s1 (.val v) ⟨rfl, rfl⟩
          obtain ⟨s2, r2, he2⟩ := ihRel s1.clock e2
            (clockCondOfLe hclk (expSizeHOL_let_second_lt n e1 e2))
            { env with v := nsOptBind n v env.v } s1
          exact ⟨s2, r2,
            BigStepEvaluate.letExp true env n e1 e2 v (s2, r2)
              { s with clock := count } s1 he1 he2⟩
  | letrec funs e1 =>
      by_cases hdist : (funs.map Prod.fst).Nodup
      · obtain ⟨s2, r2, he2⟩ := ihRel count e1
          (Or.inr ⟨rfl, expSizeHOL_letrec_body_lt funs e1⟩)
          { env with v := buildRecEnv funs env env.v } s
        exact ⟨s2, r2,
          BigStepEvaluate.letrecOk true env funs e1 (s2, r2)
            { s with clock := count } hdist he2⟩
      · exact ⟨{ s with clock := count }, .err (.abort .typeError),
          BigStepEvaluate.letrecBad true env funs e1
            { s with clock := count } hdist⟩
  | tannot e1 t =>
      obtain ⟨s2, r2, he1⟩ := ihRel count e1
        (Or.inr ⟨rfl, expSizeHOL_tannot_body_lt e1 t⟩) env s
      exact ⟨s2, r2,
        BigStepEvaluate.tannot true env e1 t { s with clock := count } (s2, r2) he1⟩
  | lannot e1 l =>
      obtain ⟨s2, r2, he1⟩ := ihRel count e1
        (Or.inr ⟨rfl, expSizeHOL_lannot_body_lt e1 l⟩) env s
      exact ⟨s2, r2,
        BigStepEvaluate.lannot true env e1 l { s with clock := count } (s2, r2) he1⟩


/-- HOL `big_clocked_total` (`bigClockScript.sml:681-686`).
    Proof-length note: HOL's proof is 1 line; this port is 4 own lines (4x),
    because it instantiates bigClockedTotalLem at `(s.clock, e)` and lists the
    result existentials explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "big_clocked_total" 681]
theorem bigClockedTotal {σ : Type} :
    ∀ (s : State σ) (env : SemEnv Value) (e : AstHOL.Exp),
      ∃ (s' : State σ) (r : Result Value Value),
        BigStepEvaluate true env s e (s', r) := by
  intro s env e
  obtain ⟨s', r, h⟩ := bigClockedTotalLem (s.clock, e) env s
  exact ⟨s', r, h⟩

/-- HOL `big_clocked_list_total` (`bigClockScript.sml:688-696`).
    Proof-length note: HOL's proof is 5 lines; this port is about 4x that (20
    own lines), because the induction explicitly destructs each head and tail
    result shape. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "big_clocked_list_total" 688]
theorem bigClockedListTotal {σ : Type} :
    ∀ (es : List AstHOL.Exp) (env : SemEnv Value) (s : State σ),
      ∃ (r : State σ × Result (List Value) Value),
        BigStepEvaluateList true env s es r := by
  intro es env s
  induction es generalizing env s with
  | nil =>
      exact ⟨(s, .val []), BigStepEvaluateList.nil true env s⟩
  | cons h t ih =>
      obtain ⟨s1, r1, he⟩ := bigClockedTotal s env h
      cases r1 with
      | err err =>
          exact ⟨(s1, .err err),
            BigStepEvaluateList.consErr true env h t err s s1 he⟩
      | val v =>
          obtain ⟨rt, htail⟩ := ih env s1
          rcases rt with ⟨s2, r2⟩
          cases r2 with
          | err err =>
              exact ⟨(s2, .err err),
                BigStepEvaluateList.consTailErr true env h t v err s s1 s2 he htail⟩
          | val vs =>
              exact ⟨(s2, .val (v :: vs)),
                BigStepEvaluateList.consVal true env h t v vs s s1 s2 he htail⟩

private theorem bigStepEvaluateTimeout0 {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
      (r1 : State σ × Result Value Value),
      BigStepEvaluate ck env s e r1 →
        ∀ (s' : State σ),
          (r1 = (s', .err (.abort .timeoutError)) ∧ ck = true) → s'.clock = 0 := by
  intro ck env s e r1 h
  apply BigStepEvaluate.rec
    (motive_1 := fun ck env s e r1 _ =>
      ∀ (s' : State σ),
        (r1 = (s', .err (.abort .timeoutError)) ∧ ck = true) → s'.clock = 0)
    (motive_2 := fun ck env s es r1 _ =>
      ∀ (s' : State σ),
        (r1 = (s', .err (.abort .timeoutError)) ∧ ck = true) → s'.clock = 0)
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ∀ (s' : State σ),
        (r1 = (s', .err (.abort .timeoutError)) ∧ ck = true) → s'.clock = 0)
  close_cases => first
    | assumption
    | grind [doApp_not_timeout]

private theorem bigStepEvaluateListTimeout0 {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (es : List AstHOL.Exp)
      (r1 : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r1 →
        ∀ (s' : State σ),
          (r1 = (s', .err (.abort .timeoutError)) ∧ ck = true) → s'.clock = 0 := by
  intro ck env s es r1 h
  apply BigStepEvaluateList.rec
    (motive_1 := fun ck env s e r1 _ =>
      ∀ (s' : State σ),
        (r1 = (s', .err (.abort .timeoutError)) ∧ ck = true) → s'.clock = 0)
    (motive_2 := fun ck env s es r1 _ =>
      ∀ (s' : State σ),
        (r1 = (s', .err (.abort .timeoutError)) ∧ ck = true) → s'.clock = 0)
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ∀ (s' : State σ),
        (r1 = (s', .err (.abort .timeoutError)) ∧ ck = true) → s'.clock = 0)
  close_cases => first
    | assumption
    | grind [doApp_not_timeout]

private theorem bigStepEvaluateMatchTimeout0 {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r1 : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r1 →
        ∀ (s' : State σ),
          (r1 = (s', .err (.abort .timeoutError)) ∧ ck = true) → s'.clock = 0 := by
  intro ck env s v pes err_v r1 h
  apply BigStepEvaluateMatch.rec
    (motive_1 := fun ck env s e r1 _ =>
      ∀ (s' : State σ),
        (r1 = (s', .err (.abort .timeoutError)) ∧ ck = true) → s'.clock = 0)
    (motive_2 := fun ck env s es r1 _ =>
      ∀ (s' : State σ),
        (r1 = (s', .err (.abort .timeoutError)) ∧ ck = true) → s'.clock = 0)
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ∀ (s' : State σ),
        (r1 = (s', .err (.abort .timeoutError)) ∧ ck = true) → s'.clock = 0)
  close_cases => first
    | assumption
    | grind [doApp_not_timeout]

/-- HOL `big_clocked_timeout_0` (`bigClockScript.sml:698-729`).
    Proof-length note: HOL's proof is 8 lines; this port is about 5.5x that
    with the three private timeout-zero helpers counted (2 own lines and 42
    helper lines), because each mutual relation's constructor cases use a
    separate recursor. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "big_clocked_timeout_0" 698]
theorem bigClockedTimeout0 {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
        (r1 : State σ × Result Value Value),
      BigStepEvaluate ck env s e r1 →
        ∀ (s' : State σ),
          (r1 = (s', .err (.abort .timeoutError)) ∧ ck = true) → s'.clock = 0) ∧
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (es : List AstHOL.Exp)
        (r1 : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r1 →
        ∀ (s' : State σ),
          (r1 = (s', .err (.abort .timeoutError)) ∧ ck = true) → s'.clock = 0) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r1 : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r1 →
        ∀ (s' : State σ),
          (r1 = (s', .err (.abort .timeoutError)) ∧ ck = true) → s'.clock = 0 :=
  ⟨bigStepEvaluateTimeout0, bigStepEvaluateListTimeout0,
    bigStepEvaluateMatchTimeout0⟩

/-- HOL `big_clocked_unclocked_equiv_timeout`
    (`bigClockScript.sml:731-744`).
    Proof-length note: HOL's proof is 8 lines; this port is about 3.6x that
    (29 own lines), because both directions explicitly assemble the total
    evaluation, timeout-zero, determinism and clock-restoring steps. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "big_clocked_unclocked_equiv_timeout" 731]
theorem bigClockedUnclockedEquivTimeout {σ : Type} :
    ∀ (s : State σ) (env : SemEnv Value) (e : AstHOL.Exp),
      (∀ (r : State σ × Result Value Value),
        ¬ BigStepEvaluate false env s e r) ↔
      ∀ (c : Nat), ∃ (s' : State σ),
        BigStepEvaluate true env { s with clock := c } e
          (s', .err (.abort .timeoutError)) ∧ s'.clock = 0 := by
  intro s env e
  constructor
  · intro hno c
    obtain ⟨s1, r1, he⟩ := bigClockedTotal { s with clock := c } env e
    by_cases htout : r1 = .err (.abort .timeoutError)
    · have hclock := bigClockedTimeout0.1 true env { s with clock := c } e
        (s1, r1) he s1 ⟨by simp [htout], rfl⟩
      have he' : BigStepEvaluate true env { s with clock := c } e
          (s1, .err (.abort .timeoutError)) := by
        simpa [htout] using he
      exact ⟨s1, he', hclock⟩
    · exfalso
      have hfalse := bigUnclockedIgnore.1 true env { s with clock := c } e
        (s1, r1) he s.clock s1 r1 ⟨rfl, htout⟩
      rw [withClockWithClock] at hfalse
      exact hno _ (by simpa using hfalse)
  · intro hall r hF
    rcases r with ⟨s', r1⟩
    have hunch := bigUnclockedUnchanged.1 false env s e (s', r1) hF rfl
    obtain ⟨hne, _hceq⟩ := hunch
    obtain ⟨c, hT, _hne', _hsclock⟩ :=
      (bigClockedUnclockedEquiv s env e s' r1).mp hF
    obtain ⟨s'', hT', _hclock0⟩ := hall c
    have hdet := bigExpDeterm.1 true env { s with clock := c } e
      ({ s' with clock := 0 }, r1) hT
      (s'', Result.err (ErrorResult.abort Abort.timeoutError)) hT'
    have hres : r1 = .err (.abort .timeoutError) := by
      simpa using congrArg Prod.snd hdet
    exact hne hres

private theorem evalClockLe {σ : Type} {ck : Bool} {env : SemEnv Value}
    {s s' : State σ} {e : AstHOL.Exp} {r : Result Value Value}
    (h : BigStepEvaluate ck env s e (s', r)) (hck : ck = true) :
    s'.clock ≤ s.clock :=
  clockMonotone.1 ck env s e (s', r) h s' r ⟨rfl, hck⟩

private theorem listClockLe {σ : Type} {ck : Bool} {env : SemEnv Value}
    {s s' : State σ} {es : List AstHOL.Exp}
    {r : Result (List Value) Value}
    (h : BigStepEvaluateList ck env s es (s', r)) (hck : ck = true) :
    s'.clock ≤ s.clock :=
  clockMonotone.2.1 ck env s es (s', r) h s' r ⟨rfl, hck⟩

private theorem matchClockLe {σ : Type} {ck : Bool} {env : SemEnv Value}
    {s s' : State σ} {v err_v : Value}
    {pes : List (Pat × AstHOL.Exp)} {r : Result Value Value}
    (h : BigStepEvaluateMatch ck env s v pes err_v (s', r))
    (hck : ck = true) : s'.clock ≤ s.clock :=
  clockMonotone.2.2 ck env s v pes err_v (s', r) h s' r ⟨rfl, hck⟩

local macro "subFromCounterCases" scExtra:ident : tactic => `(tactic| (
  case lit =>
    intro ck env l s
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hcount' : count' = count := by omega
    subst count'
    exact BigStepEvaluate.lit true env l { s with clock := count }
  case raiseRval =>
    intro ck env e s1 s2 v h ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hrel := ih count count' s2 (.val v) ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.raiseRval true env e { s1 with clock := count }
      { s2 with clock := count' } v hrel
  case raiseRerr =>
    intro ck env e s1 s2 err h ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hrel := ih count count' s2 (.err err) ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.raiseRerr true env e { s1 with clock := count }
      { s2 with clock := count' } err hrel
  case handleRval =>
    intro ck env e pes s1 s2 v h ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hrel := ih count count' s2 (.val v) ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.handleRval true env e pes
      { s1 with clock := count } { s2 with clock := count' } v hrel
  case handleMatch =>
    intro ck env e pes v s1 s2 bv heval hmatch hcan heval_ih hmatch_ih
    rcases bv with ⟨s3, r3⟩
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hle : s3.clock ≤ s2.clock := matchClockLe hmatch hck
    let count2 : Nat := s2.clock - $scExtra
    have hcount2 : count2 = s2.clock - $scExtra := rfl
    have hc2 : s2.clock = count2 + $scExtra := by omega
    have heval' := heval_ih count count2 s2 (.err (.raise v))
      ⟨hsclk, rfl, hc2, hck⟩
    have hmatch' := hmatch_ih count2 count' s3 r3
      ⟨hc2, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.handleMatch true env e pes v
      { s1 with clock := count } { s2 with clock := count2 }
      ({ s3 with clock := count' }, r3) heval' hmatch' hcan
  case handleAbort =>
    intro ck env e pes s1 s2 a h ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hrel := ih count count' s2 (.err (.abort a))
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.handleAbort true env e pes
      { s1 with clock := count } { s2 with clock := count' } a hrel
  case handleNoMatch =>
    intro ck env e pes v s1 s2 heval hcan ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hrel := ih count count' s2 (.err (.raise v))
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.handleNoMatch true env e pes v
      { s1 with clock := count } { s2 with clock := count' } hrel hcan
  case conNone =>
    intro ck env cn es vs s s' v hcheck hconv hlist ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hrel := ih count count' s' (.val vs)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.conNone true env cn es vs
      { s with clock := count } { s' with clock := count' } v hcheck hconv hrel
  case conBadCheck =>
    intro ck env cn es s hcheck
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hcount' : count' = count := by omega
    subst count'
    exact BigStepEvaluate.conBadCheck true env cn es { s with clock := count } hcheck
  case conErr =>
    intro ck env cn es err s s' hcheck hlist ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hrel := ih count count' s' (.err err)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.conErr true env cn es err
      { s with clock := count } { s' with clock := count' } hcheck hrel
  case varSome =>
    intro ck env n v s h
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hcount' : count' = count := by omega
    subst count'
    exact BigStepEvaluate.varSome true env n v { s with clock := count } h
  case varNone =>
    intro ck env n s h
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hcount' : count' = count := by omega
    subst count'
    exact BigStepEvaluate.varNone true env n { s with clock := count } h
  case fn =>
    intro ck env n e s
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hcount' : count' = count := by omega
    subst count'
    exact BigStepEvaluate.fn true env n e { s with clock := count }
  case appFunApp =>
    intro op ck env es vs env' e bv s1 s2 hlist happ hclock hclass heval
      hlist_ih heval_ih
    rcases bv with ⟨s3, r3⟩
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hne2 : s2.clock ≠ 0 := hclock hck
    have hlist_le : s2.clock ≤ s1.clock := listClockLe hlist hck
    have heval_le : s3.clock ≤ s2.clock - 1 := by
      have hh := evalClockLe heval hck
      simpa [hck] using hh
    let count2 : Nat := s2.clock - $scExtra
    have hcount2 : count2 = s2.clock - $scExtra := rfl
    have hc2 : s2.clock = count2 + $scExtra := by omega
    have hc2pos : 0 < count2 := by omega
    have hlist' := hlist_ih count count2 s2 (.val vs)
      ⟨hsclk, rfl, hc2, hck⟩
    have hshe : (if ck then { s2 with clock := s2.clock - 1 } else s2).clock =
        (count2 - 1) + $scExtra := by
      simp [hck]
      omega
    have heval' := heval_ih (count2 - 1) count' s3 r3
      ⟨hshe, rfl, hs'clk, hck⟩
    have hclockT : true → ({ s2 with clock := count2 }).clock ≠ 0 := by
      intro _h
      simp only [State.clock]
      exact Nat.ne_of_gt hc2pos
    exact BigStepEvaluate.appFunApp op true env es vs env' e
      ({ s3 with clock := count' }, r3) { s1 with clock := count }
      { s2 with clock := count2 } hlist' happ hclockT hclass
      (by simpa [hck] using heval')
  case appFunAppTimeout =>
    intro op ck env es vs env' e s1 s2 hlist happ hclock hclass hckc hlist_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hlist' := hlist_ih count count' s2 (.val vs)
      ⟨hsclk, rfl, hs'clk, hck⟩
    have hclockT : ({ s2 with clock := count' }).clock = 0 := by
      simp only [State.clock]
      omega
    exact BigStepEvaluate.appFunAppTimeout op true env es vs env' e
      { s1 with clock := count } { s2 with clock := count' } hlist' happ
      hclockT hclass (by simp)
  case appFunAppNone =>
    intro op ck env es vs s1 s2 hlist happ hclass hlist_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hlist' := hlist_ih count count' s2 (.val vs)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.appFunAppNone op true env es vs
      { s1 with clock := count } { s2 with clock := count' } hlist' happ hclass
  case appSimple =>
    intro ck env op es vs res s1 s2 refs' ffi' hlist happ hclass hlist_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hs2clk : s2.clock = count' + $scExtra := by simpa using hs'clk
    have hlist' := hlist_ih count count' s2 (.val vs)
      ⟨hsclk, rfl, hs2clk, hck⟩
    simpa [State.mk] using
      (BigStepEvaluate.appSimple true env op es vs res
        { s1 with clock := count } { s2 with clock := count' }
        refs' ffi' hlist' happ hclass)
  case appForceBadRef =>
    intro ck env op es vs s1 s2 hlist hclass hthunk hlist_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hlist' := hlist_ih count count' s2 (.val vs)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.appForceBadRef true env op es vs
      { s1 with clock := count } { s2 with clock := count' } hlist' hclass hthunk
  case appForceNotThunk =>
    intro ck env op es vs s1 s2 hlist hclass hthunk hlist_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hlist' := hlist_ih count count' s2 (.val vs)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.appForceNotThunk true env op es vs
      { s1 with clock := count } { s2 with clock := count' } hlist' hclass hthunk
  case appForceNoApp =>
    intro ck env op es vs s1 s2 f hlist hclass hthunk happ hlist_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hlist' := hlist_ih count count' s2 (.val vs)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.appForceNoApp true env op es vs
      { s1 with clock := count } { s2 with clock := count' } f
      hlist' hclass hthunk happ
  case appForceEvaluated =>
    intro ck env op es vs v s1 s2 hlist hclass hthunk hlist_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hlist' := hlist_ih count count' s2 (.val vs)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.appForceEvaluated true env op es vs v
      { s1 with clock := count } { s2 with clock := count' } hlist' hclass hthunk
  case appForceTimeout =>
    intro ck env op es vs s1 s2 f env_e hlist hclass hthunk happ hckc hclock
      hlist_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hlist' := hlist_ih count count' s2 (.val vs)
      ⟨hsclk, rfl, hs'clk, hck⟩
    have hclockT : ({ s2 with clock := count' }).clock = 0 := by
      simp only [State.clock]
      omega
    exact BigStepEvaluate.appForceTimeout true env op es vs
      { s1 with clock := count } { s2 with clock := count' } f env_e
      hlist' hclass hthunk happ (by simp) hclockT
  case appForceErr =>
    intro ck env op es vs s1 s2 f env' e s3 err hlist hclass hthunk happ
      hclock heval hlist_ih heval_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hne2 : s2.clock ≠ 0 := hclock hck
    have hlist_le : s2.clock ≤ s1.clock := listClockLe hlist hck
    have heval_le : s3.clock ≤ s2.clock - 1 := by
      have hh := evalClockLe heval hck
      simpa [hck] using hh
    let count2 : Nat := s2.clock - $scExtra
    have hcount2 : count2 = s2.clock - $scExtra := rfl
    have hc2 : s2.clock = count2 + $scExtra := by omega
    have hc2pos : 0 < count2 := by omega
    have hlist' := hlist_ih count count2 s2 (.val vs)
      ⟨hsclk, rfl, hc2, hck⟩
    have hshe : (if ck then { s2 with clock := s2.clock - 1 } else s2).clock =
        (count2 - 1) + $scExtra := by
      simp [hck]
      omega
    have heval' := heval_ih (count2 - 1) count' s3 (.err err)
      ⟨hshe, rfl, hs'clk, hck⟩
    have hclockT : true → ({ s2 with clock := count2 }).clock ≠ 0 := by
      intro _h
      simp only [State.clock]
      exact Nat.ne_of_gt hc2pos
    exact BigStepEvaluate.appForceErr true env op es vs
      { s1 with clock := count } { s2 with clock := count2 } f env' e
      { s3 with clock := count' } err hlist' hclass hthunk happ hclockT
      (by simpa [hck] using heval')
  case appForceUpdateNone =>
    intro ck env op es vs s1 s2 f env' e s3 vs2 hlist hclass hthunk happ
      hclock heval hupdate hlist_ih heval_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hne2 : s2.clock ≠ 0 := hclock hck
    have hlist_le : s2.clock ≤ s1.clock := listClockLe hlist hck
    have heval_le : s3.clock ≤ s2.clock - 1 := by
      have hh := evalClockLe heval hck
      simpa [hck] using hh
    let count2 : Nat := s2.clock - $scExtra
    have hcount2 : count2 = s2.clock - $scExtra := rfl
    have hc2 : s2.clock = count2 + $scExtra := by omega
    have hc2pos : 0 < count2 := by omega
    have hlist' := hlist_ih count count2 s2 (.val vs)
      ⟨hsclk, rfl, hc2, hck⟩
    have hshe : (if ck then { s2 with clock := s2.clock - 1 } else s2).clock =
        (count2 - 1) + $scExtra := by
      simp [hck]
      omega
    have heval' := heval_ih (count2 - 1) count' s3 (.val vs2)
      ⟨hshe, rfl, hs'clk, hck⟩
    have hclockT : true → ({ s2 with clock := count2 }).clock ≠ 0 := by
      intro _h
      simp only [State.clock]
      exact Nat.ne_of_gt hc2pos
    exact BigStepEvaluate.appForceUpdateNone true env op es vs
      { s1 with clock := count } { s2 with clock := count2 } f env' e
      { s3 with clock := count' } vs2 hlist' hclass hthunk happ hclockT
      (by simpa [hck] using heval') hupdate
  case appForceUpdateSome =>
    intro ck env op es vs s1 s2 f env' e s3 vs2 refs hlist hclass hthunk
      happ hclock heval hupdate hlist_ih heval_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hne2 : s2.clock ≠ 0 := hclock hck
    have hlist_le : s2.clock ≤ s1.clock := listClockLe hlist hck
    have heval_le : s3.clock ≤ s2.clock - 1 := by
      have hh := evalClockLe heval hck
      simpa [hck] using hh
    have hs3clk : s3.clock = count' + $scExtra := by simpa [State.clock] using hs'clk
    let count2 : Nat := s2.clock - $scExtra
    have hcount2 : count2 = s2.clock - $scExtra := rfl
    have hc2 : s2.clock = count2 + $scExtra := by omega
    have hc2pos : 0 < count2 := by omega
    have hlist' := hlist_ih count count2 s2 (.val vs)
      ⟨hsclk, rfl, hc2, hck⟩
    have hshe : (if ck then { s2 with clock := s2.clock - 1 } else s2).clock =
        (count2 - 1) + $scExtra := by
      simp [hck]
      omega
    have heval' := heval_ih (count2 - 1) count' s3 (.val vs2)
      ⟨hshe, rfl, hs3clk, hck⟩
    have hclockT : true → ({ s2 with clock := count2 }).clock ≠ 0 := by
      intro _h
      simp only [State.clock]
      exact Nat.ne_of_gt hc2pos
    simpa [State.mk] using
      (BigStepEvaluate.appForceUpdateSome true env op es vs
        { s1 with clock := count } { s2 with clock := count2 } f env' e
        { s3 with clock := count' } vs2 refs hlist' hclass hthunk happ
        hclockT (by simpa [hck] using heval') hupdate)
  case appBad =>
    intro ck env op es vs s1 s2 hlist happ hclass1 hclass2 hlist_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hlist' := hlist_ih count count' s2 (.val vs)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.appBad true env op es vs
      { s1 with clock := count } { s2 with clock := count' } hlist' happ
      hclass1 hclass2
  case appErr =>
    intro ck env op es err s1 s2 hlist hlist_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hlist' := hlist_ih count count' s2 (.err err)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.appErr true env op es err
      { s1 with clock := count } { s2 with clock := count' } hlist'
  case logExp =>
    intro ck env op e1 e2 v e' bv s1 s2 he1 hlog he2 he1_ih he2_ih
    rcases bv with ⟨s3, r3⟩
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hle1 : s2.clock ≤ s1.clock := evalClockLe he1 hck
    have hle2 : s3.clock ≤ s2.clock := evalClockLe he2 hck
    let count2 : Nat := s2.clock - $scExtra
    have hcount2 : count2 = s2.clock - $scExtra := rfl
    have hc2 : s2.clock = count2 + $scExtra := by omega
    have h1' := he1_ih count count2 s2 (.val v)
      ⟨hsclk, rfl, hc2, hck⟩
    have h2' := he2_ih count2 count' s3 r3
      ⟨hc2, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.logExp true env op e1 e2 v e'
      ({ s3 with clock := count' }, r3) { s1 with clock := count }
      { s2 with clock := count2 } h1' hlog h2'
  case logVal =>
    intro ck env op e1 e2 v bv s1 s2 he1 hlog he1_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have h1' := he1_ih count count' s2 (.val v)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.logVal true env op e1 e2 v bv
      { s1 with clock := count } { s2 with clock := count' } h1' hlog
  case logNone =>
    intro ck env op e1 e2 v s1 s2 he1 hlog he1_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have h1' := he1_ih count count' s2 (.val v)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.logNone true env op e1 e2 v
      { s1 with clock := count } { s2 with clock := count' } h1' hlog
  case logErr =>
    intro ck env op e1 e2 err s s' he1 he1_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have h1' := he1_ih count count' s' (.err err)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.logErr true env op e1 e2 err
      { s with clock := count } { s' with clock := count' } h1'
  case ifExp =>
    intro ck env e1 e2 e3 v e' bv s1 s2 he1 hif he2 he1_ih he2_ih
    rcases bv with ⟨s3, r3⟩
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hle1 : s2.clock ≤ s1.clock := evalClockLe he1 hck
    have hle2 : s3.clock ≤ s2.clock := evalClockLe he2 hck
    let count2 : Nat := s2.clock - $scExtra
    have hcount2 : count2 = s2.clock - $scExtra := rfl
    have hc2 : s2.clock = count2 + $scExtra := by omega
    have h1' := he1_ih count count2 s2 (.val v)
      ⟨hsclk, rfl, hc2, hck⟩
    have h2' := he2_ih count2 count' s3 r3
      ⟨hc2, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.ifExp true env e1 e2 e3 v e'
      ({ s3 with clock := count' }, r3) { s1 with clock := count }
      { s2 with clock := count2 } h1' hif h2'
  case ifNone =>
    intro ck env e1 e2 e3 v s1 s2 he1 hif he1_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have h1' := he1_ih count count' s2 (.val v)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.ifNone true env e1 e2 e3 v
      { s1 with clock := count } { s2 with clock := count' } h1' hif
  case ifErr =>
    intro ck env e1 e2 e3 err s s' he1 he1_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have h1' := he1_ih count count' s' (.err err)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.ifErr true env e1 e2 e3 err
      { s with clock := count } { s' with clock := count' } h1'
  case matMatch =>
    intro ck env e pes v bv s1 s2 heval hmatch hcan heval_ih hmatch_ih
    rcases bv with ⟨s3, r3⟩
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hle1 : s2.clock ≤ s1.clock := evalClockLe heval hck
    have hle2 : s3.clock ≤ s2.clock := matchClockLe hmatch hck
    let count2 : Nat := s2.clock - $scExtra
    have hcount2 : count2 = s2.clock - $scExtra := rfl
    have hc2 : s2.clock = count2 + $scExtra := by omega
    have h1' := heval_ih count count2 s2 (.val v)
      ⟨hsclk, rfl, hc2, hck⟩
    have h2' := hmatch_ih count2 count' s3 r3
      ⟨hc2, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.matMatch true env e pes v
      ({ s3 with clock := count' }, r3) { s1 with clock := count }
      { s2 with clock := count2 } h1' h2' hcan
  case matErr =>
    intro ck env e pes err s s' heval heval_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have h1' := heval_ih count count' s' (.err err)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.matErr true env e pes err
      { s with clock := count } { s' with clock := count' } h1'
  case matNoMatch =>
    intro ck env e pes v s1 s2 heval hcan heval_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have h1' := heval_ih count count' s2 (.val v)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.matNoMatch true env e pes v
      { s1 with clock := count } { s2 with clock := count' } h1' hcan
  case letExp =>
    intro ck env n e1 e2 v bv s1 s2 he1 he2 he1_ih he2_ih
    rcases bv with ⟨s3, r3⟩
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hle1 : s2.clock ≤ s1.clock := evalClockLe he1 hck
    have hle2 : s3.clock ≤ s2.clock := evalClockLe he2 hck
    let count2 : Nat := s2.clock - $scExtra
    have hcount2 : count2 = s2.clock - $scExtra := rfl
    have hc2 : s2.clock = count2 + $scExtra := by omega
    have h1' := he1_ih count count2 s2 (.val v)
      ⟨hsclk, rfl, hc2, hck⟩
    have h2' := he2_ih count2 count' s3 r3
      ⟨hc2, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.letExp true env n e1 e2 v
      ({ s3 with clock := count' }, r3) { s1 with clock := count }
      { s2 with clock := count2 } h1' h2'
  case letErr =>
    intro ck env n e1 e2 err s s' he1 he1_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have h1' := he1_ih count count' s' (.err err)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.letErr true env n e1 e2 err
      { s with clock := count } { s' with clock := count' } h1'
  case letrecOk =>
    intro ck env funs e bv s hdistinct heval heval_ih
    rcases bv with ⟨s3, r3⟩
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have h' := heval_ih count count' s3 r3
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.letrecOk true env funs e
      ({ s3 with clock := count' }, r3) { s with clock := count } hdistinct h'
  case letrecBad =>
    intro ck env funs e s hdistinct
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hcount' : count' = count := by omega
    subst count'
    exact BigStepEvaluate.letrecBad true env funs e { s with clock := count } hdistinct
  case tannot =>
    intro ck env e t s bv heval heval_ih
    rcases bv with ⟨s3, r3⟩
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have h' := heval_ih count count' s3 r3
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.tannot true env e t { s with clock := count }
      ({ s3 with clock := count' }, r3) h'
  case lannot =>
    intro ck env e l s bv heval heval_ih
    rcases bv with ⟨s3, r3⟩
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have h' := heval_ih count count' s3 r3
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluate.lannot true env e l { s with clock := count }
      ({ s3 with clock := count' }, r3) h'
  case nil =>
    intro ck env s
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hcount' : count' = count := by omega
    subst count'
    exact BigStepEvaluateList.nil true env { s with clock := count }
  case consVal =>
    intro ck env e es v vs s1 s2 s3 he hlist he_ih hlist_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hle1 : s2.clock ≤ s1.clock := evalClockLe he hck
    have hle2 : s3.clock ≤ s2.clock := listClockLe hlist hck
    let count2 : Nat := s2.clock - $scExtra
    have hcount2 : count2 = s2.clock - $scExtra := rfl
    have hc2 : s2.clock = count2 + $scExtra := by omega
    have h1' := he_ih count count2 s2 (.val v)
      ⟨hsclk, rfl, hc2, hck⟩
    have h2' := hlist_ih count2 count' s3 (.val vs)
      ⟨hc2, rfl, hs'clk, hck⟩
    exact BigStepEvaluateList.consVal true env e es v vs
      { s1 with clock := count } { s2 with clock := count2 }
      { s3 with clock := count' } h1' h2'
  case consErr =>
    intro ck env e es err s s' he he_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have h1' := he_ih count count' s' (.err err)
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluateList.consErr true env e es err
      { s with clock := count } { s' with clock := count' } h1'
  case consTailErr =>
    intro ck env e es v err s1 s2 s3 he hlist he_ih hlist_ih
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hle1 : s2.clock ≤ s1.clock := evalClockLe he hck
    have hle2 : s3.clock ≤ s2.clock := listClockLe hlist hck
    let count2 : Nat := s2.clock - $scExtra
    have hcount2 : count2 = s2.clock - $scExtra := rfl
    have hc2 : s2.clock = count2 + $scExtra := by omega
    have h1' := he_ih count count2 s2 (.val v)
      ⟨hsclk, rfl, hc2, hck⟩
    have h2' := hlist_ih count2 count' s3 (.err err)
      ⟨hc2, rfl, hs'clk, hck⟩
    exact BigStepEvaluateList.consTailErr true env e es v err
      { s1 with clock := count } { s2 with clock := count2 }
      { s3 with clock := count' } h1' h2'
  case nil =>
    intro ck env v err_v s
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hcount' : count' = count := by omega
    subst count'
    exact BigStepEvaluateMatch.nil true env v err_v { s with clock := count }
  case consMatch =>
    intro ck env env' v p pes e bv err_v s hdistinct hmatch heval heval_ih
    rcases bv with ⟨s3, r3⟩
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have h' := heval_ih count count' s3 r3
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluateMatch.consMatch true env env' v p pes e
      ({ s3 with clock := count' }, r3) err_v { s with clock := count }
      hdistinct hmatch h'
  case consNoMatch =>
    intro ck env v p e pes bv s err_v hdistinct hmatch hrest hrest_ih
    rcases bv with ⟨s3, r3⟩
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have h' := hrest_ih count count' s3 r3
      ⟨hsclk, rfl, hs'clk, hck⟩
    exact BigStepEvaluateMatch.consNoMatch true env v p e pes
      ({ s3 with clock := count' }, r3) { s with clock := count } err_v
      hdistinct hmatch h'
  case consTypeError =>
    intro ck env v p e pes s err_v hmatch
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hcount' : count' = count := by omega
    subst count'
    exact BigStepEvaluateMatch.consTypeError true env v p e pes
      { s with clock := count } err_v hmatch
  case consBadBindings =>
    intro ck env v p e pes s err_v hdistinct
    intro count count' scS scR hr
    obtain ⟨hsclk, hr1, hs'clk, hck⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr1
    have hcount' : count' = count := by omega
    subst count'
    exact BigStepEvaluateMatch.consBadBindings true env v p e pes
      { s with clock := count } err_v hdistinct
))
private theorem bigStepEvaluateSubFromCounter {σ : Type} (extra : Nat) :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
      (r1 : State σ × Result Value Value),
      BigStepEvaluate ck env s e r1 →
      ∀ (count count' : Nat) (s' : State σ) (r' : Result Value Value),
        s.clock = count + extra ∧ r1 = (s', r') ∧
          s'.clock = count' + extra ∧ ck = true →
        BigStepEvaluate true env { s with clock := count } e
          ({ s' with clock := count' }, r') := by
  intro ck env s e r1 h
  apply BigStepEvaluate.rec
    (motive_1 := fun ck env s e r1 _ =>
      ∀ (count count' : Nat) (s' : State σ) (r' : Result Value Value),
        s.clock = count + extra ∧ r1 = (s', r') ∧
          s'.clock = count' + extra ∧ ck = true →
        BigStepEvaluate true env { s with clock := count } e
          ({ s' with clock := count' }, r'))
    (motive_2 := fun ck env s es r1 _ =>
      ∀ (count count' : Nat) (s' : State σ)
        (r' : Result (List Value) Value),
        s.clock = count + extra ∧ r1 = (s', r') ∧
          s'.clock = count' + extra ∧ ck = true →
        BigStepEvaluateList true env { s with clock := count } es
          ({ s' with clock := count' }, r'))
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ∀ (count count' : Nat) (s' : State σ) (r' : Result Value Value),
        s.clock = count + extra ∧ r1 = (s', r') ∧
          s'.clock = count' + extra ∧ ck = true →
        BigStepEvaluateMatch true env { s with clock := count } v pes err_v
          ({ s' with clock := count' }, r'))
  subFromCounterCases extra
  case t => exact h

private theorem bigStepEvaluateListSubFromCounter {σ : Type} (extra : Nat) :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
      (es : List AstHOL.Exp) (r1 : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r1 →
      ∀ (count count' : Nat) (s' : State σ)
        (r' : Result (List Value) Value),
        s.clock = count + extra ∧ r1 = (s', r') ∧
          s'.clock = count' + extra ∧ ck = true →
        BigStepEvaluateList true env { s with clock := count } es
          ({ s' with clock := count' }, r') := by
  intro ck env s es r1 h
  apply BigStepEvaluateList.rec
    (motive_1 := fun ck env s e r1 _ =>
      ∀ (count count' : Nat) (s' : State σ) (r' : Result Value Value),
        s.clock = count + extra ∧ r1 = (s', r') ∧
          s'.clock = count' + extra ∧ ck = true →
        BigStepEvaluate true env { s with clock := count } e
          ({ s' with clock := count' }, r'))
    (motive_2 := fun ck env s es r1 _ =>
      ∀ (count count' : Nat) (s' : State σ)
        (r' : Result (List Value) Value),
        s.clock = count + extra ∧ r1 = (s', r') ∧
          s'.clock = count' + extra ∧ ck = true →
        BigStepEvaluateList true env { s with clock := count } es
          ({ s' with clock := count' }, r'))
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ∀ (count count' : Nat) (s' : State σ) (r' : Result Value Value),
        s.clock = count + extra ∧ r1 = (s', r') ∧
          s'.clock = count' + extra ∧ ck = true →
        BigStepEvaluateMatch true env { s with clock := count } v pes err_v
          ({ s' with clock := count' }, r'))
  subFromCounterCases extra
  case t => exact h

private theorem bigStepEvaluateMatchSubFromCounter {σ : Type} (extra : Nat) :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r1 : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r1 →
      ∀ (count count' : Nat) (s' : State σ) (r' : Result Value Value),
        s.clock = count + extra ∧ r1 = (s', r') ∧
          s'.clock = count' + extra ∧ ck = true →
        BigStepEvaluateMatch true env { s with clock := count } v pes err_v
          ({ s' with clock := count' }, r') := by
  intro ck env s v pes err_v r1 h
  apply BigStepEvaluateMatch.rec
    (motive_1 := fun ck env s e r1 _ =>
      ∀ (count count' : Nat) (s' : State σ) (r' : Result Value Value),
        s.clock = count + extra ∧ r1 = (s', r') ∧
          s'.clock = count' + extra ∧ ck = true →
        BigStepEvaluate true env { s with clock := count } e
          ({ s' with clock := count' }, r'))
    (motive_2 := fun ck env s es r1 _ =>
      ∀ (count count' : Nat) (s' : State σ)
        (r' : Result (List Value) Value),
        s.clock = count + extra ∧ r1 = (s', r') ∧
          s'.clock = count' + extra ∧ ck = true →
        BigStepEvaluateList true env { s with clock := count } es
          ({ s' with clock := count' }, r'))
    (motive_3 := fun ck env s v pes err_v r1 _ =>
      ∀ (count count' : Nat) (s' : State σ) (r' : Result Value Value),
        s.clock = count + extra ∧ r1 = (s', r') ∧
          s'.clock = count' + extra ∧ ck = true →
        BigStepEvaluateMatch true env { s with clock := count } v pes err_v
          ({ s' with clock := count' }, r'))
  subFromCounterCases extra
  case t => exact h

/-- HOL `sub_from_counter` (`bigClockScript.sml:746-827`).
    Proof-length note: HOL's proof is 55 lines; this port is about 14x that
    with the shared 631-line file-local `subFromCounterCases` macro and the
    private clock/relation helpers counted by hand (about 770 lines), because
    every constructor case constructs explicit shifted intermediate counters. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "sub_from_counter" 746]
theorem subFromCounter {σ : Type} (extra : Nat) :
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
        (r1 : State σ × Result Value Value),
      BigStepEvaluate ck env s e r1 →
        ∀ (count count' : Nat) (s' : State σ) (r' : Result Value Value),
          s.clock = count + extra ∧ r1 = (s', r') ∧
            s'.clock = count' + extra ∧ ck = true →
          BigStepEvaluate true env { s with clock := count } e
            ({ s' with clock := count' }, r')) ∧
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ)
        (es : List AstHOL.Exp) (r1 : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r1 →
        ∀ (count count' : Nat) (s' : State σ)
          (r' : Result (List Value) Value),
          s.clock = count + extra ∧ r1 = (s', r') ∧
            s'.clock = count' + extra ∧ ck = true →
          BigStepEvaluateList true env { s with clock := count } es
            ({ s' with clock := count' }, r')) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r1 : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r1 →
        ∀ (count count' : Nat) (s' : State σ) (r' : Result Value Value),
          s.clock = count + extra ∧ r1 = (s', r') ∧
            s'.clock = count' + extra ∧ ck = true →
          BigStepEvaluateMatch true env { s with clock := count } v pes err_v
            ({ s' with clock := count' }, r') := by
  refine ⟨?_, ?_, ?_⟩
  · intro ck env s e r1 h count count' s' r' hr
    exact bigStepEvaluateSubFromCounter extra ck env s e r1 h
      count count' s' r' hr
  · intro ck env s es r1 h count count' s' r' hr
    exact bigStepEvaluateListSubFromCounter extra ck env s es r1 h
      count count' s' r' hr
  · intro ck env s v pes err_v r1 h count count' s' r' hr
    exact bigStepEvaluateMatchSubFromCounter extra ck env s v pes err_v r1 h
      count count' s' r' hr


/-- HOL `clocked_min_counter` (`bigClockScript.sml:829-839`).
    Proof-length note: HOL's proof is 4 lines; this port is 8 own lines (2x),
    because it derives the clock inequality and instantiates subFromCounter
    through omega. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "clocked_min_counter" 829]
theorem clockedMinCounter {σ : Type} :
    ∀ (s : State σ) (env : SemEnv Value) (e : AstHOL.Exp)
      (s' : State σ) (r' : Result Value Value),
      BigStepEvaluate true env s e (s', r') →
        BigStepEvaluate true env { s with clock := s.clock - s'.clock } e
          ({ s' with clock := 0 }, r') := by
  intro s env e s' r' h
  have hle : s'.clock ≤ s.clock := evalClockLe h rfl
  have hrel := (subFromCounter (σ := σ) (extra := s'.clock)).1
    true env s e (s', r') h (s.clock - s'.clock) 0 s' r'
    ⟨by omega, rfl, by omega, rfl⟩
  exact hrel

/-- HOL `clocked_min_counter_list`
    (`bigClockScript.sml:841-848`).
    Proof-length note: HOL's proof is 2 lines; this port is 8 own lines (4x),
    because it derives the clock inequality and instantiates subFromCounter's
    list conjunct through omega. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "clocked_min_counter_list" 841]
theorem clockedMinCounterList {σ : Type} :
    ∀ (s : State σ) (env : SemEnv Value) (e : List AstHOL.Exp)
      (s' : State σ) (r' : Result (List Value) Value),
      BigStepEvaluateList true env s e (s', r') →
        BigStepEvaluateList true env { s with clock := s.clock - s'.clock } e
          ({ s' with clock := 0 }, r') := by
  intro s env e s' r' h
  have hle : s'.clock ≤ s.clock := listClockLe h rfl
  have hrel := (subFromCounter (σ := σ) (extra := s'.clock)).2.1
    true env s e (s', r') h (s.clock - s'.clock) 0 s' r'
    ⟨by omega, rfl, by omega, rfl⟩
  exact hrel

/-- HOL `big_clocked_to_unclocked`
    (`bigClockScript.sml:850-857`).
    Proof-length note: HOL's proof is 2 lines; this port is 8 own lines (4x),
    because it destructs the conjunction and constructs the unclocked
    equivalence witness explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "big_clocked_to_unclocked" 850]
theorem bigClockedToUnclocked {σ : Type} :
    ∀ (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
      (s' : State σ) (r : Result Value Value),
      (BigStepEvaluate true env s e (s', r) ∧
        r ≠ .err (.abort .timeoutError)) →
      BigStepEvaluate false env s e ({ s' with clock := s.clock }, r) := by
  intro env s e s' r h
  obtain ⟨hT, hne⟩ := h
  have hmin := clockedMinCounter s env e s' r hT
  refine (bigClockedUnclockedEquiv s env e
    ({ s' with clock := s.clock }) r).mpr ?_
  refine ⟨s.clock - s'.clock, ?_, hne, by simp⟩
  simpa [State.mk] using hmin

/-- HOL `big_clocked_to_unclocked_list`
    (`bigClockScript.sml:859-871`).
    Proof-length note: HOL's proof is 6 lines; this port is 9 own lines
    (1.5x), within twice HOL's proof. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "big_clocked_to_unclocked_list" 859]
theorem bigClockedToUnclockedList {σ : Type} :
    ∀ (env : SemEnv Value) (s : State σ) (e : List AstHOL.Exp)
      (r : State σ × Result (List Value) Value),
      (BigStepEvaluateList true env s e r ∧
        r.2 ≠ .err (.abort .timeoutError)) →
      BigStepEvaluateList false env s e ({ r.1 with clock := s.clock }, r.2) := by
  intro env s e r h
  obtain ⟨hT, hne⟩ := h
  rcases r with ⟨s', r'⟩
  have hmin := clockedMinCounterList s env e s' r' hT
  refine (bigClockedUnclockedEquivList s env e
    ({ s' with clock := s.clock }) r').mpr ?_
  refine ⟨s.clock - s'.clock, ?_, hne, by simp⟩
  simpa [State.mk] using hmin

end Flapjack.AltSemantics
