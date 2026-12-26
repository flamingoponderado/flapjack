module

public import Flapjack.AltSemantics.BigClock
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-!
# `bigClockScript`: declaration evaluation clock properties

Counterpart of the declaration part of
`cakeml/semantics/alt_semantics/proofs/bigClockScript.sml`.
-/

namespace Flapjack.AltSemantics

open Flapjack AstHOL SemanticPrimitivesHOL NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

private theorem bigStepEvaluateDecClockedToUnclocked {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env st d res →
        (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
          ∀ c, BigStepEvaluateDec false env { st with clock := c } d
            ({ res.1 with clock := c }, res.2) := by
  intro ck env st d res h
  apply BigStepEvaluateDec.rec
    (motive_1 := fun env st d res (_ : BigStepEvaluateDec ck env st d res) =>
      (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
        ∀ c, BigStepEvaluateDec false env { st with clock := c } d
          ({ res.1 with clock := c }, res.2))
    (motive_2 := fun env st ds res (_ : BigStepEvaluateDecs ck env st ds res) =>
      (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
        ∀ c, BigStepEvaluateDecs false env { st with clock := c } ds
          ({ res.1 with clock := c }, res.2))
  case dletMatch =>
    intro env p e v env' s1 s2 locs heval hdistinct hevery hmatch hprem c
    have heval' := bigUnclockedIgnore.1 ck env s1 e (s2, .val v) heval c s2
      (.val v) ⟨rfl, by simp⟩
    exact BigStepEvaluateDec.dletMatch false env p e v env'
      { s1 with clock := c } { s2 with clock := c } locs heval' hdistinct
      hevery hmatch
  case dletNoMatch =>
    intro env p e v s1 s2 locs heval hdistinct hevery hmatch hprem c
    have heval' := bigUnclockedIgnore.1 ck env s1 e (s2, .val v) heval c s2
      (.val v) ⟨rfl, by simp⟩
    exact BigStepEvaluateDec.dletNoMatch false env p e v
      { s1 with clock := c } { s2 with clock := c } locs heval' hdistinct
      hevery hmatch
  case dletTypeError =>
    intro env p e v s1 s2 locs heval hdistinct hevery hmatch hprem c
    have heval' := bigUnclockedIgnore.1 ck env s1 e (s2, .val v) heval c s2
      (.val v) ⟨rfl, by simp⟩
    exact BigStepEvaluateDec.dletTypeError false env p e v
      { s1 with clock := c } { s2 with clock := c } locs heval' hdistinct
      hevery hmatch
  case dletBadBindings =>
    intro env p e s locs hbad hprem c
    exact BigStepEvaluateDec.dletBadBindings false env p e
      { s with clock := c } locs hbad
  case dletErr =>
    intro env p e err s s' locs heval hdistinct hevery hprem c
    have hne : (.err err : Result Value Value) ≠ .err (.abort .timeoutError) := by
      intro heq
      exact hprem.2 (by simpa using heq)
    have heval' := bigUnclockedIgnore.1 ck env s e (s', .err err) heval c s'
      (.err err) ⟨rfl, hne⟩
    simpa using BigStepEvaluateDec.dletErr false env p e err
      { s with clock := c } { s' with clock := c } locs heval' hdistinct hevery
  case dletrecOk =>
    intro env funs s locs hdistinct hevery hprem c
    exact BigStepEvaluateDec.dletrecOk false env funs
      { s with clock := c } locs hdistinct hevery
  case dletrecBad =>
    intro env funs s locs hbad hprem c
    exact BigStepEvaluateDec.dletrecBad false env funs
      { s with clock := c } locs hbad
  case dtypeOk =>
    intro env tds s locs hcheck hprem c
    simpa using
      (BigStepEvaluateDec.dtypeOk false env tds { s with clock := c } locs hcheck)
  case dtypeBad =>
    intro env tds s locs hcheck hprem c
    simpa using BigStepEvaluateDec.dtypeBad false env tds
      { s with clock := c } locs hcheck
  case denvSome =>
    intro env st x es' n hdecl hprem c
    simpa using
      (BigStepEvaluateDec.denvSome false env { st with clock := c } x es' n hdecl)
  case denvNone =>
    intro env st n hdecl hprem c
    simpa using BigStepEvaluateDec.denvNone false env { st with clock := c } n hdecl
  case dtabbrev =>
    intro env tvs tn t s locs hprem c
    simpa using BigStepEvaluateDec.dtabbrev false env tvs tn t
      { s with clock := c } locs
  case dexn =>
    intro env cn ts s locs hprem c
    simpa using
      (BigStepEvaluateDec.dexn false env cn ts { s with clock := c } locs)
  case dmodVal =>
    intro s1 s2 env ds mn newEnv hdecs ih hprem c
    have hne : (.val newEnv : Result (SemEnv Value) Value) ≠
        .err (.abort .timeoutError) := by simp
    simpa using BigStepEvaluateDec.dmodVal false { s1 with clock := c }
      { s2 with clock := c } env ds mn newEnv (ih ⟨hprem.1, hne⟩ c)
  case dmodErr =>
    intro s1 s2 env ds mn err hdecs ih hprem c
    simpa using BigStepEvaluateDec.dmodErr false { s1 with clock := c }
      { s2 with clock := c } env ds mn err (ih hprem c)
  case dlocalOk =>
    intro s1 s2 env lds ds newEnv r hlds hds ihlds ihds hprem c
    have hner : r.2 ≠ .err (.abort .timeoutError) := by
      simpa using hprem.2
    have hlds' := ihlds ⟨hprem.1, by simp⟩ c
    have hds' := ihds ⟨hprem.1, hner⟩ c
    simpa using BigStepEvaluateDec.dlocalOk false { s1 with clock := c }
      { s2 with clock := c } env lds ds newEnv
      ({ r.1 with clock := c }, r.2) hlds' hds'
  case dlocalErr =>
    intro s1 s2 env lds ds err hlds ih hprem c
    have hner : (.err err : Result (SemEnv Value) Value) ≠
        .err (.abort .timeoutError) := by
      simpa using hprem.2
    have hlds' := ih ⟨hprem.1, hner⟩ c
    simpa using BigStepEvaluateDec.dlocalErr false { s1 with clock := c }
      { s2 with clock := c } env lds ds err hlds'
  case nil =>
    intro env s hprem c
    simpa using BigStepEvaluateDecs.nil false env { s with clock := c }
  case consErr =>
    intro s1 s2 env d ds err hdec ih hprem c
    have hne : (.err err : Result (SemEnv Value) Value) ≠
        .err (.abort .timeoutError) := by
      intro heq
      exact hprem.2 (by simpa using heq)
    simpa using BigStepEvaluateDecs.consErr false { s1 with clock := c }
      { s2 with clock := c } env d ds err (ih ⟨hprem.1, hne⟩ c)
  case consVal =>
    intro s1 s2 s3 env d ds newEnv r hdec hdecs ihdec ihdecs hprem c
    have hdec' := ihdec ⟨hprem.1, by simp⟩ c
    have hne : r ≠ .err (.abort .timeoutError) := by
      intro heq
      cases r with
      | val _ => simp at heq
      | err e =>
          have h2 : (.err e : Result (SemEnv Value) Value) ≠
              .err (.abort .timeoutError) := by
            simpa [combineDecResult] using hprem.2
          exact h2 heq
    have hdecs' := ihdecs ⟨hprem.1, hne⟩ c
    simpa using BigStepEvaluateDecs.consVal false { s1 with clock := c }
      { s2 with clock := c } { s3 with clock := c } env d ds newEnv r
      hdec' hdecs'
  case t => exact h

private theorem bigStepEvaluateDecsClockedToUnclocked {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env st ds res →
        (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
          ∀ c, BigStepEvaluateDecs false env { st with clock := c } ds
            ({ res.1 with clock := c }, res.2) := by
  intro ck env st ds res h
  apply BigStepEvaluateDecs.rec
    (motive_1 := fun (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value)
      (_ : BigStepEvaluateDec ck env st d res) => True)
    (motive_2 := fun env st ds res (_ : BigStepEvaluateDecs ck env st ds res) =>
      (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
        ∀ c, BigStepEvaluateDecs false env { st with clock := c } ds
          ({ res.1 with clock := c }, res.2))
  all_goals
    try
      intros
      trivial
  case nil =>
    intro env s hprem c
    simpa using BigStepEvaluateDecs.nil false env { s with clock := c }
  case consErr =>
    intro s1 s2 env d ds err hdec ih hprem c
    have hne : (.err err : Result (SemEnv Value) Value) ≠
        .err (.abort .timeoutError) := by
      intro heq
      exact hprem.2 (by simpa using heq)
    have hdec' := bigStepEvaluateDecClockedToUnclocked ck env s1 d
      (s2, .err err) hdec ⟨hprem.1, hne⟩ c
    simpa using BigStepEvaluateDecs.consErr false { s1 with clock := c }
      { s2 with clock := c } env d ds err hdec'
  case consVal =>
    intro s1 s2 s3 env d ds newEnv r hdec hdecs ihdec ihdecs hprem c
    have hdec' := bigStepEvaluateDecClockedToUnclocked ck env s1 d
      (s2, .val newEnv) hdec ⟨hprem.1, by simp⟩ c
    have hne : r ≠ .err (.abort .timeoutError) := by
      intro heq
      cases r with
      | val _ => simp at heq
      | err e =>
          have h2 : (.err e : Result (SemEnv Value) Value) ≠
              .err (.abort .timeoutError) := by
            simpa [combineDecResult] using hprem.2
          exact h2 heq
    have hdecs' := ihdecs ⟨hprem.1, hne⟩ c
    simpa using BigStepEvaluateDecs.consVal false { s1 with clock := c }
      { s2 with clock := c } { s3 with clock := c } env d ds newEnv r
      hdec' hdecs'

/-- HOL `evaluate_decs_clocked_to_unclocked_lemma`
    (`bigClockScript.sml:873-911`, `[local]`).
    Proof-length note: HOL's proof is 26 lines; this port is about 6.7x that
    with the private `bigStepEvaluateDecClockedToUnclocked` and
    `bigStepEvaluateDecsClockedToUnclocked` helpers counted (2 own lines),
    because the declaration relation constructors and the expression
    clock-ignore step are discharged explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "evaluate_decs_clocked_to_unclocked_lemma" 873]
theorem evaluateDecsClockedToUnclockedLemma {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env st d res →
        (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
          ∀ c, BigStepEvaluateDec false env { st with clock := c } d
            ({ res.1 with clock := c }, res.2)) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env st ds res →
        (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
          ∀ c, BigStepEvaluateDecs false env { st with clock := c } ds
            ({ res.1 with clock := c }, res.2) :=
  ⟨bigStepEvaluateDecClockedToUnclocked,
    bigStepEvaluateDecsClockedToUnclocked⟩

/-- HOL `evaluate_decs_clocked_to_unclocked`
    (`bigClockScript.sml:913-916`). The HOL theorem is derived from the lemma
    by `CONJUNCTS`, `Q.SPEC T` and `SIMP_RULE` without a separate proof, so no
    proof-length ratio applies. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "evaluate_decs_clocked_to_unclocked" 913]
theorem evaluateDecsClockedToUnclocked {σ : Type} :
    (∀ (env : SemEnv Value) (st : State σ) (d : Dec)
      (p_1 : State σ) (p_2 : Result (SemEnv Value) Value),
      BigStepEvaluateDec true env st d (p_1, p_2) ∧
        p_2 ≠ .err (.abort .timeoutError) →
        ∀ c, BigStepEvaluateDec false env { st with clock := c } d
          ({ p_1 with clock := c }, p_2)) ∧
    ∀ (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (p_1 : State σ) (p_2 : Result (SemEnv Value) Value),
      BigStepEvaluateDecs true env st ds (p_1, p_2) ∧
        p_2 ≠ .err (.abort .timeoutError) →
        ∀ c, BigStepEvaluateDecs false env { st with clock := c } ds
          ({ p_1 with clock := c }, p_2) := by
  constructor
  · intro env st d p_1 p_2 h
    exact evaluateDecsClockedToUnclockedLemma.1 true env st d (p_1, p_2)
      h.1 ⟨rfl, h.2⟩
  · intro env st ds p_1 p_2 h
    exact evaluateDecsClockedToUnclockedLemma.2 true env st ds (p_1, p_2)
      h.1 ⟨rfl, h.2⟩

private theorem bigStepEvaluateDecAddToClock {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env st d res →
        (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
          ∀ extra, BigStepEvaluateDec true env
            { st with clock := st.clock + extra } d
            ({ res.1 with clock := res.1.clock + extra }, res.2) := by
  intro ck env st d res h
  apply BigStepEvaluateDec.rec
    (motive_1 := fun env st d res (_ : BigStepEvaluateDec ck env st d res) =>
      (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
        ∀ extra, BigStepEvaluateDec true env
          { st with clock := st.clock + extra } d
          ({ res.1 with clock := res.1.clock + extra }, res.2))
    (motive_2 := fun env st ds res (_ : BigStepEvaluateDecs ck env st ds res) =>
      (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
        ∀ extra, BigStepEvaluateDecs true env
          { st with clock := st.clock + extra } ds
          ({ res.1 with clock := res.1.clock + extra }, res.2))
  case dletMatch =>
    intro env p e v env' s1 s2 locs heval hdistinct hevery hmatch hprem extra
    have heval' := addToCounter.1 ck env s1 e (s2, .val v) heval s2 (.val v)
      extra ⟨rfl, by simp, hprem.1⟩
    simpa using BigStepEvaluateDec.dletMatch true env p e v env'
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra } locs heval' hdistinct hevery hmatch
  case dletNoMatch =>
    intro env p e v s1 s2 locs heval hdistinct hevery hmatch hprem extra
    have heval' := addToCounter.1 ck env s1 e (s2, .val v) heval s2 (.val v)
      extra ⟨rfl, by simp, hprem.1⟩
    simpa using BigStepEvaluateDec.dletNoMatch true env p e v
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra } locs heval' hdistinct hevery hmatch
  case dletTypeError =>
    intro env p e v s1 s2 locs heval hdistinct hevery hmatch hprem extra
    have heval' := addToCounter.1 ck env s1 e (s2, .val v) heval s2 (.val v)
      extra ⟨rfl, by simp, hprem.1⟩
    simpa using BigStepEvaluateDec.dletTypeError true env p e v
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra } locs heval' hdistinct hevery hmatch
  case dletBadBindings =>
    intro env p e s locs hbad hprem extra
    simpa using BigStepEvaluateDec.dletBadBindings true env p e
      { s with clock := s.clock + extra } locs hbad
  case dletErr =>
    intro env p e err s s' locs heval hdistinct hevery hprem extra
    have hne : (.err err : Result Value Value) ≠ .err (.abort .timeoutError) := by
      intro heq
      exact hprem.2 (by simpa using heq)
    have heval' := addToCounter.1 ck env s e (s', .err err) heval s' (.err err)
      extra ⟨rfl, hne, hprem.1⟩
    simpa using BigStepEvaluateDec.dletErr true env p e err
      { s with clock := s.clock + extra }
      { s' with clock := s'.clock + extra } locs heval' hdistinct hevery
  case dletrecOk =>
    intro env funs s locs hdistinct hevery hprem extra
    simpa using BigStepEvaluateDec.dletrecOk true env funs
      { s with clock := s.clock + extra } locs hdistinct hevery
  case dletrecBad =>
    intro env funs s locs hbad hprem extra
    simpa using BigStepEvaluateDec.dletrecBad true env funs
      { s with clock := s.clock + extra } locs hbad
  case dtypeOk =>
    intro env tds s locs hcheck hprem extra
    simpa using BigStepEvaluateDec.dtypeOk true env tds
      { s with clock := s.clock + extra } locs hcheck
  case dtypeBad =>
    intro env tds s locs hcheck hprem extra
    simpa using BigStepEvaluateDec.dtypeBad true env tds
      { s with clock := s.clock + extra } locs hcheck
  case denvSome =>
    intro env st x es' n hdecl hprem extra
    simpa using BigStepEvaluateDec.denvSome true env
      { st with clock := st.clock + extra } x es' n hdecl
  case denvNone =>
    intro env st n hdecl hprem extra
    simpa using BigStepEvaluateDec.denvNone true env
      { st with clock := st.clock + extra } n hdecl
  case dtabbrev =>
    intro env tvs tn t s locs hprem extra
    simpa using BigStepEvaluateDec.dtabbrev true env tvs tn t
      { s with clock := s.clock + extra } locs
  case dexn =>
    intro env cn ts s locs hprem extra
    simpa using BigStepEvaluateDec.dexn true env cn ts
      { s with clock := s.clock + extra } locs
  case dmodVal =>
    intro s1 s2 env ds mn newEnv hdecs ih hprem extra
    have hne : (.val newEnv : Result (SemEnv Value) Value) ≠
        .err (.abort .timeoutError) := by simp
    have hdecs' := ih ⟨hprem.1, hne⟩ extra
    simpa using BigStepEvaluateDec.dmodVal true
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra } env ds mn newEnv hdecs'
  case dmodErr =>
    intro s1 s2 env ds mn err hdecs ih hprem extra
    have hne : (.err err : Result (SemEnv Value) Value) ≠
        .err (.abort .timeoutError) := by
      intro heq
      exact hprem.2 (by simpa using heq)
    have hdecs' := ih ⟨hprem.1, hne⟩ extra
    simpa using BigStepEvaluateDec.dmodErr true
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra } env ds mn err hdecs'
  case dlocalOk =>
    intro s1 s2 env lds ds newEnv r hlds hds ihlds ihds hprem extra
    have hner : r.2 ≠ .err (.abort .timeoutError) := by
      simpa using hprem.2
    have hlds' := ihlds ⟨hprem.1, by simp⟩ extra
    have hds' := ihds ⟨hprem.1, hner⟩ extra
    simpa using BigStepEvaluateDec.dlocalOk true
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra } env lds ds newEnv
      ({ r.1 with clock := r.1.clock + extra }, r.2) hlds' hds'
  case dlocalErr =>
    intro s1 s2 env lds ds err hlds ih hprem extra
    have hner : (.err err : Result (SemEnv Value) Value) ≠
        .err (.abort .timeoutError) := by
      simpa using hprem.2
    have hlds' := ih ⟨hprem.1, hner⟩ extra
    simpa using BigStepEvaluateDec.dlocalErr true
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra } env lds ds err hlds'
  case nil =>
    intro env s hprem extra
    simpa using BigStepEvaluateDecs.nil true env
      { s with clock := s.clock + extra }
  case consErr =>
    intro s1 s2 env d ds err hdec ih hprem extra
    have hne : (.err err : Result (SemEnv Value) Value) ≠
        .err (.abort .timeoutError) := by
      intro heq
      exact hprem.2 (by simpa using heq)
    simpa using BigStepEvaluateDecs.consErr true
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra } env d ds err
      (ih ⟨hprem.1, hne⟩ extra)
  case consVal =>
    intro s1 s2 s3 env d ds newEnv r hdec hdecs ihdec ihdecs hprem extra
    have hdec' := ihdec ⟨hprem.1, by simp⟩ extra
    have hne : r ≠ .err (.abort .timeoutError) := by
      intro heq
      cases r with
      | val _ => simp at heq
      | err e =>
          have h2 : (.err e : Result (SemEnv Value) Value) ≠
              .err (.abort .timeoutError) := by
            simpa [combineDecResult] using hprem.2
          exact h2 heq
    have hdecs' := ihdecs ⟨hprem.1, hne⟩ extra
    simpa using BigStepEvaluateDecs.consVal true
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      { s3 with clock := s3.clock + extra } env d ds newEnv r
      hdec' hdecs'
  case t => exact h

private theorem bigStepEvaluateDecsAddToClock {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env st ds res →
        (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
          ∀ extra, BigStepEvaluateDecs true env
            { st with clock := st.clock + extra } ds
            ({ res.1 with clock := res.1.clock + extra }, res.2) := by
  intro ck env st ds res h
  apply BigStepEvaluateDecs.rec
    (motive_1 := fun (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value)
      (_ : BigStepEvaluateDec ck env st d res) => True)
    (motive_2 := fun env st ds res (_ : BigStepEvaluateDecs ck env st ds res) =>
      (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
        ∀ extra, BigStepEvaluateDecs true env
          { st with clock := st.clock + extra } ds
          ({ res.1 with clock := res.1.clock + extra }, res.2))
  all_goals
    try
      intros
      trivial
  case nil =>
    intro env s hprem extra
    simpa using BigStepEvaluateDecs.nil true env
      { s with clock := s.clock + extra }
  case consErr =>
    intro s1 s2 env d ds err hdec ihdec hprem extra
    have hne : (.err err : Result (SemEnv Value) Value) ≠
        .err (.abort .timeoutError) := by
      intro heq
      exact hprem.2 (by simpa using heq)
    have hdec' := bigStepEvaluateDecAddToClock ck env s1 d (s2, .err err)
      hdec ⟨hprem.1, hne⟩ extra
    simpa using BigStepEvaluateDecs.consErr true
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra } env d ds err hdec'
  case consVal =>
    intro s1 s2 s3 env d ds newEnv r hdec hdecs ihdec ihdecs hprem extra
    have hdec' := bigStepEvaluateDecAddToClock ck env s1 d (s2, .val newEnv)
      hdec ⟨hprem.1, by simp⟩ extra
    have hne : r ≠ .err (.abort .timeoutError) := by
      intro heq
      cases r with
      | val _ => simp at heq
      | err e =>
          have h2 : (.err e : Result (SemEnv Value) Value) ≠
              .err (.abort .timeoutError) := by
            simpa [combineDecResult] using hprem.2
          exact h2 heq
    have hdecs' := ihdecs ⟨hprem.1, hne⟩ extra
    simpa using BigStepEvaluateDecs.consVal true
      { s1 with clock := s1.clock + extra }
      { s2 with clock := s2.clock + extra }
      { s3 with clock := s3.clock + extra } env d ds newEnv r
      hdec' hdecs'

/-- HOL `evaluate_decs_add_to_clock_lemma`
    (`bigClockScript.sml:918-950`, `[local]`).
    Proof-length note: HOL's proof is 22 lines; this port is about 9x that
    with the private `bigStepEvaluateDecAddToClock` and
    `bigStepEvaluateDecsAddToClock` helpers counted (1 own line), because the
    declaration relation constructors and the expression add-to-counter step
    are discharged explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "evaluate_decs_add_to_clock_lemma" 918]
theorem evaluateDecsAddToClockLemma {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env st d res →
        (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
          ∀ extra, BigStepEvaluateDec true env
            { st with clock := st.clock + extra } d
            ({ res.1 with clock := res.1.clock + extra }, res.2)) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env st ds res →
        (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
          ∀ extra, BigStepEvaluateDecs true env
            { st with clock := st.clock + extra } ds
            ({ res.1 with clock := res.1.clock + extra }, res.2) :=
  ⟨bigStepEvaluateDecAddToClock, bigStepEvaluateDecsAddToClock⟩

/-- HOL `evaluate_decs_add_to_clock`
    (`bigClockScript.sml:952-955`). The HOL theorem is derived from the lemma
    by `CONJUNCTS`, `Q.SPEC T` and `SIMP_RULE` without a separate proof, so no
    proof-length ratio applies. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "evaluate_decs_add_to_clock" 952]
theorem evaluateDecsAddToClock {σ : Type} :
    (∀ (env : SemEnv Value) (st : State σ) (d : Dec)
      (p_1 : State σ) (p_2 : Result (SemEnv Value) Value),
      BigStepEvaluateDec true env st d (p_1, p_2) ∧
        p_2 ≠ .err (.abort .timeoutError) →
        ∀ extra, BigStepEvaluateDec true env
          { st with clock := st.clock + extra } d
          ({ p_1 with clock := p_1.clock + extra }, p_2)) ∧
    ∀ (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (p_1 : State σ) (p_2 : Result (SemEnv Value) Value),
      BigStepEvaluateDecs true env st ds (p_1, p_2) ∧
        p_2 ≠ .err (.abort .timeoutError) →
        ∀ extra, BigStepEvaluateDecs true env
          { st with clock := st.clock + extra } ds
          ({ p_1 with clock := p_1.clock + extra }, p_2) := by
  constructor
  · intro env st d p_1 p_2 h
    exact evaluateDecsAddToClockLemma.1 true env st d (p_1, p_2)
      h.1 ⟨rfl, h.2⟩
  · intro env st ds p_1 p_2 h
    exact evaluateDecsAddToClockLemma.2 true env st ds (p_1, p_2)
      h.1 ⟨rfl, h.2⟩

end Flapjack.AltSemantics
