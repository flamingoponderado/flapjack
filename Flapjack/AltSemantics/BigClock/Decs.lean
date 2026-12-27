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
    `bigStepEvaluateDecsClockedToUnclocked` helpers counted (2 own lines and
    173 helper lines), because the declaration relation constructors and the
    expression clock-ignore step are discharged explicitly. -/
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
    `bigStepEvaluateDecsAddToClock` helpers counted (1 own line and 197 helper
    lines), because the declaration relation constructors and the expression
    add-to-counter step are discharged explicitly. -/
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

private theorem bigStepEvaluateDecClockMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env st d res →
        ck = true → res.1.clock ≤ st.clock := by
  intro ck env st d res h
  apply BigStepEvaluateDec.rec
    (motive_1 := fun env st d res (_ : BigStepEvaluateDec ck env st d res) =>
      ck = true → res.1.clock ≤ st.clock)
    (motive_2 := fun env st ds res (_ : BigStepEvaluateDecs ck env st ds res) =>
      ck = true → res.1.clock ≤ st.clock)
  case dletMatch =>
    intro env p e v env' s1 s2 locs heval hdistinct hevery hmatch hck
    simpa using clockMonotone.1 ck env s1 e (s2, .val v) heval s2 (.val v)
      ⟨rfl, hck⟩
  case dletNoMatch =>
    intro env p e v s1 s2 locs heval hdistinct hevery hmatch hck
    simpa using clockMonotone.1 ck env s1 e (s2, .val v) heval s2 (.val v)
      ⟨rfl, hck⟩
  case dletTypeError =>
    intro env p e v s1 s2 locs heval hdistinct hevery hmatch hck
    simpa using clockMonotone.1 ck env s1 e (s2, .val v) heval s2 (.val v)
      ⟨rfl, hck⟩
  case dletBadBindings =>
    intro env p e s locs hbad hck
    simp
  case dletErr =>
    intro env p e err s s' locs heval hdistinct hevery hck
    simpa using clockMonotone.1 ck env s e (s', .err err) heval s' (.err err)
      ⟨rfl, hck⟩
  case dletrecOk =>
    intro env funs s locs hdistinct hevery hck
    simp
  case dletrecBad =>
    intro env funs s locs hbad hck
    simp
  case dtypeOk =>
    intro env tds s locs hcheck hck
    simp
  case dtypeBad =>
    intro env tds s locs hcheck hck
    simp
  case denvSome =>
    intro env st x es' n hdecl hck
    simp
  case denvNone =>
    intro env st n hdecl hck
    simp
  case dtabbrev =>
    intro env tvs tn t s locs hck
    simp
  case dexn =>
    intro env cn ts s locs hck
    simp
  case dmodVal =>
    intro s1 s2 env ds mn newEnv hdecs ih hck
    simpa using ih hck
  case dmodErr =>
    intro s1 s2 env ds mn err hdecs ih hck
    simpa using ih hck
  case dlocalOk =>
    intro s1 s2 env lds ds newEnv r hlds hds ihlds ihds hck
    exact Nat.le_trans (ihds hck) (ihlds hck)
  case dlocalErr =>
    intro s1 s2 env lds ds err hlds ih hck
    simpa using ih hck
  case nil =>
    intro env s hck
    simp
  case consErr =>
    intro s1 s2 env d ds err hdec ih hck
    simpa using ih hck
  case consVal =>
    intro s1 s2 s3 env d ds newEnv r hdec hdecs ihdec ihdecs hck
    exact Nat.le_trans (ihdecs hck) (ihdec hck)
  case t => exact h

private theorem bigStepEvaluateDecsClockMono {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env st ds res →
        ck = true → res.1.clock ≤ st.clock := by
  intro ck env st ds res h
  apply BigStepEvaluateDecs.rec
    (motive_1 := fun (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value)
      (_ : BigStepEvaluateDec ck env st d res) => True)
    (motive_2 := fun env st ds res (_ : BigStepEvaluateDecs ck env st ds res) =>
      ck = true → res.1.clock ≤ st.clock)
  all_goals
    try
      intros
      trivial
  case nil =>
    intro env s hck
    simp
  case consErr =>
    intro s1 s2 env d ds err hdec ihdec hck
    simpa using bigStepEvaluateDecClockMono ck env s1 d (s2, .err err)
      hdec hck
  case consVal =>
    intro s1 s2 s3 env d ds newEnv r hdec hdecs ihdec ihdecs hck
    have h1 := bigStepEvaluateDecClockMono ck env s1 d (s2, .val newEnv)
      hdec hck
    exact Nat.le_trans (ihdecs hck) h1

/-- HOL `evaluate_decs_clock_mono_lemma`
    (`bigClockScript.sml:957-965`, `[local]`).
    Proof-length note: HOL's proof is 2 lines; this port is about 47.5x that
    with the private `bigStepEvaluateDecClockMono` and
    `bigStepEvaluateDecsClockMono` helpers counted (1 own line and 94 helper
    lines), because the two declaration recursors are discharged separately. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "evaluate_decs_clock_mono_lemma" 957]
theorem evaluateDecsClockMonoLemma {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env st d res →
        ck = true → res.1.clock ≤ st.clock) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env st ds res →
        ck = true → res.1.clock ≤ st.clock :=
  ⟨bigStepEvaluateDecClockMono, bigStepEvaluateDecsClockMono⟩

/-- HOL `evaluate_decs_clock_mono`
    (`bigClockScript.sml:967-970`). The HOL theorem is derived from the lemma
    by `CONJUNCTS`, `Q.SPEC T` and `SIMP_RULE` without a separate proof, so no
    proof-length ratio applies. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "evaluate_decs_clock_mono" 967]
theorem evaluateDecsClockMono {σ : Type} :
    (∀ (env : SemEnv Value) (st : State σ) (d : Dec)
      (p_1 : State σ) (p_2 : Result (SemEnv Value) Value),
      BigStepEvaluateDec true env st d (p_1, p_2) →
        p_1.clock ≤ st.clock) ∧
    ∀ (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (p_1 : State σ) (p_2 : Result (SemEnv Value) Value),
      BigStepEvaluateDecs true env st ds (p_1, p_2) →
        p_1.clock ≤ st.clock := by
  constructor
  · intro env st d p_1 p_2 h
    exact evaluateDecsClockMonoLemma.1 true env st d (p_1, p_2) h rfl
  · intro env st ds p_1 p_2 h
    exact evaluateDecsClockMonoLemma.2 true env st ds (p_1, p_2) h rfl

private theorem bigStepEvaluateDecMinClock {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env st d res →
        (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
          ∀ c, (c ≤ st.clock ∧ c ≤ res.1.clock) →
            BigStepEvaluateDec true env
              { st with clock := st.clock - c } d
              ({ res.1 with clock := res.1.clock - c }, res.2) := by
  intro ck env st d res h
  apply BigStepEvaluateDec.rec
    (motive_1 := fun env st d res (_ : BigStepEvaluateDec ck env st d res) =>
      (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
        ∀ c, (c ≤ st.clock ∧ c ≤ res.1.clock) →
          BigStepEvaluateDec true env
            { st with clock := st.clock - c } d
            ({ res.1 with clock := res.1.clock - c }, res.2))
    (motive_2 := fun env st ds res (_ : BigStepEvaluateDecs ck env st ds res) =>
      (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
        ∀ c, (c ≤ st.clock ∧ c ≤ res.1.clock) →
          BigStepEvaluateDecs true env
            { st with clock := st.clock - c } ds
            ({ res.1 with clock := res.1.clock - c }, res.2))
  case dletMatch =>
    intro env p e v env' s1 s2 locs heval hdistinct hevery hmatch hprem c hc
    have hc2 : c ≤ s2.clock := by simpa using hc.2
    have heval' := (subFromCounter (σ := σ) (extra := c)).1 ck env s1 e
      (s2, .val v) heval (s1.clock - c) (s2.clock - c) s2 (.val v)
      ⟨by omega, rfl, by omega, hprem.1⟩
    simpa using BigStepEvaluateDec.dletMatch true env p e v env'
      { s1 with clock := s1.clock - c } { s2 with clock := s2.clock - c }
      locs heval' hdistinct hevery hmatch
  case dletNoMatch =>
    intro env p e v s1 s2 locs heval hdistinct hevery hmatch hprem c hc
    have hc2 : c ≤ s2.clock := by simpa using hc.2
    have heval' := (subFromCounter (σ := σ) (extra := c)).1 ck env s1 e
      (s2, .val v) heval (s1.clock - c) (s2.clock - c) s2 (.val v)
      ⟨by omega, rfl, by omega, hprem.1⟩
    simpa using BigStepEvaluateDec.dletNoMatch true env p e v
      { s1 with clock := s1.clock - c } { s2 with clock := s2.clock - c }
      locs heval' hdistinct hevery hmatch
  case dletTypeError =>
    intro env p e v s1 s2 locs heval hdistinct hevery hmatch hprem c hc
    have hc2 : c ≤ s2.clock := by simpa using hc.2
    have heval' := (subFromCounter (σ := σ) (extra := c)).1 ck env s1 e
      (s2, .val v) heval (s1.clock - c) (s2.clock - c) s2 (.val v)
      ⟨by omega, rfl, by omega, hprem.1⟩
    simpa using BigStepEvaluateDec.dletTypeError true env p e v
      { s1 with clock := s1.clock - c } { s2 with clock := s2.clock - c }
      locs heval' hdistinct hevery hmatch
  case dletBadBindings =>
    intro env p e s locs hbad hprem c hc
    simpa using BigStepEvaluateDec.dletBadBindings true env p e
      { s with clock := s.clock - c } locs hbad
  case dletErr =>
    intro env p e err s s' locs heval hdistinct hevery hprem c hc
    have hc2 : c ≤ s'.clock := by simpa using hc.2
    have heval' := (subFromCounter (σ := σ) (extra := c)).1 ck env s e
      (s', .err err) heval (s.clock - c) (s'.clock - c) s' (.err err)
      ⟨by omega, rfl, by omega, hprem.1⟩
    simpa using BigStepEvaluateDec.dletErr true env p e err
      { s with clock := s.clock - c } { s' with clock := s'.clock - c }
      locs heval' hdistinct hevery
  case dletrecOk =>
    intro env funs s locs hdistinct hevery hprem c hc
    simpa using BigStepEvaluateDec.dletrecOk true env funs
      { s with clock := s.clock - c } locs hdistinct hevery
  case dletrecBad =>
    intro env funs s locs hbad hprem c hc
    simpa using BigStepEvaluateDec.dletrecBad true env funs
      { s with clock := s.clock - c } locs hbad
  case dtypeOk =>
    intro env tds s locs hcheck hprem c hc
    simpa using BigStepEvaluateDec.dtypeOk true env tds
      { s with clock := s.clock - c } locs hcheck
  case dtypeBad =>
    intro env tds s locs hcheck hprem c hc
    simpa using BigStepEvaluateDec.dtypeBad true env tds
      { s with clock := s.clock - c } locs hcheck
  case denvSome =>
    intro env st x es' n hdecl hprem c hc
    simpa using BigStepEvaluateDec.denvSome true env
      { st with clock := st.clock - c } x es' n hdecl
  case denvNone =>
    intro env st n hdecl hprem c hc
    simpa using BigStepEvaluateDec.denvNone true env
      { st with clock := st.clock - c } n hdecl
  case dtabbrev =>
    intro env tvs tn t s locs hprem c hc
    simpa using BigStepEvaluateDec.dtabbrev true env tvs tn t
      { s with clock := s.clock - c } locs
  case dexn =>
    intro env cn ts s locs hprem c hc
    simpa using BigStepEvaluateDec.dexn true env cn ts
      { s with clock := s.clock - c } locs
  case dmodVal =>
    intro s1 s2 env ds mn newEnv hdecs ih hprem c hc
    have hne : (.val newEnv : Result (SemEnv Value) Value) ≠
        .err (.abort .timeoutError) := by simp
    have hdecs' := ih ⟨hprem.1, hne⟩ c ⟨hc.1, hc.2⟩
    simpa using BigStepEvaluateDec.dmodVal true
      { s1 with clock := s1.clock - c } { s2 with clock := s2.clock - c }
      env ds mn newEnv hdecs'
  case dmodErr =>
    intro s1 s2 env ds mn err hdecs ih hprem c hc
    have hner : (.err err : Result (SemEnv Value) Value) ≠
        .err (.abort .timeoutError) := by
      simpa using hprem.2
    have hdecs' := ih ⟨hprem.1, hner⟩ c ⟨hc.1, hc.2⟩
    simpa using BigStepEvaluateDec.dmodErr true
      { s1 with clock := s1.clock - c } { s2 with clock := s2.clock - c }
      env ds mn err hdecs'
  case dlocalOk =>
    intro s1 s2 env lds ds newEnv r hlds hds ihlds ihds hprem c hc
    have hner : r.2 ≠ .err (.abort .timeoutError) := by
      simpa using hprem.2
    have hle_hds : r.1.clock ≤ s2.clock :=
      bigStepEvaluateDecsClockMono ck (extendDecEnv newEnv env) s2 ds r
        hds hprem.1
    have hcs2 : c ≤ s2.clock := Nat.le_trans hc.2 hle_hds
    have hlds' := ihlds ⟨hprem.1, by simp⟩ c ⟨hc.1, hcs2⟩
    have hds' := ihds ⟨hprem.1, hner⟩ c ⟨hcs2, hc.2⟩
    simpa using BigStepEvaluateDec.dlocalOk true
      { s1 with clock := s1.clock - c } { s2 with clock := s2.clock - c }
      env lds ds newEnv ({ r.1 with clock := r.1.clock - c }, r.2)
      hlds' hds'
  case dlocalErr =>
    intro s1 s2 env lds ds err hlds ih hprem c hc
    have hner : (.err err : Result (SemEnv Value) Value) ≠
        .err (.abort .timeoutError) := by
      simpa using hprem.2
    have hlds' := ih ⟨hprem.1, hner⟩ c ⟨hc.1, hc.2⟩
    simpa using BigStepEvaluateDec.dlocalErr true
      { s1 with clock := s1.clock - c } { s2 with clock := s2.clock - c }
      env lds ds err hlds'
  case nil =>
    intro env s hprem c hc
    simpa using BigStepEvaluateDecs.nil true env
      { s with clock := s.clock - c }
  case consErr =>
    intro s1 s2 env d ds err hdec ih hprem c hc
    have hner : (.err err : Result (SemEnv Value) Value) ≠
        .err (.abort .timeoutError) := by
      simpa using hprem.2
    simpa using BigStepEvaluateDecs.consErr true
      { s1 with clock := s1.clock - c } { s2 with clock := s2.clock - c }
      env d ds err (ih ⟨hprem.1, hner⟩ c ⟨hc.1, hc.2⟩)
  case consVal =>
    intro s1 s2 s3 env d ds newEnv r hdec hdecs ihdec ihdecs hprem c hc
    have hne : r ≠ .err (.abort .timeoutError) := by
      intro heq
      cases r with
      | val _ => simp at heq
      | err e =>
          have h2 : (.err e : Result (SemEnv Value) Value) ≠
              .err (.abort .timeoutError) := by
            simpa [combineDecResult] using hprem.2
          exact h2 heq
    have hle_tail : s3.clock ≤ s2.clock :=
      bigStepEvaluateDecsClockMono ck (extendDecEnv newEnv env) s2 ds
        (s3, r) hdecs hprem.1
    have hcs2 : c ≤ s2.clock := Nat.le_trans hc.2 hle_tail
    have hdec' := ihdec ⟨hprem.1, by simp⟩ c ⟨hc.1, hcs2⟩
    have hdecs' := ihdecs ⟨hprem.1, hne⟩ c ⟨hcs2, hc.2⟩
    simpa using BigStepEvaluateDecs.consVal true
      { s1 with clock := s1.clock - c } { s2 with clock := s2.clock - c }
      { s3 with clock := s3.clock - c } env d ds newEnv r hdec' hdecs'
  case t => exact h

private theorem bigStepEvaluateDecsMinClock {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env st ds res →
        (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
          ∀ c, (c ≤ st.clock ∧ c ≤ res.1.clock) →
            BigStepEvaluateDecs true env
              { st with clock := st.clock - c } ds
              ({ res.1 with clock := res.1.clock - c }, res.2) := by
  intro ck env st ds res h
  apply BigStepEvaluateDecs.rec
    (motive_1 := fun (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value)
      (_ : BigStepEvaluateDec ck env st d res) => True)
    (motive_2 := fun env st ds res (_ : BigStepEvaluateDecs ck env st ds res) =>
      (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
        ∀ c, (c ≤ st.clock ∧ c ≤ res.1.clock) →
          BigStepEvaluateDecs true env
            { st with clock := st.clock - c } ds
            ({ res.1 with clock := res.1.clock - c }, res.2))
  all_goals
    try
      intros
      trivial
  case nil =>
    intro env s hprem c hc
    simpa using BigStepEvaluateDecs.nil true env
      { s with clock := s.clock - c }
  case consErr =>
    intro s1 s2 env d ds err hdec ihdec hprem c hc
    have hner : (.err err : Result (SemEnv Value) Value) ≠
        .err (.abort .timeoutError) := by
      simpa using hprem.2
    have hdec' := bigStepEvaluateDecMinClock ck env s1 d (s2, .err err)
      hdec ⟨hprem.1, hner⟩ c ⟨hc.1, hc.2⟩
    simpa using BigStepEvaluateDecs.consErr true
      { s1 with clock := s1.clock - c } { s2 with clock := s2.clock - c }
      env d ds err hdec'
  case consVal =>
    intro s1 s2 s3 env d ds newEnv r hdec hdecs ihdec ihdecs hprem c hc
    have hne : r ≠ .err (.abort .timeoutError) := by
      intro heq
      cases r with
      | val _ => simp at heq
      | err e =>
          have h2 : (.err e : Result (SemEnv Value) Value) ≠
              .err (.abort .timeoutError) := by
            simpa [combineDecResult] using hprem.2
          exact h2 heq
    have hle_tail : s3.clock ≤ s2.clock :=
      bigStepEvaluateDecsClockMono ck (extendDecEnv newEnv env) s2 ds
        (s3, r) hdecs hprem.1
    have hcs2 : c ≤ s2.clock := Nat.le_trans hc.2 hle_tail
    have hdec' := bigStepEvaluateDecMinClock ck env s1 d (s2, .val newEnv)
      hdec ⟨hprem.1, by simp⟩ c ⟨hc.1, hcs2⟩
    have hdecs' := ihdecs ⟨hprem.1, hne⟩ c ⟨hcs2, hc.2⟩
    simpa using BigStepEvaluateDecs.consVal true
      { s1 with clock := s1.clock - c } { s2 with clock := s2.clock - c }
      { s3 with clock := s3.clock - c } env d ds newEnv r hdec' hdecs'

/-- HOL `evaluate_decs_min_clock_lemma`
    (`bigClockScript.sml:972-1016`, `[local]`).
    Proof-length note: HOL's proof is 32 lines; this port is about 9.5x that
    with the private `bigStepEvaluateDecMinClock` and
    `bigStepEvaluateDecsMinClock` helpers counted (1 own line and 303 helper
    lines), because the two declaration recursors are discharged explicitly
    and the intermediate counters are derived with clock monotonicity. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "evaluate_decs_min_clock_lemma" 972]
theorem evaluateDecsMinClockLemma {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env st d res →
        (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
          ∀ c, (c ≤ st.clock ∧ c ≤ res.1.clock) →
            BigStepEvaluateDec true env
              { st with clock := st.clock - c } d
              ({ res.1 with clock := res.1.clock - c }, res.2)) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env st ds res →
        (ck = true ∧ res.2 ≠ .err (.abort .timeoutError)) →
          ∀ c, (c ≤ st.clock ∧ c ≤ res.1.clock) →
            BigStepEvaluateDecs true env
              { st with clock := st.clock - c } ds
              ({ res.1 with clock := res.1.clock - c }, res.2) :=
  ⟨bigStepEvaluateDecMinClock, bigStepEvaluateDecsMinClock⟩

/-- HOL `evaluate_decs_min_clock` (`bigClockScript.sml:1018-1033`).
    Proof-length note: HOL's proof is 3 lines; this port is about 3.7x that
    (11 own lines), because each conjunct derives the result-clock bound and
    simplifies the zeroed result clock explicitly; the vacuous ck binders use
    independent implicit type parameters as in the typed capture. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "evaluate_decs_min_clock" 1018]
theorem evaluateDecsMinClock {σ α β : Type} :
    (∀ (_ck : α) (env : SemEnv Value) (st : State σ) (d : Dec)
      (st' : State σ) (res : Result (SemEnv Value) Value),
      BigStepEvaluateDec true env st d (st', res) ∧
        res ≠ .err (.abort .timeoutError) →
        BigStepEvaluateDec true env
          { st with clock := st.clock - st'.clock } d
          ({ st' with clock := 0 }, res)) ∧
    ∀ (_ck : β) (env : SemEnv Value) (st : State σ)
      (ds : List Dec) (st' : State σ) (res : Result (SemEnv Value) Value),
      BigStepEvaluateDecs true env st ds (st', res) ∧
        res ≠ .err (.abort .timeoutError) →
        BigStepEvaluateDecs true env
          { st with clock := st.clock - st'.clock } ds
          ({ st' with clock := 0 }, res) := by
  constructor
  · intro ck env st d st' res h
    have hle := evaluateDecsClockMonoLemma.1 true env st d (st', res) h.1 rfl
    have hrel := evaluateDecsMinClockLemma.1 true env st d (st', res) h.1
      ⟨rfl, h.2⟩ st'.clock ⟨hle, Nat.le_refl _⟩
    simpa using hrel
  · intro ck env st ds st' res h
    have hle := evaluateDecsClockMonoLemma.2 true env st ds (st', res) h.1 rfl
    have hrel := evaluateDecsMinClockLemma.2 true env st ds (st', res) h.1
      ⟨rfl, h.2⟩ st'.clock ⟨hle, Nat.le_refl _⟩
    simpa using hrel

private theorem bigStepEvaluateDecUnclockedToClocked {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec false env st d res →
        ∃ (c c' : Nat), BigStepEvaluateDec true env
          { st with clock := c } d ({ res.1 with clock := c' }, res.2) := by
  intro env st d res h
  apply BigStepEvaluateDec.rec
    (motive_1 := fun env st d res (_ : BigStepEvaluateDec false env st d res) =>
      ∃ (c c' : Nat), BigStepEvaluateDec true env
        { st with clock := c } d ({ res.1 with clock := c' }, res.2))
    (motive_2 := fun env st ds res (_ : BigStepEvaluateDecs false env st ds res) =>
      ∃ (c c' : Nat), BigStepEvaluateDecs true env
        { st with clock := c } ds ({ res.1 with clock := c' }, res.2))
  case dletMatch =>
    intro env p e v env' s1 s2 locs heval hdistinct hevery hmatch
    obtain ⟨c, hT, _hne, _hclk⟩ :=
      (bigClockedUnclockedEquiv s1 env e s2 (.val v)).mp heval
    exact ⟨c, 0, by
      simpa using BigStepEvaluateDec.dletMatch true env p e v env'
        { s1 with clock := c } { s2 with clock := 0 } locs hT hdistinct
        hevery hmatch⟩
  case dletNoMatch =>
    intro env p e v s1 s2 locs heval hdistinct hevery hmatch
    obtain ⟨c, hT, _hne, _hclk⟩ :=
      (bigClockedUnclockedEquiv s1 env e s2 (.val v)).mp heval
    exact ⟨c, 0, by
      simpa using BigStepEvaluateDec.dletNoMatch true env p e v
        { s1 with clock := c } { s2 with clock := 0 } locs hT hdistinct
        hevery hmatch⟩
  case dletTypeError =>
    intro env p e v s1 s2 locs heval hdistinct hevery hmatch
    obtain ⟨c, hT, _hne, _hclk⟩ :=
      (bigClockedUnclockedEquiv s1 env e s2 (.val v)).mp heval
    exact ⟨c, 0, by
      simpa using BigStepEvaluateDec.dletTypeError true env p e v
        { s1 with clock := c } { s2 with clock := 0 } locs hT hdistinct
        hevery hmatch⟩
  case dletBadBindings =>
    intro env p e s locs hbad
    exact ⟨0, 0, by
      simpa using BigStepEvaluateDec.dletBadBindings true env p e
        { s with clock := 0 } locs hbad⟩
  case dletErr =>
    intro env p e err s s' locs heval hdistinct hevery
    obtain ⟨c, hT, _hne, _hclk⟩ :=
      (bigClockedUnclockedEquiv s env e s' (.err err)).mp heval
    exact ⟨c, 0, by
      simpa using BigStepEvaluateDec.dletErr true env p e err
        { s with clock := c } { s' with clock := 0 } locs hT hdistinct
        hevery⟩
  case dletrecOk =>
    intro env funs s locs hdistinct hevery
    exact ⟨0, 0, by
      simpa using BigStepEvaluateDec.dletrecOk true env funs
        { s with clock := 0 } locs hdistinct hevery⟩
  case dletrecBad =>
    intro env funs s locs hbad
    exact ⟨0, 0, by
      simpa using BigStepEvaluateDec.dletrecBad true env funs
        { s with clock := 0 } locs hbad⟩
  case dtypeOk =>
    intro env tds s locs hcheck
    exact ⟨0, 0, by
      simpa using BigStepEvaluateDec.dtypeOk true env tds
        { s with clock := 0 } locs hcheck⟩
  case dtypeBad =>
    intro env tds s locs hcheck
    exact ⟨0, 0, by
      simpa using BigStepEvaluateDec.dtypeBad true env tds
        { s with clock := 0 } locs hcheck⟩
  case denvSome =>
    intro env st x es' n hdecl
    exact ⟨0, 0, by
      simpa using BigStepEvaluateDec.denvSome true env
        { st with clock := 0 } x es' n hdecl⟩
  case denvNone =>
    intro env st n hdecl
    exact ⟨0, 0, by
      simpa using BigStepEvaluateDec.denvNone true env
        { st with clock := 0 } n hdecl⟩
  case dtabbrev =>
    intro env tvs tn t s locs
    exact ⟨0, 0, by
      simpa using BigStepEvaluateDec.dtabbrev true env tvs tn t
        { s with clock := 0 } locs⟩
  case dexn =>
    intro env cn ts s locs
    exact ⟨0, 0, by
      simpa using BigStepEvaluateDec.dexn true env cn ts
        { s with clock := 0 } locs⟩
  case dmodVal =>
    intro s1 s2 env ds mn newEnv hdecs ih
    obtain ⟨c, c', hT⟩ := ih
    refine ⟨c, c', ?_⟩
    have hT' : BigStepEvaluateDecs true env { s1 with clock := c } ds
        ({ s2 with clock := c' }, .val newEnv) := by simpa using hT
    simpa using BigStepEvaluateDec.dmodVal true { s1 with clock := c }
      { s2 with clock := c' } env ds mn newEnv hT'
  case dmodErr =>
    intro s1 s2 env ds mn err hdecs ih
    obtain ⟨c, c', hT⟩ := ih
    refine ⟨c, c', ?_⟩
    have hT' : BigStepEvaluateDecs true env { s1 with clock := c } ds
        ({ s2 with clock := c' }, .err err) := by simpa using hT
    simpa using BigStepEvaluateDec.dmodErr true { s1 with clock := c }
      { s2 with clock := c' } env ds mn err hT'
  case dlocalOk =>
    intro s1 s2 env lds ds newEnv r hlds hds ihlds ihds
    obtain ⟨c1, c1', hldsT⟩ := ihlds
    obtain ⟨c2, c2', hdsT⟩ := ihds
    have hldsT' : BigStepEvaluateDecs true env { s1 with clock := c1 } lds
        ({ s2 with clock := c1' }, .val newEnv) := by simpa using hldsT
    have hdsT' : BigStepEvaluateDecs true (extendDecEnv newEnv env)
        { s2 with clock := c2 } ds ({ r.1 with clock := c2' }, r.2) := by
      simpa using hdsT
    have hle : c1' ≤ c1 := by
      have hmono := bigStepEvaluateDecsClockMono true env
        { s1 with clock := c1 } lds ({ s2 with clock := c1' }, .val newEnv)
        hldsT' rfl
      simpa using hmono
    have hmin := evaluateDecsMinClockLemma.2 true env
      { s1 with clock := c1 } lds ({ s2 with clock := c1' }, .val newEnv)
      hldsT' ⟨rfl, by simp⟩ c1' ⟨hle, Nat.le_refl _⟩
    have hmin' : BigStepEvaluateDecs true env
        { s1 with clock := c1 - c1' } lds ({ s2 with clock := 0 }, .val newEnv) := by
      simpa [withClockWithClock] using hmin
    have hadd := evaluateDecsAddToClockLemma.2 true env
      { s1 with clock := c1 - c1' } lds ({ s2 with clock := 0 }, .val newEnv)
      hmin' ⟨rfl, by simp⟩ c2
    have hadd' : BigStepEvaluateDecs true env
        { s1 with clock := (c1 - c1') + c2 } lds
        ({ s2 with clock := c2 }, .val newEnv) := by
      simpa using hadd
    exact ⟨(c1 - c1') + c2, c2', by
      simpa using BigStepEvaluateDec.dlocalOk true
        { s1 with clock := (c1 - c1') + c2 } { s2 with clock := c2 }
        env lds ds newEnv ({ r.1 with clock := c2' }, r.2) hadd' hdsT'⟩
  case dlocalErr =>
    intro s1 s2 env lds ds err hlds ih
    obtain ⟨c, c', hT⟩ := ih
    refine ⟨c, c', ?_⟩
    have hT' : BigStepEvaluateDecs true env { s1 with clock := c } lds
        ({ s2 with clock := c' }, .err err) := by simpa using hT
    simpa using BigStepEvaluateDec.dlocalErr true { s1 with clock := c }
      { s2 with clock := c' } env lds ds err hT'
  case nil =>
    intro env s
    exact ⟨0, 0, by
      simpa using BigStepEvaluateDecs.nil true env { s with clock := 0 }⟩
  case consErr =>
    intro s1 s2 env d ds err hdec ih
    obtain ⟨c, c', hT⟩ := ih
    refine ⟨c, c', ?_⟩
    have hT' : BigStepEvaluateDec true env { s1 with clock := c } d
        ({ s2 with clock := c' }, .err err) := by simpa using hT
    simpa using BigStepEvaluateDecs.consErr true { s1 with clock := c }
      { s2 with clock := c' } env d ds err hT'
  case consVal =>
    intro s1 s2 s3 env d ds newEnv r hdec hdecs ihdec ihdecs
    obtain ⟨c1, c1', hdecT⟩ := ihdec
    obtain ⟨c2, c2', hdecsT⟩ := ihdecs
    have hdecT' : BigStepEvaluateDec true env { s1 with clock := c1 } d
        ({ s2 with clock := c1' }, .val newEnv) := by simpa using hdecT
    have hdecsT' : BigStepEvaluateDecs true (extendDecEnv newEnv env)
        { s2 with clock := c2 } ds ({ s3 with clock := c2' }, r) := by
      simpa using hdecsT
    have hle : c1' ≤ c1 := by
      have hmono := bigStepEvaluateDecClockMono true env
        { s1 with clock := c1 } d ({ s2 with clock := c1' }, .val newEnv)
        hdecT' rfl
      simpa using hmono
    have hmin := evaluateDecsMinClockLemma.1 true env
      { s1 with clock := c1 } d ({ s2 with clock := c1' }, .val newEnv)
      hdecT' ⟨rfl, by simp⟩ c1' ⟨hle, Nat.le_refl _⟩
    have hmin' : BigStepEvaluateDec true env
        { s1 with clock := c1 - c1' } d
        ({ s2 with clock := 0 }, .val newEnv) := by
      simpa [withClockWithClock] using hmin
    have hadd := evaluateDecsAddToClockLemma.1 true env
      { s1 with clock := c1 - c1' } d ({ s2 with clock := 0 }, .val newEnv)
      hmin' ⟨rfl, by simp⟩ c2
    have hadd' : BigStepEvaluateDec true env
        { s1 with clock := (c1 - c1') + c2 } d
        ({ s2 with clock := c2 }, .val newEnv) := by
      simpa using hadd
    exact ⟨(c1 - c1') + c2, c2', by
      simpa using BigStepEvaluateDecs.consVal true
        { s1 with clock := (c1 - c1') + c2 } { s2 with clock := c2 }
        { s3 with clock := c2' } env d ds newEnv r hadd' hdecsT'⟩
  case t => exact h

private theorem bigStepEvaluateDecsUnclockedToClocked {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs false env st ds res →
        ∃ (c c' : Nat), BigStepEvaluateDecs true env
          { st with clock := c } ds ({ res.1 with clock := c' }, res.2) := by
  intro env st ds res h
  apply BigStepEvaluateDecs.rec
    (motive_1 := fun (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value)
      (_ : BigStepEvaluateDec false env st d res) => True)
    (motive_2 := fun env st ds res (_ : BigStepEvaluateDecs false env st ds res) =>
      ∃ (c c' : Nat), BigStepEvaluateDecs true env
        { st with clock := c } ds ({ res.1 with clock := c' }, res.2))
  all_goals
    try
      intros
      trivial
  case nil =>
    intro env s
    exact ⟨0, 0, by
      simpa using BigStepEvaluateDecs.nil true env { s with clock := 0 }⟩
  case consErr =>
    intro s1 s2 env d ds err hdec ihdec
    obtain ⟨c, c', hT⟩ :=
      bigStepEvaluateDecUnclockedToClocked env s1 d (s2, .err err) hdec
    exact ⟨c, c', by
      simpa using BigStepEvaluateDecs.consErr true { s1 with clock := c }
        { s2 with clock := c' } env d ds err hT⟩
  case consVal =>
    intro s1 s2 s3 env d ds newEnv r hdec hdecs ihdec ihdecs
    obtain ⟨c1, c1', hdecT⟩ :=
      bigStepEvaluateDecUnclockedToClocked env s1 d (s2, .val newEnv) hdec
    obtain ⟨c2, c2', hdecsT⟩ := ihdecs
    have hdecT' : BigStepEvaluateDec true env { s1 with clock := c1 } d
        ({ s2 with clock := c1' }, .val newEnv) := by simpa using hdecT
    have hdecsT' : BigStepEvaluateDecs true (extendDecEnv newEnv env)
        { s2 with clock := c2 } ds ({ s3 with clock := c2' }, r) := by
      simpa using hdecsT
    have hle : c1' ≤ c1 := by
      have hmono := bigStepEvaluateDecClockMono true env
        { s1 with clock := c1 } d ({ s2 with clock := c1' }, .val newEnv)
        hdecT' rfl
      simpa using hmono
    have hmin := evaluateDecsMinClockLemma.1 true env
      { s1 with clock := c1 } d ({ s2 with clock := c1' }, .val newEnv)
      hdecT' ⟨rfl, by simp⟩ c1' ⟨hle, Nat.le_refl _⟩
    have hmin' : BigStepEvaluateDec true env
        { s1 with clock := c1 - c1' } d
        ({ s2 with clock := 0 }, .val newEnv) := by
      simpa [withClockWithClock] using hmin
    have hadd := evaluateDecsAddToClockLemma.1 true env
      { s1 with clock := c1 - c1' } d ({ s2 with clock := 0 }, .val newEnv)
      hmin' ⟨rfl, by simp⟩ c2
    have hadd' : BigStepEvaluateDec true env
        { s1 with clock := (c1 - c1') + c2 } d
        ({ s2 with clock := c2 }, .val newEnv) := by
      simpa using hadd
    exact ⟨(c1 - c1') + c2, c2', by
      simpa using BigStepEvaluateDecs.consVal true
        { s1 with clock := (c1 - c1') + c2 } { s2 with clock := c2 }
        { s3 with clock := c2' } env d ds newEnv r hadd' hdecsT'⟩

/-- HOL `evaluate_decs_unclocked_to_clocked_lemma`
    (`bigClockScript.sml:1035-1089`, `[local]`).
    Proof-length note: HOL's proof is 44 lines; this port is about 7.8x that
    with the private `bigStepEvaluateDecUnclockedToClocked` and
    `bigStepEvaluateDecsUnclockedToClocked` helpers counted (9 own lines and
    335 helper lines), because the two declaration recursors are explicit and
    the two-step recursive binary cases align clocks through min-clock and
    add-to-clock. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "evaluate_decs_unclocked_to_clocked_lemma" 1035]
theorem evaluateDecsUnclockedToClockedLemma {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env st d res → ¬ (ck = true) →
        ∃ (c c' : Nat), BigStepEvaluateDec true env
          { st with clock := c } d ({ res.1 with clock := c' }, res.2)) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env st ds res → ¬ (ck = true) →
        ∃ (c c' : Nat), BigStepEvaluateDecs true env
          { st with clock := c } ds ({ res.1 with clock := c' }, res.2) := by
  constructor
  · intro ck env st d res h hprem
    cases ck with
    | true => simp at hprem
    | false => exact bigStepEvaluateDecUnclockedToClocked env st d res h
  · intro ck env st ds res h hprem
    cases ck with
    | true => simp at hprem
    | false => exact bigStepEvaluateDecsUnclockedToClocked env st ds res h

/-- HOL `evaluate_decs_unclocked_to_clocked`
    (`bigClockScript.sml:1091-1094`). The HOL theorem is derived from the
    lemma by `CONJUNCTS`, `Q.SPEC F` and `SIMP_RULE` without a separate proof,
    so no proof-length ratio applies. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "evaluate_decs_unclocked_to_clocked" 1091]
theorem evaluateDecsUnclockedToClocked {σ : Type} :
    (∀ (env : SemEnv Value) (st : State σ) (d : Dec)
      (p_1 : State σ) (p_2 : Result (SemEnv Value) Value),
      BigStepEvaluateDec false env st d (p_1, p_2) →
        ∃ (c c' : Nat), BigStepEvaluateDec true env
          { st with clock := c } d ({ p_1 with clock := c' }, p_2)) ∧
    ∀ (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (p_1 : State σ) (p_2 : Result (SemEnv Value) Value),
      BigStepEvaluateDecs false env st ds (p_1, p_2) →
        ∃ (c c' : Nat), BigStepEvaluateDecs true env
          { st with clock := c } ds ({ p_1 with clock := c' }, p_2) := by
  constructor
  · intro env st d p_1 p_2 h
    exact evaluateDecsUnclockedToClockedLemma.1 false env st d (p_1, p_2)
      h (by simp)
  · intro env st ds p_1 p_2 h
    exact evaluateDecsUnclockedToClockedLemma.2 false env st ds (p_1, p_2)
      h (by simp)

/-- HOL `wf_dec_lem` (`bigClockScript.sml:1096-1100`, `[local]`).
    Proof-length note: HOL's proof is 1 line; this port is about 13x that (13
    own lines), because it constructs the Nat and declaration measures
    separately and transfers the lexicographic relation. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml" "wf_dec_lem" 1096]
theorem wfDecLem :
    WellFounded (holLex (fun (a b : Nat) => a < b)
      (fun (a b : Dec) => decSizeHOL a < decSizeHOL b)) := by
  have hnat : WellFounded (fun (a b : Nat) => a < b) := Nat.lt_wfRel.wf
  have hdec : WellFounded (fun (a b : Dec) => decSizeHOL a < decSizeHOL b) :=
    InvImage.wf decSizeHOL hnat
  let hnatRel : WellFoundedRelation Nat := ⟨fun (a b : Nat) => a < b, hnat⟩
  let hdecRel : WellFoundedRelation Dec :=
    ⟨fun (a b : Dec) => decSizeHOL a < decSizeHOL b, hdec⟩
  have hlex : WellFounded (Prod.Lex (fun (a b : Nat) => a < b)
      (fun (a b : Dec) => decSizeHOL a < decSizeHOL b)) :=
    (Prod.lex hnatRel hdecRel).wf
  refine Subrelation.wf (r := Prod.Lex (fun (a b : Nat) => a < b)
      (fun (a b : Dec) => decSizeHOL a < decSizeHOL b)) ?_ hlex
  intro p q hpq
  exact Prod.lex_def.mpr (by simpa [holLex] using hpq)

/-- HOL `dec_ind` (`bigClockScript.sml:1102`, `[local]`): the derived
    well-founded induction principle over `(clock, dec_size dec)`; no separate
    HOL proof, so no proof-length ratio applies. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml" "dec_ind" 1102]
theorem decInd :
    ∀ (P : Nat × Dec → Prop),
      (∀ (x : Nat × Dec),
        (∀ (y : Nat × Dec), holLex (fun (a b : Nat) => a < b)
          (fun (a b : Dec) => decSizeHOL a < decSizeHOL b) y x → P y) → P x) →
      ∀ (x : Nat × Dec), P x := by
  intro P h x
  exact WellFounded.induction wfDecLem x h

/-- HOL `evaluate_decs_total_lemma`
    (`bigClockScript.sml:1104-1120`).
    Proof-length note: HOL's proof is 8 lines; this port is about 6.6x that
    (53 own lines), because the tail premises split on the clock equality and
    the declaration-size bounds are derived explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "evaluate_decs_total_lemma" 1104]
theorem evaluateDecsTotalLemma {σ : Type} :
    ∀ (ds : List Dec) (env : SemEnv Value) (s : State σ) (clk : Nat),
      (∀ (clk' : Nat) (d : Dec) (env : SemEnv Value) (s : State σ),
        clk' < clk → ∃ (s' : State σ) (r : Result (SemEnv Value) Value),
          BigStepEvaluateDec true env { s with clock := clk' } d (s', r)) ∧
      (∀ (d : Dec) (env : SemEnv Value) (s : State σ),
        decSizeHOL d < dec1SizeHOL ds →
          ∃ (s' : State σ) (r : Result (SemEnv Value) Value),
            BigStepEvaluateDec true env { s with clock := clk } d (s', r)) →
      ∃ (s' : State σ) (r : Result (SemEnv Value) Value),
        BigStepEvaluateDecs true env { s with clock := clk } ds (s', r) := by
  intro ds
  induction ds with
  | nil =>
      intro env s clk hprem
      exact ⟨{ s with clock := clk }, .val { v := nsEmpty, c := nsEmpty },
        BigStepEvaluateDecs.nil true env { s with clock := clk }⟩
  | cons d ds ih =>
      intro env s clk hprem
      obtain ⟨hP1, hP2⟩ := hprem
      have hdlt : decSizeHOL d < dec1SizeHOL (d :: ds) := by
        simp only [dec1SizeHOL]
        omega
      obtain ⟨s1, r1, hdec⟩ := hP2 d env s hdlt
      cases r1 with
      | err err =>
          exact ⟨s1, .err err,
            BigStepEvaluateDecs.consErr true { s with clock := clk } s1 env d ds
              err hdec⟩
      | val newEnv =>
          have hclock_le : s1.clock ≤ clk := by
            have hmono := evaluateDecsClockMono.1 env { s with clock := clk }
              d s1 (.val newEnv) hdec
            simpa using hmono
          have htailP1 : ∀ (clk' : Nat) (d' : Dec) (env' : SemEnv Value)
              (st' : State σ), clk' < s1.clock →
              ∃ (s' : State σ) (r : Result (SemEnv Value) Value),
                BigStepEvaluateDec true env' { st' with clock := clk' } d'
                  (s', r) := by
            intro clk' d' env' st' hlt
            exact hP1 clk' d' env' st' (by omega)
          have htailP2 : ∀ (d' : Dec) (env' : SemEnv Value)
              (st' : State σ), decSizeHOL d' < dec1SizeHOL ds →
              ∃ (s' : State σ) (r : Result (SemEnv Value) Value),
                BigStepEvaluateDec true env' { st' with clock := s1.clock } d'
                  (s', r) := by
            intro d' env' st' hlt
            by_cases hclockEq : s1.clock = clk
            · have hlt' : decSizeHOL d' < dec1SizeHOL (d :: ds) := by
                simp only [dec1SizeHOL]
                omega
              rw [hclockEq]
              exact hP2 d' env' st' hlt'
            · have hltclk : s1.clock < clk := by omega
              exact hP1 s1.clock d' env' st' hltclk
          obtain ⟨s2, r2, htail⟩ :=
            ih (extendDecEnv newEnv env) s1 s1.clock ⟨htailP1, htailP2⟩
          have htail' : BigStepEvaluateDecs true (extendDecEnv newEnv env)
              s1 ds (s2, r2) := by
            rw [withSameClock s1] at htail
            exact htail
          exact ⟨s2, combineDecResult newEnv r2,
            BigStepEvaluateDecs.consVal true { s with clock := clk } s1 s2 env
              d ds newEnv r2 hdec htail'⟩

/-- HOL `big_clocked_dec_total` (`bigClockScript.sml:1122-1162`).
    Proof-length note: HOL's proof is 37 lines; this port is about 4.6x that
    (172 own lines), because the well-founded declaration induction case split
    is written explicitly, including the two levels of
    `evaluate_decs_total_lemma` for `dmod` and `dlocal`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "big_clocked_dec_total" 1122]
theorem bigClockedDecTotal {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (d : Dec),
      ∃ r : State σ × Result (SemEnv Value) Value,
        BigStepEvaluateDec true env st d r := by
  have aux : ∀ (cd : Nat × Dec) (env : SemEnv Value) (st : State σ),
      ∃ (st' : State σ) (r : Result (SemEnv Value) Value),
        BigStepEvaluateDec true env { st with clock := cd.1 } cd.2 (st', r) := by
    intro cd
    refine decInd (fun cd' => ∀ (env : SemEnv Value) (st : State σ),
      ∃ (st' : State σ) (r : Result (SemEnv Value) Value),
        BigStepEvaluateDec true env { st with clock := cd'.1 } cd'.2
          (st', r)) ?_ cd
    intro x ih env st
    rcases x with ⟨clk, d⟩
    cases d with
    | dlet locs p e =>
        obtain ⟨s1, r1, heval⟩ := bigClockedTotal { st with clock := clk } env e
        by_cases hgood : (patBindings p).Nodup ∧
            everyExp (oneConCheck env.c) e = true
        · obtain ⟨hdistinct, hevery⟩ := hgood
          cases r1 with
          | err err =>
              exact ⟨s1, .err err,
                BigStepEvaluateDec.dletErr true env p e err
                  { st with clock := clk } s1 locs heval hdistinct hevery⟩
          | val v =>
              cases hmatch : pmatch env.c s1.refs p v [] with
              | «match» env' =>
                  exact ⟨s1, .val { v := alistToNs env', c := nsEmpty },
                    BigStepEvaluateDec.dletMatch true env p e v env'
                      { st with clock := clk } s1 locs heval hdistinct hevery
                      hmatch⟩
              | noMatch =>
                  exact ⟨s1, .err (.raise bindExnV),
                    BigStepEvaluateDec.dletNoMatch true env p e v
                      { st with clock := clk } s1 locs heval hdistinct hevery
                      hmatch⟩
              | typeError =>
                  exact ⟨s1, .err (.abort .typeError),
                    BigStepEvaluateDec.dletTypeError true env p e v
                      { st with clock := clk } s1 locs heval hdistinct hevery
                      hmatch⟩
        · exact ⟨{ st with clock := clk }, .err (.abort .typeError),
            BigStepEvaluateDec.dletBadBindings true env p e
              { st with clock := clk } locs hgood⟩
    | dletrec locs funs =>
        by_cases hgood : (funs.map Prod.fst).Nodup ∧
            funs.all (fun (_, _, e) => everyExp (oneConCheck env.c) e) = true
        · obtain ⟨hdistinct, hevery⟩ := hgood
          exact ⟨{ st with clock := clk },
            .val { v := buildRecEnv funs env nsEmpty, c := nsEmpty },
            BigStepEvaluateDec.dletrecOk true env funs { st with clock := clk }
              locs hdistinct hevery⟩
        · exact ⟨{ st with clock := clk }, .err (.abort .typeError),
            BigStepEvaluateDec.dletrecBad true env funs
              { st with clock := clk } locs hgood⟩
    | dtype locs tds =>
        by_cases hcheck : tds.all checkDupCtors = true
        · exact ⟨_, _, BigStepEvaluateDec.dtypeOk true env tds
              { st with clock := clk } locs hcheck⟩
        · exact ⟨{ st with clock := clk }, .err (.abort .typeError),
            BigStepEvaluateDec.dtypeBad true env tds { st with clock := clk }
              locs hcheck⟩
    | dtabbrev locs tvs tn t =>
        exact ⟨{ st with clock := clk },
          .val { v := nsEmpty, c := nsEmpty },
          BigStepEvaluateDec.dtabbrev true env tvs tn t { st with clock := clk }
            locs⟩
    | dexn locs cn ts =>
        exact ⟨_, _,
          BigStepEvaluateDec.dexn true env cn ts { st with clock := clk } locs⟩
    | dmod mn ds =>
        have hP1 : ∀ (clk' : Nat) (d' : Dec) (env' : SemEnv Value)
            (st' : State σ), clk' < clk →
            ∃ (s' : State σ) (r : Result (SemEnv Value) Value),
              BigStepEvaluateDec true env' { st' with clock := clk' } d'
                (s', r) := by
          intro clk' d' env' st' hlt
          exact ih (clk', d') (Or.inl hlt) env' st'
        have hP2 : ∀ (d' : Dec) (env' : SemEnv Value) (st' : State σ),
            decSizeHOL d' < dec1SizeHOL ds →
            ∃ (s' : State σ) (r : Result (SemEnv Value) Value),
              BigStepEvaluateDec true env' { st' with clock := clk } d'
                (s', r) := by
          intro d' env' st' hsize
          have hsz : decSizeHOL d' < decSizeHOL (.dmod mn ds) := by
            simp only [decSizeHOL]
            omega
          exact ih (clk, d') (Or.inr ⟨rfl, hsz⟩) env' st'
        obtain ⟨s2, r2, hdecs⟩ :=
          evaluateDecsTotalLemma ds env st clk ⟨hP1, hP2⟩
        cases r2 with
        | val newEnv =>
            exact ⟨s2, .val { v := nsLift mn newEnv.v, c := nsLift mn newEnv.c },
              BigStepEvaluateDec.dmodVal true { st with clock := clk } s2 env
                ds mn newEnv hdecs⟩
        | err err =>
            exact ⟨s2, .err err,
              BigStepEvaluateDec.dmodErr true { st with clock := clk } s2 env
                ds mn err hdecs⟩
    | dlocal lds ds =>
        have hP1 : ∀ (clk' : Nat) (d' : Dec) (env' : SemEnv Value)
            (st' : State σ), clk' < clk →
            ∃ (s' : State σ) (r : Result (SemEnv Value) Value),
              BigStepEvaluateDec true env' { st' with clock := clk' } d'
                (s', r) := by
          intro clk' d' env' st' hlt
          exact ih (clk', d') (Or.inl hlt) env' st'
        have hP2 : ∀ (d' : Dec) (env' : SemEnv Value) (st' : State σ),
            decSizeHOL d' < dec1SizeHOL lds →
            ∃ (s' : State σ) (r : Result (SemEnv Value) Value),
              BigStepEvaluateDec true env' { st' with clock := clk } d'
                (s', r) := by
          intro d' env' st' hsize
          have hsz : decSizeHOL d' < decSizeHOL (.dlocal lds ds) := by
            simp only [decSizeHOL]
            omega
          exact ih (clk, d') (Or.inr ⟨rfl, hsz⟩) env' st'
        obtain ⟨s2, r2, hlds⟩ :=
          evaluateDecsTotalLemma lds env st clk ⟨hP1, hP2⟩
        cases r2 with
        | err err =>
            exact ⟨s2, .err err,
              BigStepEvaluateDec.dlocalErr true { st with clock := clk } s2 env
                lds ds err hlds⟩
        | val newEnv =>
            have hle : s2.clock ≤ clk := by
              have hmono := evaluateDecsClockMono.2 env
                { st with clock := clk } lds s2 (.val newEnv) hlds
              simpa using hmono
            have htailP1 : ∀ (clk' : Nat) (d' : Dec) (env' : SemEnv Value)
                (st' : State σ), clk' < s2.clock →
                ∃ (s' : State σ) (r : Result (SemEnv Value) Value),
                  BigStepEvaluateDec true env' { st' with clock := clk' } d'
                    (s', r) := by
              intro clk' d' env' st' hlt
              exact ih (clk', d') (Or.inl (by omega)) env' st'
            have htailP2 : ∀ (d' : Dec) (env' : SemEnv Value)
                (st' : State σ), decSizeHOL d' < dec1SizeHOL ds →
                ∃ (s' : State σ) (r : Result (SemEnv Value) Value),
                  BigStepEvaluateDec true env' { st' with clock := s2.clock } d'
                    (s', r) := by
              intro d' env' st' hsize
              by_cases hclockEq : s2.clock = clk
              · have hsz : decSizeHOL d' < decSizeHOL (.dlocal lds ds) := by
                  simp only [decSizeHOL]
                  omega
                rw [hclockEq]
                exact ih (clk, d') (Or.inr ⟨rfl, hsz⟩) env' st'
              · have hlt : s2.clock < clk := by omega
                exact ih (s2.clock, d') (Or.inl hlt) env' st'
            obtain ⟨s3, r3, hds⟩ := evaluateDecsTotalLemma ds
              (extendDecEnv newEnv env) s2 s2.clock ⟨htailP1, htailP2⟩
            have hds' : BigStepEvaluateDecs true (extendDecEnv newEnv env)
                s2 ds (s3, r3) := by
              rw [withSameClock s2] at hds
              exact hds
            exact ⟨s3, r3,
              BigStepEvaluateDec.dlocalOk true { st with clock := clk } s2 env
                lds ds newEnv (s3, r3) hlds hds'⟩
    | denv n =>
        cases hdecl : declareEnv st.evalState env with
        | none =>
            exact ⟨{ st with clock := clk }, .err (.abort .typeError),
              BigStepEvaluateDec.denvNone true env { st with clock := clk } n
                (by simpa using hdecl)⟩
        | some p =>
            rcases p with ⟨x, es'⟩
            exact ⟨{ { st with clock := clk } with evalState := es' },
              .val { v := nsSing n x, c := nsEmpty },
              BigStepEvaluateDec.denvSome true env { st with clock := clk }
                x es' n (by simpa using hdecl)⟩
  intro env st d
  obtain ⟨st', r, h⟩ := aux (st.clock, d) env st
  rw [withSameClock st] at h
  exact ⟨(st', r), h⟩

/-- HOL `big_clocked_decs_total`
    (`bigClockScript.sml:1164-1171`).
    Proof-length note: HOL's proof is 4 lines; this port is about 5x that (20
    own lines), because the list induction explicitly destructs each
    declaration result and constructs the two declaration-list constructors. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "big_clocked_decs_total" 1164]
theorem bigClockedDecsTotal {σ : Type} :
    ∀ (ds : List Dec) (env : SemEnv Value) (st : State σ),
      ∃ r : State σ × Result (SemEnv Value) Value,
        BigStepEvaluateDecs true env st ds r := by
  intro ds
  induction ds with
  | nil =>
      intro env st
      exact ⟨(st, .val { v := nsEmpty, c := nsEmpty }),
        BigStepEvaluateDecs.nil true env st⟩
  | cons d ds ih =>
      intro env st
      obtain ⟨r1, hdec⟩ := bigClockedDecTotal env st d
      rcases r1 with ⟨s1, r1res⟩
      cases r1res with
      | err err =>
          exact ⟨(s1, .err err),
            BigStepEvaluateDecs.consErr true st s1 env d ds err hdec⟩
      | val newEnv =>
          obtain ⟨r2, htail⟩ := ih (extendDecEnv newEnv env) s1
          rcases r2 with ⟨s2, r2res⟩
          exact ⟨(s2, combineDecResult newEnv r2res),
            BigStepEvaluateDecs.consVal true st s1 s2 env d ds newEnv r2res
              hdec htail⟩

private theorem combineDecResult_ne_timeout {α : Type} (env : SemEnv Value)
    (r : Result (SemEnv Value) α)
    (h : r ≠ .err (.abort .timeoutError)) :
    combineDecResult env r ≠ .err (.abort .timeoutError) := by
  cases r with
  | val _ => simp [combineDecResult]
  | err e =>
      simp only [combineDecResult]
      exact h

private theorem bigStepEvaluateDecFalseNoTimeout {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec false env st d res →
        res.2 ≠ .err (.abort .timeoutError) := by
  intro env st d res h
  apply BigStepEvaluateDec.rec
    (motive_1 := fun env st d res (_ : BigStepEvaluateDec false env st d res) =>
      res.2 ≠ .err (.abort .timeoutError))
    (motive_2 := fun env st ds res (_ : BigStepEvaluateDecs false env st ds res) =>
      res.2 ≠ .err (.abort .timeoutError))
  case dletMatch =>
    intro env p e v env' s1 s2 locs heval hdistinct hevery hmatch
    simp
  case dletNoMatch =>
    intro env p e v s1 s2 locs heval hdistinct hevery hmatch
    simp
  case dletTypeError =>
    intro env p e v s1 s2 locs heval hdistinct hevery hmatch
    simp
  case dletBadBindings =>
    intro env p e s locs hbad
    simp
  case dletErr =>
    intro env p e err s s' locs heval hdistinct hevery
    simpa using (bigUnclockedUnchanged.1 false env s e (s', .err err)
      heval rfl).1
  case dletrecOk =>
    intro env funs s locs hdistinct hevery
    simp
  case dletrecBad =>
    intro env funs s locs hbad
    simp
  case dtypeOk =>
    intro env tds s locs hcheck
    simp
  case dtypeBad =>
    intro env tds s locs hcheck
    simp
  case denvSome =>
    intro env st x es' n hdecl
    simp
  case denvNone =>
    intro env st n hdecl
    simp
  case dtabbrev =>
    intro env tvs tn t s locs
    simp
  case dexn =>
    intro env cn ts s locs
    simp
  case dmodVal =>
    intro s1 s2 env ds mn newEnv hdecs ih
    simp
  case dmodErr =>
    intro s1 s2 env ds mn err hdecs ih
    simpa using ih
  case dlocalOk =>
    intro s1 s2 env lds ds newEnv r hlds hds ihlds ihds
    exact ihds
  case dlocalErr =>
    intro s1 s2 env lds ds err hlds ih
    simpa using ih
  case nil =>
    intro env s
    simp
  case consErr =>
    intro s1 s2 env d ds err hdec ih
    simpa using ih
  case consVal =>
    intro s1 s2 s3 env d ds newEnv r hdec hdecs _ihdec ihdecs
    exact combineDecResult_ne_timeout newEnv r ihdecs
  case t => exact h

private theorem bigStepEvaluateDecsFalseNoTimeout {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (res : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs false env st ds res →
        res.2 ≠ .err (.abort .timeoutError) := by
  intro env st ds res h
  apply BigStepEvaluateDecs.rec
    (motive_1 := fun (env : SemEnv Value) (st : State σ) (d : Dec)
      (res : State σ × Result (SemEnv Value) Value)
      (_ : BigStepEvaluateDec false env st d res) => True)
    (motive_2 := fun env st ds res (_ : BigStepEvaluateDecs false env st ds res) =>
      res.2 ≠ .err (.abort .timeoutError))
  all_goals
    try
      intros
      trivial
  case nil =>
    intro env s
    simp
  case consErr =>
    intro s1 s2 env d ds err hdec _ihdec
    have h := bigStepEvaluateDecFalseNoTimeout env s1 d (s2, .err err) hdec
    simpa using h
  case consVal =>
    intro s1 s2 s3 env d ds newEnv r hdec hdecs _ihdec ihdecs
    exact combineDecResult_ne_timeout newEnv r ihdecs

/-- HOL `big_dec_unclocked_no_timeout`
    (`bigClockScript.sml:1173-1182`).
    Proof-length note: HOL's proof is 3 lines; this port is about 34.3x that
    with the private `bigStepEvaluateDecFalseNoTimeout`,
    `bigStepEvaluateDecsFalseNoTimeout` and `combineDecResult_ne_timeout`
    helpers counted (9 own lines and 94 helper lines), because the two
    declaration recursors are discharged separately and the combined-result
    argument is split by cases. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigClockScript.sml"
  "big_dec_unclocked_no_timeout" 1173]
theorem bigDecUnclockedNoTimeout {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (d : Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env s d r →
        ¬ (ck = true) → r.2 ≠ .err (.abort .timeoutError)) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (ds : List Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env s ds r →
        ¬ (ck = true) → r.2 ≠ .err (.abort .timeoutError) := by
  constructor
  · intro ck env s d r h hprem
    cases ck with
    | true => simp at hprem
    | false => exact bigStepEvaluateDecFalseNoTimeout env s d r h
  · intro ck env s ds r h hprem
    cases ck with
    | true => simp at hprem
    | false => exact bigStepEvaluateDecsFalseNoTimeout env s ds r h

end Flapjack.AltSemantics
